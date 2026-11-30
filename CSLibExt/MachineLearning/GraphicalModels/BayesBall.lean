/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.MarkovBlanket
public import CSLibExt.MachineLearning.GraphicalModels.Moralization
public import Cslib.Algorithms.Lean.TimeM

/-!
# Bayes-ball: d-separation by reachability over (node, direction) states

Shachter's **Bayes-ball** algorithm (Shachter 1998, Algorithm 2, with no nodes designated
deterministic, `F = ∅`) decides d-separation in a Bayesian network by sending a ball through its
graph. A visit to a node `j` comes from a child or from a parent of `j`, and the evidence set `K`
decides where the ball goes next. From a child, an unobserved node passes the ball to all its
parents and children, and an observed node stops it. From a parent, an observed node bounces the
ball back to all its parents, and an unobserved node passes it on to all its children. Start with a
visit to each node of `J` as if from one of its children. If `J` is disjoint from `K`, then for
every `y ∉ K`, the ball visits `y` exactly when `K` does not d-separate `J` from `{y}` (Shachter
1998, Theorem 2).

Here the ball is a worklist search over the states `(j, d)` of a node and a direction, with a
visited set of states, instrumented with `TimeM` ticks.

## Main definitions

* `BallDir`: the direction of a visit, from a child or from a parent.
* `BayesNet.parentList`, `BayesNet.childTable`: the parent lists, read off the stored parent
  sets, and the child lists, built in one pass over them.
* `BayesNet.ballNext`: the states one visit sends the ball to (Algorithm 2 with `F = ∅`, steps
  3(c) and 3(d)).
* `BayesNet.BallReach`: the states reachable from the start visits `(j, fromChild)`, `j ∈ J`;
  the specification of the search.
* `BayesNet.bayesBallM`: the instrumented search, returning the visited states.
* `BayesNet.bayesBallRelevant`: the nodes outside `K` that the ball visits, Shachter's nodes
  "marked on the bottom" (Algorithm 2 with `F = ∅`, step 4).

## Main results

* `BayesNet.mem_bayesBallM_ret_iff`: the search visits exactly the reachable states.
* `BayesNet.bayesBall_sound`, `BayesNet.bayesBall_complete`,
  `BayesNet.mem_bayesBallRelevant_iff`: for `J` disjoint from `K` and `y ∉ K`, the node `y` is
  relevant iff `K` does not d-separate `J` from `{y}` (`BayesNet.DSeparated`). Soundness needs no
  hypothesis.
* `BayesNet.dSeparated_iff_disjoint_bayesBallRelevant`: for `J` and `L` disjoint from `K`, `K`
  d-separates `J` from `L` iff no node of `L` is relevant (Shachter 1998, Theorem 2, graph part).
* `BayesNet.bayesBallM_time_le`: the search takes at most `n + |J| + 7|E|` steps, linear in the
  size of the graph (Shachter 1998, Theorem 4).

## Cost model

Charges one unit per node and per parent entry when building the child table, one unit per
scheduled visit removed from the worklist, and one unit per parent or child the ball is sent to
(Shachter 1998, Theorem 4: each node is visited to initialize and harvest, and each active arc at
most a bounded number of times). Membership tests in the evidence set and in the visited set,
list appends and finite-set inserts are free, and so is the sorted insertion that lists a parent
set. The size measure is `n + ∑ k, |pa k|`. These are declared events, not machine time.

## Implementation notes

* The rules formalize Algorithm 2 with no nodes designated deterministic (`F = ∅`). A `BayesNet`
  has no field designating deterministic nodes, so Shachter's set `F` of functionally determined
  nodes is empty, and "functionally determined by `K`" reads "in `K`". This is a choice about the
  graph routing, not a restriction on the conditional probability tables.
* Only the irrelevance output (step 4) is formalized; the requisite information of steps 5 and 6
  and influence diagrams are not.
* Shachter keeps visited, top and bottom marks on nodes; the search keeps a visited set of
  `(node, direction)` states instead, and the nodes marked on the bottom are the nodes outside `K`
  visited from either direction.
* A `BayesNet` stores parent sets only. The child lists are built once, in a charged pass over the
  parent lists, and `parentList` lists a parent set in increasing order by sorted insertion, which
  does not depend on the order of the set's elements.
* Shachter's active paths need their end nodes outside `K`, while `BayesNet.DSeparated` tests
  blocking only at the interior nodes of a path. The two agree when `J` and `L` are disjoint from
  `K`, the hypotheses of completeness; an observed start node sends the ball nowhere.

## References

* R. D. Shachter, *Bayes-Ball: The Rational Pastime (for Determining Irrelevance and Requisite
  Information in Belief Networks and Influence Diagrams)*, Proceedings of the Fourteenth Conference
  on Uncertainty in Artificial Intelligence (UAI 1998), 480–487; arXiv:1301.7412.
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels

open Finset Cslib.Algorithms.Lean

/-- The direction of a Bayes-ball visit (Shachter 1998, Algorithm 2, step 3(a)). -/
inductive BallDir where
  /-- The ball arrives from a child. -/
  | fromChild
  /-- The ball arrives from a parent. -/
  | fromParent
  deriving DecidableEq, Repr

/-- The Bayes-ball worklist with successor function `next`: remove the first scheduled visit;
drop it if its state is visited, and otherwise mark the state visited and schedule its successors
first. One unit per removed visit and one per scheduled successor; `fuel` bounds the removals. -/
def ballLoop {n : ℕ} (next : Fin n × BallDir → List (Fin n × BallDir)) :
    ℕ → List (Fin n × BallDir) → Finset (Fin n × BallDir) →
      TimeM ℕ (Finset (Fin n × BallDir))
  | 0, _, vis => pure vis
  | _ + 1, [], vis => pure vis
  | fuel + 1, s :: work, vis => do
    TimeM.tick 1
    if s ∈ vis then ballLoop next fuel work vis else
      let succ := next s
      TimeM.tick succ.length
      ballLoop next fuel (succ ++ work) (insert s vis)

namespace BayesNet

variable {α : Type*} {n : ℕ} (b : BayesNet α n)

/-- The number of edges `∑ k, |pa k|` of the network's graph. -/
def numEdges : ℕ :=
  ∑ k, (b.pa k).card

/-- The parents of `j` as a list in increasing order. The parent set is finite, and sorted
insertion of its elements gives a list that does not depend on their order. -/
def parentList (j : Fin n) : List (Fin n) :=
  Quot.liftOn (b.pa j).val (fun l => (l.map (Fin.castLE j.isLt.le)).insertionSort (· ≤ ·))
    fun _ _ h => List.Perm.eq_of_sortedLE List.sortedLE_insertionSort List.sortedLE_insertionSort
      ((List.perm_insertionSort _ _).trans
        ((List.Perm.map _ h).trans (List.perm_insertionSort _ _).symm))

/-- The children of every node, built in one pass over the nodes and their parent lists: each
node `k` is put in front of the child list of each of its parents. -/
def childTable : Vector (List (Fin n)) n :=
  (List.finRange n).foldr
    (fun (k : Fin n) ch =>
      (b.parentList k).foldr (fun (i : Fin n) ch => ch.set i (k :: ch[i]) i.isLt) ch)
    (Vector.replicate n [])

/-- One Bayes-ball move with child table `ch`: the states that a visit sends the ball to
(Shachter 1998, Algorithm 2, steps 3(c) and 3(d), with no nodes designated deterministic,
`F = ∅`). -/
def ballNextWith (ch : Vector (List (Fin n)) n) (K : Finset (Fin n)) :
    Fin n × BallDir → List (Fin n × BallDir)
  | (j, .fromChild) =>
    if j ∈ K then [] else
      (b.parentList j).map (·, BallDir.fromChild) ++ ch[j].map (·, BallDir.fromParent)
  | (j, .fromParent) =>
    if j ∈ K then (b.parentList j).map (·, BallDir.fromChild) else
      ch[j].map (·, BallDir.fromParent)

/-- One Bayes-ball move. A visit to `j` from a child sends the ball to all parents and children
of `j` if `j ∉ K`, and nowhere if `j ∈ K`. A visit from a parent sends it to all parents of `j` if
`j ∈ K`, and to all children of `j` if `j ∉ K` (Shachter 1998, Algorithm 2 with `F = ∅`, steps
3(c), 3(d)). -/
def ballNext (K : Finset (Fin n)) : Fin n × BallDir → List (Fin n × BallDir) :=
  b.ballNextWith b.childTable K

/-- The specification of the search: the states reachable by moves from a start visit
`(j, fromChild)` with `j ∈ J` (Shachter 1998, Algorithm 2, step 2). -/
def BallReach (J K : Finset (Fin n)) (s : Fin n × BallDir) : Prop :=
  ∃ j ∈ J, Relation.ReflTransGen (fun u v => v ∈ b.ballNext K u) (j, BallDir.fromChild) s

/-- The instrumented Bayes-ball search: build the child table (one unit per node and per parent
entry), then run the worklist from the start visits `(j, fromChild)`, `j ∈ J`, with fuel
`|J| + 3|E| + 1`. Returns the visited states. -/
def bayesBallM (J K : Finset (Fin n)) : TimeM ℕ (Finset (Fin n × BallDir)) := do
  TimeM.tick (n + b.numEdges)
  let ch := b.childTable
  ballLoop (b.ballNextWith ch K) (J.card + 3 * b.numEdges + 1)
    (((List.finRange n).filter (· ∈ J)).map (·, BallDir.fromChild)) ∅

/-- The nodes relevant to `J` given `K`: the nodes outside `K` that the ball visits from either
direction, Shachter's nodes "marked on the bottom" (Algorithm 2 with `F = ∅`, step 4). -/
def bayesBallRelevant (J K : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun j => j ∉ K ∧
    ((j, BallDir.fromChild) ∈ (b.bayesBallM J K).ret ∨
      (j, BallDir.fromParent) ∈ (b.bayesBallM J K).ret)

private theorem bb_a_parentList_length {α : Type*} {n : ℕ}
    (b : BayesNet α n) (j : Fin n) :
    (b.parentList j).length = (b.pa j).card := by
  have hgen : ∀ q : Multiset (Fin j),
      (Quot.liftOn q
        (fun l => (l.map (Fin.castLE j.isLt.le)).insertionSort
          (· ≤ ·))
        (fun _ _ h => List.Perm.eq_of_sortedLE
          List.sortedLE_insertionSort
          List.sortedLE_insertionSort
          ((List.perm_insertionSort _ _).trans
            ((List.Perm.map _ h).trans
              (List.perm_insertionSort _ _).symm)))).length =
        q.card := by
    intro q
    refine Quotient.inductionOn q (fun l => ?_)
    rw [Multiset.quot_mk_to_coe, Multiset.coe_card]
    change (((l.map (Fin.castLE j.isLt.le)).insertionSort
      (· ≤ ·)).length = l.length)
    rw [List.length_insertionSort, List.length_map]
  unfold parentList
  rw [hgen]
  exact Finset.card_val _

private theorem bb_a_vec_get_set {n : ℕ}
    (ch : Vector (List (Fin n)) n) (i j : Fin n)
    (v : List (Fin n)) (h : (i : ℕ) < n) :
    (ch.set (i : ℕ) v h)[j] =
      (if i = j then v else ch[j]) := by
  simp [Vector.getElem_set, Fin.ext_iff]

private theorem bb_a_total_set {n : ℕ}
    (ch : Vector (List (Fin n)) n) (i : Fin n)
    (k : Fin n) (h : (i : ℕ) < n) :
    (∑ j : Fin n, ((ch.set (i : ℕ) (k :: ch[i]) h)[j]).length) =
      (∑ j : Fin n, (ch[j]).length) + 1 := by
  simp only [bb_a_vec_get_set, apply_ite, List.length_cons]
  have hfun : ∀ x : Fin n,
      (if i = x then (ch[i]).length + 1 else (ch[x]).length) =
        (ch[x]).length + (if i = x then 1 else 0) := by
    intro x
    by_cases hx : i = x
    · subst hx
      simp
    · simp [hx]
  simp only [hfun, Finset.sum_add_distrib]
  have hind : (∑ x : Fin n, (if i = x then 1 else 0)) = 1 := by
    simp
  rw [hind]

private theorem bb_a_inner_total {n : ℕ} (k : Fin n)
    (L : List (Fin n)) (ch : Vector (List (Fin n)) n) :
    (∑ j : Fin n, ((L.foldr
      (fun (i : Fin n) (ch : Vector (List (Fin n)) n) =>
        ch.set (i : ℕ) (k :: ch[i]) i.isLt) ch)[j]).length) =
      (∑ j : Fin n, (ch[j]).length) + L.length := by
  induction L generalizing ch with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [bb_a_total_set, ih]
    simp [List.length_cons, Nat.add_assoc]

private theorem bb_a_outer_total {α : Type*} {n : ℕ}
    (b : BayesNet α n) (L : List (Fin n))
    (ch : Vector (List (Fin n)) n) :
    (∑ j : Fin n, ((L.foldr
      (fun (k : Fin n) (ch : Vector (List (Fin n)) n) =>
        ((b.parentList k).foldr
          (fun (i : Fin n) (ch : Vector (List (Fin n)) n) =>
            ch.set (i : ℕ) (k :: ch[i]) i.isLt) ch)) ch)[j]).length) =
      (∑ j : Fin n, (ch[j]).length) +
        (L.map (fun k => (b.parentList k).length)).sum := by
  induction L generalizing ch with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [bb_a_inner_total, ih]
    omega

private theorem bb_a_childTable_total {α : Type*} {n : ℕ}
    (b : BayesNet α n) :
    (∑ j : Fin n, (b.childTable[j]).length) = b.numEdges := by
  unfold childTable numEdges
  rw [bb_a_outer_total]
  have hrep : (∑ j : Fin n,
      ((Vector.replicate n ([] : List (Fin n)))[j]).length) = 0 := by
    simp
  rw [hrep, zero_add]
  simp only [bb_a_parentList_length]
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  rw [List.toFinset_finRange]

private theorem bb_a_initWork_length {n : ℕ} (J : Finset (Fin n)) :
    (((List.finRange n).filter (· ∈ J)).map
      (·, BallDir.fromChild)).length = J.card := by
  rw [List.length_map]
  have hnod : ((List.finRange n).filter (· ∈ J)).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange n)
  have hcard := List.toFinset_card_of_nodup hnod
  have hset : ((List.finRange n).filter (· ∈ J)).toFinset = J := by
    ext x
    simp
  rw [← hcard, hset]

private theorem bb_a_initWork_mem {n : ℕ} (J : Finset (Fin n))
    (s : Fin n × BallDir) :
    s ∈ (((List.finRange n).filter (· ∈ J)).map
      (·, BallDir.fromChild)) ↔ ∃ j ∈ J, s = (j, BallDir.fromChild) := by
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

private theorem bb_a_succ_joint_le {α : Type*} {n : ℕ}
    (b : BayesNet α n) (ch : Vector (List (Fin n)) n)
    (K : Finset (Fin n)) (j : Fin n) :
    (b.ballNextWith ch K (j, BallDir.fromChild)).length +
        (b.ballNextWith ch K (j, BallDir.fromParent)).length ≤
      (b.pa j).card + 2 * (ch[j]).length := by
  simp only [ballNextWith]
  by_cases hj : j ∈ K
  · simp [hj, bb_a_parentList_length]
  · simp [hj, bb_a_parentList_length, List.length_map,
      List.length_append]
    omega

private theorem bb_a_sum_vis_le {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n))
    (vis : Finset (Fin n × BallDir)) :
    ∑ s ∈ vis, (b.ballNext K s).length ≤ 3 * b.numEdges := by
  have hsub : vis ⊆
      Finset.univ ×ˢ {BallDir.fromChild, BallDir.fromParent} := by
    intro s _
    simp only [Finset.mem_product, Finset.mem_univ, true_and]
    cases s.2 <;> simp
  have hle : ∑ s ∈ vis, (b.ballNext K s).length ≤
      ∑ s ∈ Finset.univ ×ˢ
        {BallDir.fromChild, BallDir.fromParent},
        (b.ballNext K s).length :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => Nat.zero_le _)
  have hprod : ∑ s ∈ Finset.univ ×ˢ
      {BallDir.fromChild, BallDir.fromParent},
      (b.ballNext K s).length =
      ∑ j : Fin n, ((b.ballNext K (j, BallDir.fromChild)).length +
        (b.ballNext K (j, BallDir.fromParent)).length) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_pair (by decide : BallDir.fromChild ≠
      BallDir.fromParent)]
  rw [hprod] at hle
  apply le_trans hle
  have hpoint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (b.ballNext K (j, BallDir.fromChild)).length +
        (b.ballNext K (j, BallDir.fromParent)).length ≤
        (b.pa j).card + 2 * (b.childTable[j]).length := by
    intro j _
    exact bb_a_succ_joint_le b b.childTable K j
  have hsumle : ∑ j : Fin n,
      ((b.ballNext K (j, BallDir.fromChild)).length +
        (b.ballNext K (j, BallDir.fromParent)).length) ≤
      ∑ j : Fin n, ((b.pa j).card +
        2 * (b.childTable[j]).length) :=
    Finset.sum_le_sum hpoint
  have hsum_eq : ∑ j : Fin n, ((b.pa j).card +
      2 * (b.childTable[j]).length) = 3 * b.numEdges := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ j : Fin n, (b.pa j).card) = b.numEdges := rfl
    have h2 : (∑ j : Fin n, 2 * (b.childTable[j]).length) =
        2 * b.numEdges := by
      rw [← Finset.mul_sum, bb_a_childTable_total]
    rw [h1, h2]
    ring
  exact le_trans hsumle (le_of_eq hsum_eq)

private theorem bb_a_reach_covered {n : ℕ}
    (next : Fin n × BallDir → List (Fin n × BallDir))
    (vis : Finset (Fin n × BallDir)) (work : List (Fin n × BallDir))
    (hcover : ∀ v ∈ vis, ∀ t ∈ next v, t ∈ vis ∨ t ∈ work)
    (v : Fin n × BallDir) (hv : v ∈ vis) (r : Fin n × BallDir)
    (h : Relation.ReflTransGen (fun u w => w ∈ next u) v r) :
    r ∈ vis ∨ ∃ w ∈ work,
      Relation.ReflTransGen (fun u w => w ∈ next u) w r := by
  induction h with
  | refl => exact Or.inl hv
  | tail _ ht ih =>
    cases ih with
    | inl hb =>
      cases hcover _ hb _ ht with
      | inl hc => exact Or.inl hc
      | inr hcwork =>
        exact Or.inr ⟨_, hcwork,
          Relation.ReflTransGen.refl⟩
    | inr hex =>
      obtain ⟨w, hw, hrtc⟩ := hex
      exact Or.inr ⟨w, hw, hrtc.tail ht⟩

private theorem bb_a_loop_correct {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (fuel : ℕ)
    (work : List (Fin n × BallDir))
    (vis : Finset (Fin n × BallDir))
    (hcover : ∀ v ∈ vis, ∀ t ∈ b.ballNext K v, t ∈ vis ∨ t ∈ work)
    (hfuel : work.length + 3 * b.numEdges + 1 ≤
      fuel + ∑ s ∈ vis, (b.ballNext K s).length)
    (s : Fin n × BallDir) :
    s ∈ (ballLoop (b.ballNext K) fuel work vis).ret ↔
      (s ∈ vis ∨ ∃ w ∈ work, Relation.ReflTransGen
        (fun u w => w ∈ b.ballNext K u) w s) := by
  induction fuel generalizing work vis with
  | zero =>
    have hsum := bb_a_sum_vis_le b K vis
    have hfalse : False := by omega
    exact False.elim hfalse
  | succ fuel ih =>
    cases work with
    | nil =>
      simp [ballLoop]
    | cons hd tl =>
      by_cases hmem : hd ∈ vis
      · have hret : (ballLoop (b.ballNext K) (fuel + 1) (hd :: tl)
            vis).ret =
            (ballLoop (b.ballNext K) fuel tl vis).ret := by
          simp [ballLoop, hmem]
        have hcover_new : ∀ v ∈ vis, ∀ t ∈ b.ballNext K v,
            t ∈ vis ∨ t ∈ tl := by
          intro v hv t ht
          cases hcover v hv t ht with
          | inl h => exact Or.inl h
          | inr hmem2 =>
            simp only [List.mem_cons] at hmem2
            cases hmem2 with
            | inl heq =>
              rw [heq]
              exact Or.inl hmem
            | inr htl => exact Or.inr htl
        have hlen : (hd :: tl).length = tl.length + 1 :=
          List.length_cons
        have hfuel_new : tl.length + 3 * b.numEdges + 1 ≤
            fuel + ∑ s ∈ vis, (b.ballNext K s).length := by
          omega
        have hih := ih tl vis hcover_new hfuel_new
        rw [hret, hih]
        constructor
        · rintro (hs | ⟨w, hw, hrtc⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨w, List.mem_cons_of_mem hd hw, hrtc⟩
        · rintro (hs | ⟨w, hw, hrtc⟩)
          · exact Or.inl hs
          · simp only [List.mem_cons] at hw
            cases hw with
            | inl heq =>
              rw [heq] at hrtc
              cases bb_a_reach_covered (b.ballNext K) vis tl
                hcover_new hd hmem s hrtc with
              | inl hs2 => exact Or.inl hs2
              | inr hex2 => exact Or.inr hex2
            | inr htl => exact Or.inr ⟨w, htl, hrtc⟩
      · have hret : (ballLoop (b.ballNext K) (fuel + 1) (hd :: tl)
            vis).ret =
            (ballLoop (b.ballNext K) fuel
              ((b.ballNext K hd) ++ tl) (insert hd vis)).ret := by
          simp [ballLoop, hmem]
        have hcover_new : ∀ v ∈ insert hd vis,
            ∀ t ∈ b.ballNext K v,
              t ∈ insert hd vis ∨
                t ∈ (b.ballNext K hd) ++ tl := by
          intro v hv t ht
          simp only [mem_insert] at hv
          cases hv with
          | inl heq =>
            subst heq
            exact Or.inr (List.mem_append_left tl ht)
          | inr hv2 =>
            cases hcover v hv2 t ht with
            | inl h =>
              exact Or.inl (Finset.mem_insert_of_mem h)
            | inr hmem2 =>
              simp only [List.mem_cons] at hmem2
              cases hmem2 with
              | inl heq2 =>
                rw [heq2]
                exact Or.inl (Finset.mem_insert_self hd vis)
              | inr htl =>
                exact Or.inr (List.mem_append_right _ htl)
        have hsum : ∑ s ∈ insert hd vis,
            (b.ballNext K s).length =
            (b.ballNext K hd).length +
              ∑ s ∈ vis, (b.ballNext K s).length :=
          Finset.sum_insert hmem
        have hlen1 : (hd :: tl).length = tl.length + 1 :=
          List.length_cons
        have hlen2 : ((b.ballNext K hd) ++ tl).length =
            (b.ballNext K hd).length + tl.length :=
          List.length_append
        have hfuel_new : ((b.ballNext K hd) ++ tl).length +
            3 * b.numEdges + 1 ≤ fuel +
              ∑ s ∈ insert hd vis,
                (b.ballNext K s).length := by
          omega
        have hih := ih ((b.ballNext K hd) ++ tl) (insert hd vis)
          hcover_new hfuel_new
        rw [hret, hih]
        constructor
        · rintro (hs | ⟨w, hw, hrtc⟩)
          · simp only [mem_insert] at hs
            cases hs with
            | inl heq =>
              exact Or.inr ⟨hd, List.mem_cons_self, by
                rw [heq]⟩
            | inr hs2 => exact Or.inl hs2
          · simp only [List.mem_append] at hw
            cases hw with
            | inl hsucc =>
              have hrtc_hd : Relation.ReflTransGen
                  (fun u w => w ∈ b.ballNext K u) hd s :=
                Relation.ReflTransGen.head hsucc hrtc
              exact Or.inr ⟨hd, List.mem_cons_self, hrtc_hd⟩
            | inr htl =>
              exact Or.inr ⟨w, List.mem_cons_of_mem hd htl, hrtc⟩
        · rintro (hs | ⟨w, hw, hrtc⟩)
          · exact Or.inl (Finset.mem_insert_of_mem hs)
          · simp only [List.mem_cons] at hw
            cases hw with
            | inl heq =>
              rw [heq] at hrtc
              exact bb_a_reach_covered (b.ballNext K)
                (insert hd vis) ((b.ballNext K hd) ++ tl)
                hcover_new hd
                (Finset.mem_insert_self hd vis) s hrtc
            | inr htl =>
              exact Or.inr ⟨w,
                List.mem_append_right _ htl, hrtc⟩

/-- **The search visits exactly the reachable states.** A state is returned by
`bayesBallM b J K` iff it is reachable by moves from a start visit `(j, fromChild)`, $j \in J$. -/
theorem mem_bayesBallM_ret_iff (J K : Finset (Fin n)) (s : Fin n × BallDir) :
    s ∈ (b.bayesBallM J K).ret ↔ b.BallReach J K s := by
  have hcover_init : ∀ v ∈ (∅ : Finset (Fin n × BallDir)),
      ∀ t ∈ b.ballNext K v, t ∈ (∅ : Finset _) ∨
        t ∈ (((List.finRange n).filter (· ∈ J)).map
          (·, BallDir.fromChild)) := by
    intro v hv
    exact False.elim (Finset.notMem_empty v hv)
  have hlen_init : ((((List.finRange n).filter (· ∈ J)).map
      (·, BallDir.fromChild))).length = J.card :=
    bb_a_initWork_length J
  have hsum_empty : ∑ s ∈ (∅ : Finset (Fin n × BallDir)),
      (b.ballNext K s).length = 0 :=
    Finset.sum_empty
  have hfuel_init : ((((List.finRange n).filter (· ∈ J)).map
      (·, BallDir.fromChild))).length + 3 * b.numEdges + 1 ≤
      (J.card + 3 * b.numEdges + 1) +
        ∑ s ∈ (∅ : Finset (Fin n × BallDir)),
          (b.ballNext K s).length := by
    rw [hlen_init, hsum_empty]
  have hloop := bb_a_loop_correct b K (J.card + 3 * b.numEdges + 1)
    (((List.finRange n).filter (· ∈ J)).map (·, BallDir.fromChild))
    (∅ : Finset (Fin n × BallDir)) hcover_init hfuel_init s
  have hret_eq : (b.bayesBallM J K).ret =
      (ballLoop (b.ballNext K) (J.card + 3 * b.numEdges + 1)
        (((List.finRange n).filter (· ∈ J)).map
          (·, BallDir.fromChild))
        (∅ : Finset (Fin n × BallDir))).ret := by
    simp [bayesBallM, ballNext]
  rw [hret_eq, hloop]
  unfold BallReach
  simp only [Finset.notMem_empty, false_or]
  constructor
  · rintro ⟨w, hw, hrtc⟩
    obtain ⟨j, hj, heq⟩ := (bb_a_initWork_mem J w).mp hw
    rw [heq] at hrtc
    exact ⟨j, hj, hrtc⟩
  · rintro ⟨j, hj, hrtc⟩
    have hw : (j, BallDir.fromChild) ∈
        (((List.finRange n).filter (· ∈ J)).map
          (·, BallDir.fromChild)) :=
      (bb_a_initWork_mem J _).mpr ⟨j, hj, rfl⟩
    exact ⟨_, hw, hrtc⟩

private theorem bb_b_mem_parentList {α : Type*} {n : ℕ}
    (b : BayesNet α n) (j i : Fin n) :
    i ∈ b.parentList j ↔ b.Edge i j := by
  have hcomp (pf : ∀ a₁ a₂ : List (Fin j.val),
      (List.isSetoid (Fin j.val)) a₁ a₂ →
        (a₁.map (Fin.castLE j.isLt.le)).insertionSort (· ≤ ·) =
          (a₂.map (Fin.castLE j.isLt.le)).insertionSort (· ≤ ·)) :
      Quot.liftOn (↑((b.pa j).toList) : Multiset (Fin j.val))
        (fun l : List (Fin j.val) =>
          (l.map (Fin.castLE j.isLt.le)).insertionSort (· ≤ ·)) pf =
        (((b.pa j).toList.map (Fin.castLE j.isLt.le)).insertionSort (· ≤ ·)) :=
    Quot.liftOn_mk _ _ _
  unfold parentList
  rw [(Finset.coe_toList (b.pa j)).symm, hcomp, List.mem_insertionSort,
    List.mem_map]
  simp only [Finset.mem_toList]
  constructor
  · rintro ⟨a, ha, heq⟩
    have hval : i.val = a.val := by
      have h := Fin.val_castLE j.isLt.le a
      rw [heq] at h
      exact h
    have hlt : i.val < j.val := by
      rw [hval]
      exact a.isLt
    refine ⟨hlt, ?_⟩
    have heq2 : (⟨i.val, hlt⟩ : Fin j.val) = a := Fin.ext hval
    rw [heq2]
    exact ha
  · rintro ⟨h, ha⟩
    refine ⟨⟨i.val, h⟩, ha, ?_⟩
    apply Fin.ext
    rw [Fin.val_castLE]

private theorem bb_b_mem_childTable {α : Type*} {n : ℕ}
    (b : BayesNet α n) (i j : Fin n) :
    j ∈ b.childTable[i] ↔ b.Edge i j := by
  have vmem : ∀ (xs : Vector (List (Fin n)) n) (p i₀ : Fin n) (c : Fin n)
      (x : List (Fin n)),
      c ∈ ((xs.set p x p.isLt)[i₀]) ↔
        (p = i₀ ∧ c ∈ x) ∨ (p ≠ i₀ ∧ c ∈ xs[i₀]) := by
    intro xs p i₀ c x
    change c ∈ ((xs.set p x p.isLt)[i₀.val]'i₀.isLt) ↔
      (p = i₀ ∧ c ∈ x) ∨ (p ≠ i₀ ∧ c ∈ (xs[i₀.val]'i₀.isLt))
    rw [Vector.getElem_set]
    by_cases h : p = i₀
    · subst h
      simp
    · have hne : p.val ≠ i₀.val := fun he => h (Fin.ext_iff.mpr he)
      simp [h, hne]
  have inner : ∀ (k : Fin n) (ps : List (Fin n))
      (ch : Vector (List (Fin n)) n) (i₀ c : Fin n),
      c ∈ (((ps.foldr (fun (i : Fin n) ch => ch.set i (k :: ch[i]) i.isLt)
        ch))[i₀]) ↔ (c = k ∧ i₀ ∈ ps) ∨ c ∈ ch[i₀] := by
    intro k ps
    induction ps with
    | nil =>
      intro ch i₀ c
      simp
    | cons p ps ih =>
      intro ch i₀ c
      simp only [List.foldr_cons]
      rw [vmem]
      have h1 := ih ch p c
      have h2 := ih ch i₀ c
      simp only [List.mem_cons]
      constructor
      · rintro (⟨hp, rfl | hc⟩ | ⟨hnp, hc⟩)
        · exact Or.inl ⟨rfl, Or.inl hp.symm⟩
        · rcases h1.mp hc with (⟨rfl, hpmem⟩ | hch)
          · have hps : i₀ ∈ ps := by
              rw [← hp]
              exact hpmem
            exact Or.inl ⟨rfl, Or.inr hps⟩
          · have hch2 : c ∈ ch[i₀] := by
              subst hp
              exact hch
            exact Or.inr hch2
        · rcases h2.mp hc with (⟨hc1, hc2⟩ | hc')
          · exact Or.inl ⟨hc1, Or.inr hc2⟩
          · exact Or.inr hc'
      · rintro (⟨hc1, rfl | hps⟩ | hc)
        · exact Or.inl ⟨rfl, Or.inl hc1⟩
        · by_cases h : p = i₀
          · exact Or.inl ⟨h, Or.inl hc1⟩
          · exact Or.inr ⟨h, h2.mpr (Or.inl ⟨hc1, hps⟩)⟩
        · by_cases h : p = i₀
          · subst h
            exact Or.inl ⟨rfl, Or.inr (h2.mpr (Or.inr hc))⟩
          · exact Or.inr ⟨h, h2.mpr (Or.inr hc)⟩
  have outer : ∀ (ks : List (Fin n)) (ch : Vector (List (Fin n)) n)
      (i₀ c : Fin n),
      c ∈ (((ks.foldr (fun (k : Fin n) ch =>
        ((b.parentList k).foldr
          (fun (i : Fin n) ch => ch.set i (k :: ch[i]) i.isLt) ch)) ch))[i₀]) ↔
        (∃ k' ∈ ks, c = k' ∧ i₀ ∈ b.parentList k') ∨ c ∈ ch[i₀] := by
    intro ks
    induction ks with
    | nil =>
      intro ch i₀ c
      simp
    | cons k ks ih =>
      intro ch i₀ c
      simp only [List.foldr_cons, inner, ih, List.mem_cons]
      constructor
      · rintro (⟨hc0, hq⟩ | (⟨k', hm, hc, hq⟩ | hc))
        · exact Or.inl ⟨k, Or.inl rfl, hc0, hq⟩
        · exact Or.inl ⟨k', Or.inr hm, hc, hq⟩
        · exact Or.inr hc
      · rintro (⟨k', rfl | hm, hc, hq⟩ | hc)
        · exact Or.inl ⟨hc, hq⟩
        · exact Or.inr (Or.inl ⟨k', hm, hc, hq⟩)
        · exact Or.inr (Or.inr hc)
  have h := outer (List.finRange n) (Vector.replicate n []) i j
  unfold childTable
  constructor
  · intro hm
    rcases h.mp hm with (⟨k', _, hc, hq⟩ | hempty)
    · rw [hc]
      exact (bb_b_mem_parentList b k' i).mp hq
    · have hempty2 : j ∈ ((Vector.replicate n [])[i.val]'i.isLt) := hempty
      rw [Vector.getElem_replicate] at hempty2
      simp at hempty2
  · intro he
    have hq : i ∈ b.parentList j := (bb_b_mem_parentList b j i).mpr he
    exact h.mpr (Or.inl ⟨j, List.mem_finRange j, rfl, hq⟩)

private theorem bb_b_next_fc_out {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (m : Fin n) (hm : m ∉ K)
    (x : Fin n) (d : BallDir) :
    (x, d) ∈ b.ballNext K (m, BallDir.fromChild) ↔
      (d = BallDir.fromChild ∧ b.Edge x m) ∨
        (d = BallDir.fromParent ∧ b.Edge m x) := by
  simp only [ballNext, ballNextWith]
  rw [ite_eq_right hm, List.mem_append]
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨a, hamem, hax, hdd⟩ | ⟨a, hamem, hax, hdd⟩)
    · have he : b.Edge x m := by
        rw [← hax]
        exact (bb_b_mem_parentList b m a).mp hamem
      exact Or.inl ⟨hdd.symm, he⟩
    · have he : b.Edge m x := by
        rw [← hax]
        exact (bb_b_mem_childTable b m a).mp hamem
      exact Or.inr ⟨hdd.symm, he⟩
  · rintro (⟨rfl, he⟩ | ⟨rfl, he⟩)
    · exact Or.inl ⟨x, (bb_b_mem_parentList b m x).mpr he, rfl, rfl⟩
    · exact Or.inr ⟨x, (bb_b_mem_childTable b m x).mpr he, rfl, rfl⟩

private theorem bb_b_next_fc_in {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (m : Fin n) (hm : m ∈ K)
    (x : Fin n) (d : BallDir) :
    (x, d) ∈ b.ballNext K (m, BallDir.fromChild) ↔ False := by
  simp only [ballNext, ballNextWith]
  rw [ite_eq_left hm]
  simp

private theorem bb_b_next_fp_in {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (m : Fin n) (hm : m ∈ K)
    (x : Fin n) (d : BallDir) :
    (x, d) ∈ b.ballNext K (m, BallDir.fromParent) ↔
      d = BallDir.fromChild ∧ b.Edge x m := by
  simp only [ballNext, ballNextWith]
  rw [ite_eq_left hm]
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, hamem, hax, hdd⟩
    have he : b.Edge x m := by
      rw [← hax]
      exact (bb_b_mem_parentList b m a).mp hamem
    exact ⟨hdd.symm, he⟩
  · rintro ⟨rfl, he⟩
    exact ⟨x, (bb_b_mem_parentList b m x).mpr he, rfl, rfl⟩

private theorem bb_b_next_fp_out {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (m : Fin n) (hm : m ∉ K)
    (x : Fin n) (d : BallDir) :
    (x, d) ∈ b.ballNext K (m, BallDir.fromParent) ↔
      d = BallDir.fromParent ∧ b.Edge m x := by
  simp only [ballNext, ballNextWith]
  rw [ite_eq_right hm]
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, hamem, hax, hdd⟩
    have he : b.Edge m x := by
      rw [← hax]
      exact (bb_b_mem_childTable b m a).mp hamem
    exact ⟨hdd.symm, he⟩
  · rintro ⟨rfl, he⟩
    exact ⟨x, (bb_b_mem_childTable b m x).mpr he, rfl, rfl⟩

private theorem bb_b_in_child {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (s : Fin n × BallDir)
    (x : Fin n) (h : (x, BallDir.fromChild) ∈ b.ballNext K s) :
    b.Edge x s.1 := by
  obtain ⟨u, du⟩ := s
  cases du with
  | fromChild =>
    by_cases hm : u ∈ K
    · exact ((bb_b_next_fc_in b K u hm x _).mp h).elim
    · rcases (bb_b_next_fc_out b K u hm x _).mp h with (⟨_, he⟩ | ⟨hd, _⟩)
      · exact he
      · simp at hd
  | fromParent =>
    by_cases hm : u ∈ K
    · exact ((bb_b_next_fp_in b K u hm x _).mp h).2
    · rcases (bb_b_next_fp_out b K u hm x _).mp h with ⟨hd, _⟩
      simp at hd

private theorem bb_b_in_parent {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (s : Fin n × BallDir)
    (x : Fin n) (h : (x, BallDir.fromParent) ∈ b.ballNext K s) :
    b.Edge s.1 x := by
  obtain ⟨u, du⟩ := s
  cases du with
  | fromChild =>
    by_cases hm : u ∈ K
    · exact ((bb_b_next_fc_in b K u hm x _).mp h).elim
    · rcases (bb_b_next_fc_out b K u hm x _).mp h with (⟨hd, _⟩ | ⟨_, he⟩)
      · simp at hd
      · exact he
  | fromParent =>
    by_cases hm : u ∈ K
    · rcases (bb_b_next_fp_in b K u hm x _).mp h with ⟨hd, _⟩
      simp at hd
    · exact ((bb_b_next_fp_out b K u hm x _).mp h).2

private theorem bb_b_walk_of_ball {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (j : Fin n)
    (s : Fin n × BallDir)
    (h : Relation.ReflTransGen (fun u v => v ∈ b.ballNext K u)
      (j, BallDir.fromChild) s) :
    ∃ T : List (Fin n), T.IsChain b.Adj ∧ T.head? = some j ∧
      T.getLast? = some s.1 ∧
      ∀ (t : ℕ) (_ : t + 2 < T.length),
        ¬ b.BlockedAt (K : Set (Fin n)) T[t] T[t + 1] T[t + 2] := by
  obtain ⟨l, hchain, hlast⟩ :=
    List.exists_isChain_cons_of_relationReflTransGen h
  refine ⟨(((j, BallDir.fromChild) :: l).map Prod.fst), ?_, ?_, ?_, ?_⟩
  · have hadj : (((j, BallDir.fromChild) :: l).IsChain
        (fun a c : Fin n × BallDir => b.Adj a.1 c.1)) :=
      hchain.imp (fun a c hstep => by
        cases c with
        | mk cu cdu =>
          cases cdu with
          | fromChild =>
            exact Or.inr (bb_b_in_child b K a cu hstep)
          | fromParent =>
            exact Or.inl (bb_b_in_parent b K a cu hstep))
    exact (List.isChain_map Prod.fst).mpr hadj
  · simp only [List.head?_map, List.head?_cons, Option.map_some]
  · rw [List.getLast?_map]
    have hne : ((j, BallDir.fromChild) :: l) ≠ [] :=
      List.cons_ne_nil _ _
    have hSl : (((j, BallDir.fromChild) :: l).getLast hne) = s := hlast
    rw [List.getLast?_eq_some_getLast hne, hSl, Option.map_some]
  · intro t ht
    have hlen : ((((j, BallDir.fromChild) :: l).map Prod.fst).length) =
        (((j, BallDir.fromChild) :: l).length) := List.length_map Prod.fst
    rw [hlen] at ht
    have ht1 : t + 1 < (((j, BallDir.fromChild) :: l).length) := by omega
    have hs1 := hchain.getElem t ht1
    have hs2 := hchain.getElem (t + 1) ht
    simp only [List.getElem_map]
    cases hm : (((j, BallDir.fromChild) :: l)[t + 1]) with
    | mk mu mdu =>
      cases hw : (((j, BallDir.fromChild) :: l)[t + 2]) with
      | mk wu wdu =>
        simp only [hm, hw] at hs1 hs2 ⊢
        cases mdu with
        | fromChild =>
          change ¬ b.BlockedAt (K : Set (Fin n))
            ((((j, BallDir.fromChild) :: l)[t]).1) mu wu
          have hin : b.Edge mu ((((j, BallDir.fromChild) :: l)[t]).1) :=
            bb_b_in_child b K _ _ hs1
          have hmu : mu ∉ K := fun hcon =>
            ((bb_b_next_fc_in b K mu hcon wu wdu).mp hs2).elim
          have hne : ¬ b.Edge ((((j, BallDir.fromChild) :: l)[t]).1) mu :=
            fun he => Edge.not_edge _ hin he
          intro hblock
          simp only [BlockedAt] at hblock
          rcases hblock with (⟨he1, -, -⟩ | ⟨-, hmem⟩)
          · exact hne he1
          · exact hmu (Finset.mem_coe.mp hmem)
        | fromParent =>
          change ¬ b.BlockedAt (K : Set (Fin n))
            ((((j, BallDir.fromChild) :: l)[t]).1) mu wu
          have hin : b.Edge ((((j, BallDir.fromChild) :: l)[t]).1) mu :=
            bb_b_in_parent b K _ _ hs1
          by_cases hmu : mu ∈ K
          · have hout : b.Edge wu mu :=
              ((bb_b_next_fp_in b K mu hmu wu wdu).mp hs2).2
            intro hblock
            simp only [BlockedAt] at hblock
            rcases hblock with (⟨-, -, hclosed⟩ | ⟨hnc, -⟩)
            · exact hclosed mu Relation.ReflTransGen.refl
                (Finset.mem_coe.mpr hmu)
            · exact hnc ⟨hin, hout⟩
          · have hout : b.Edge mu wu :=
              ((bb_b_next_fp_out b K mu hmu wu wdu).mp hs2).2
            have hne : ¬ b.Edge wu mu :=
              fun he => Edge.not_edge _ hout he
            intro hblock
            simp only [BlockedAt] at hblock
            rcases hblock with (⟨-, he2, -⟩ | ⟨-, hmem⟩)
            · exact hne he2
            · exact hmu (Finset.mem_coe.mp hmem)

/-- **Soundness of Bayes-ball.** If the ball visits a node $y \notin K$, then $K$ does not
d-separate $J$ from $\{y\}$. No hypothesis on $J$, $K$ or $y$ is needed. -/
theorem bayesBall_sound {J K : Finset (Fin n)} {y : Fin n}
    (hy : y ∈ b.bayesBallRelevant J K) :
    ¬ b.DSeparated (J : Set (Fin n)) {y} (K : Set (Fin n)) := by
  simp only [bayesBallRelevant, Finset.mem_filter] at hy
  obtain ⟨-, -, hor⟩ := hy
  obtain ⟨d, hmem⟩ : ∃ d : BallDir, (y, d) ∈ (b.bayesBallM J K).ret :=
    hor.elim (fun h => ⟨BallDir.fromChild, h⟩)
      (fun h => ⟨BallDir.fromParent, h⟩)
  have hreach := (b.mem_bayesBallM_ret_iff J K (y, d)).mp hmem
  simp only [BallReach] at hreach
  obtain ⟨j, hjJ, hrtc⟩ := hreach
  obtain ⟨T, hchain, hhead, hlast, hunblock⟩ := bb_b_walk_of_ball b K j _ hrtc
  obtain ⟨p, hpath, hnblock⟩ :=
    b.exists_isPath_not_pathBlocked_of_isChain hchain hhead hlast hunblock
  intro hsep
  exact hnblock
    (hsep j (Finset.mem_coe.mpr hjJ) y (Set.mem_singleton_iff.mpr rfl) p hpath)

private theorem bb_b_detour {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (u v : Fin n)
    (huv : b.Edge v u) (huK : u ∉ K)
    (hex : ∃ dsc : Fin n, b.IsDescendant u dsc ∧ dsc ∈ K) :
    Relation.ReflTransGen (fun a c => c ∈ b.ballNext K a)
      (u, BallDir.fromParent) (v, BallDir.fromChild) := by
  obtain ⟨dsc, hdesc, hdscK⟩ := hex
  have hdescRTC : Relation.ReflTransGen b.Edge u dsc := hdesc
  obtain ⟨l, hchain, hlast⟩ :=
    List.exists_isChain_cons_of_relationReflTransGen hdescRTC
  have hne : (u :: l) ≠ [] := List.cons_ne_nil _ _
  have hlen1 : 0 < (u :: l).length := Nat.zero_lt_succ _
  have hlenm1 : (u :: l).length - 1 < (u :: l).length := by omega
  have hSl : (u :: l).getLast hne = dsc := hlast
  have hget : ((u :: l)[((u :: l).length - 1)]'hlenm1) = dsc := by
    rw [← hSl, List.getLast_eq_getElem hne]
  have hsome : ((u :: l)[((u :: l).length - 1)]?) = some dsc := by
    rw [List.getElem?_eq_getElem hlenm1, hget]
  have Hex : ∃ j : ℕ, j < (u :: l).length ∧
      ∃ m : Fin n, ((u :: l)[j]? = some m ∧ m ∈ K) :=
    ⟨_, hlenm1, dsc, hsome, hdscK⟩
  have hspec := Nat.find_spec Hex
  obtain ⟨hjlen, mj, hsomej, hmemj⟩ := hspec
  have hmin : ∀ m (hm : m < (u :: l).length), m < Nat.find Hex →
      ((u :: l)[m]'hm ∉ K) := by
    intro m hm hmj hmem
    exact Nat.find_min Hex hmj ⟨hm, _, List.getElem?_eq_getElem hm, hmem⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find Hex = j := ⟨_, rfl⟩
  rw [hj] at hjlen hsomej hmin
  have hjmem : (((u :: l)[j]'hjlen) ∈ K) := by
    have e1 := List.getElem?_eq_getElem hjlen
    rw [hsomej] at e1
    have e2 : mj = (((u :: l)[j]'hjlen)) := by simpa using e1
    rw [← e2]
    exact hmemj
  have hnP0 : ¬ (0 < (u :: l).length ∧
      ∃ m : Fin n, ((u :: l)[0]? = some m ∧ m ∈ K)) := by
    rintro ⟨-, m, hsome0, hmem0⟩
    have e0 : ((u :: l)[0]?) = some u := by
      rw [List.getElem?_eq_getElem hlen1, List.getElem_cons_zero]
    rw [e0] at hsome0
    have heq : u = m := by simpa using hsome0
    subst heq
    exact huK hmem0
  have hjne : j ≠ 0 := by
    intro hcontra
    have hP0 : 0 < (u :: l).length ∧
        ∃ m : Fin n, ((u :: l)[0]? = some m ∧ m ∈ K) := by
      rw [← hcontra]
      exact ⟨hjlen, mj, hsomej, hmemj⟩
    exact hnP0 hP0
  have hj1 : 1 ≤ j := by omega
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  have hdown : ∀ (t' : ℕ) (hlt : t' < (u :: l).length) (_ : t' ≤ t + 1),
      Relation.ReflTransGen (fun a c => c ∈ b.ballNext K a)
        (u, BallDir.fromParent) ((((u :: l)[t']'hlt), BallDir.fromParent)) := by
    intro t'
    induction t' with
    | zero =>
      intro hlt _
      have e0 : (((u :: l)[0]'hlt) = u) := List.getElem_cons_zero u l hlt
      rw [e0]
    | succ t' ih =>
      intro hlt htj
      have hlt_t : t' < (u :: l).length := by omega
      have htj_t : t' ≤ t + 1 := by omega
      have hstep : ((((u :: l)[t' + 1]'hlt), BallDir.fromParent)) ∈
          b.ballNext K ((((u :: l)[t']'hlt_t), BallDir.fromParent)) := by
        have hedge : b.Edge ((((u :: l)[t']'hlt_t))) ((((u :: l)[t' + 1]'hlt))) :=
          hchain.getElem t' hlt
        have htK : (((u :: l)[t']'hlt_t)) ∉ K := hmin t' hlt_t (by omega)
        exact (bb_b_next_fp_out b K _ htK _ _).mpr ⟨rfl, hedge⟩
      exact Relation.ReflTransGen.trans (ih hlt_t htj_t)
        (Relation.ReflTransGen.single hstep)
  have hup : ∀ (s : ℕ) (hlt : s < (u :: l).length) (_ : s < t + 1),
      Relation.ReflTransGen (fun a c => c ∈ b.ballNext K a)
        ((((u :: l)[s]'hlt), BallDir.fromChild)) (u, BallDir.fromChild) := by
    intro s
    induction s with
    | zero =>
      intro hlt _
      have e0 : (((u :: l)[0]'hlt) = u) := List.getElem_cons_zero u l hlt
      rw [e0]
    | succ s ih =>
      intro hlt hsj
      have hlt_s : s < (u :: l).length := by omega
      have hsj_s : s < t + 1 := by omega
      have hstep : ((((u :: l)[s]'hlt_s), BallDir.fromChild)) ∈
          b.ballNext K ((((u :: l)[s + 1]'hlt), BallDir.fromChild)) := by
        have hedge : b.Edge ((((u :: l)[s]'hlt_s))) ((((u :: l)[s + 1]'hlt))) :=
          hchain.getElem s hlt
        have hsK : (((u :: l)[s + 1]'hlt)) ∉ K := hmin (s + 1) hlt hsj
        exact (bb_b_next_fc_out b K _ hsK _ _).mpr (Or.inl ⟨rfl, hedge⟩)
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep)
        (ih hlt_s hsj_s)
  have hlt_t : t < (u :: l).length := by omega
  have hdown_t := hdown (t + 1) hjlen (by omega)
  have hup_t := hup t hlt_t (by omega)
  have hfirst : ((((u :: l)[t]'hlt_t), BallDir.fromChild)) ∈
      b.ballNext K ((((u :: l)[t + 1]'hjlen), BallDir.fromParent)) := by
    have hedge : b.Edge ((((u :: l)[t]'hlt_t))) ((((u :: l)[t + 1]'hjlen))) :=
      hchain.getElem t hjlen
    exact (bb_b_next_fp_in b K _ hjmem _ _).mpr ⟨rfl, hedge⟩
  have hupfull := Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single hfirst) hup_t
  have hlast_step : (v, BallDir.fromChild) ∈ b.ballNext K (u, BallDir.fromChild) :=
    (bb_b_next_fc_out b K u huK v _).mpr (Or.inl ⟨rfl, huv⟩)
  exact (hdown_t.trans hupfull).trans (Relation.ReflTransGen.single hlast_step)

private theorem bb_b_reach_of_path {α : Type*} {n : ℕ}
    (b : BayesNet α n) (J K : Finset (Fin n)) (hJK : Disjoint J K)
    (x y : Fin n) (p : List (Fin n))
    (hxJ : x ∈ J) (hchain : p.IsChain b.Adj)
    (hhead : p.head? = some x) (hlast : p.getLast? = some y)
    (hunblock : ∀ (t : ℕ) (_ : t + 2 < p.length),
      ¬ b.BlockedAt (K : Set (Fin n)) p[t] p[t + 1] p[t + 2]) :
    ∃ d : BallDir, b.BallReach J K (y, d) := by
  have hne : p ≠ [] := by
    intro hemp
    rw [hemp] at hhead
    simp at hhead
  have hlen0 : 0 < p.length := by
    rcases p with (_ | ⟨hd, tl⟩)
    · exact absurd rfl hne
    · simp
  have hp0 : p[0]'hlen0 = x := by
    obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp hhead
    exact List.getElem_cons_zero x ys _
  have hlenm1 : p.length - 1 < p.length := by omega
  have hplast : p[p.length - 1]'hlenm1 = y := by
    have h1 : y = p.getLast hne := by
      have hget := List.getLast?_eq_some_getLast hne
      rw [hlast] at hget
      simpa using hget
    have h2 := List.getLast_eq_getElem hne
    exact h2.symm.trans h1.symm
  have hclose : ∀ {u v : Fin n × BallDir}, b.BallReach J K u →
      Relation.ReflTransGen (fun a c => c ∈ b.ballNext K a) u v →
      b.BallReach J K v := by
    intro u v hreach hstep
    simp only [BallReach] at hreach ⊢
    obtain ⟨j0, hj0, hrtc⟩ := hreach
    exact ⟨j0, hj0, hrtc.trans hstep⟩
  have main : ∀ (i : ℕ) (hi : i < p.length),
      ∃ d : BallDir, b.BallReach J K (p[i]'hi, d) ∧
        (i = 0 → d = BallDir.fromChild) ∧
        (∀ (jj : ℕ) (hj : jj < p.length), i = jj + 1 →
          (b.Edge (p[jj]'hj) (p[i]'hi) → d = BallDir.fromParent) ∧
          (b.Edge (p[i]'hi) (p[jj]'hj) → d = BallDir.fromChild)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨BallDir.fromChild, ?_, fun _ => rfl, ?_⟩
      · have hp0' : p[0]'hi = x := hp0
        rw [hp0']
        exact ⟨x, hxJ, Relation.ReflTransGen.refl⟩
      · intro jj hj heq
        omega
    | succ n ih =>
      intro hi
      have hn : n < p.length := by omega
      obtain ⟨d, hreach, hz, hdir⟩ := ih hn
      have hedge : b.Adj (p[n]'hn) (p[n + 1]'hi) := hchain.getElem n hi
      simp only [Adj] at hedge
      cases hedge with
      | inl he1 =>
        refine ⟨BallDir.fromParent, ?_, ?_, ?_⟩
        · by_cases hn0 : n = 0
          · subst hn0
            have hd : d = BallDir.fromChild := hz rfl
            subst hd
            have hx0 : p[0]'hn = x := hp0
            have huK : p[0]'hn ∉ K := by
              rw [hx0]
              exact Finset.disjoint_left.mp hJK hxJ
            have hstep : ((p[0 + 1]'hi, BallDir.fromParent)) ∈
                b.ballNext K ((p[0]'hn, BallDir.fromChild)) :=
              (bb_b_next_fc_out b K _ huK _ _).mpr (Or.inr ⟨rfl, he1⟩)
            exact hclose hreach (Relation.ReflTransGen.single hstep)
          · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            have hjm : m < p.length := by omega
            have hdir' := hdir m hjm rfl
            have hedge_pre : b.Adj (p[m]'hjm) (p[m + 1]'hn) :=
              hchain.getElem m hn
            simp only [Adj] at hedge_pre
            cases hedge_pre with
            | inl ewu =>
              have hd : d = BallDir.fromParent := hdir'.1 ewu
              subst hd
              by_cases hmu : p[m + 1]'hn ∈ K
              · have hunb := hunblock m hi
                simp only [BlockedAt] at hunb
                have hnc : ¬ (b.Edge (p[m]'hjm) (p[m + 1]'hn) ∧
                    b.Edge (p[m + 1 + 1]'hi) (p[m + 1]'hn)) :=
                  fun h => (Edge.not_edge _ he1) h.2
                exact (hunb (Or.inr ⟨hnc, Finset.mem_coe.mpr hmu⟩)).elim
              · have hstep : ((p[m + 1 + 1]'hi, BallDir.fromParent)) ∈
                    b.ballNext K ((p[m + 1]'hn, BallDir.fromParent)) :=
                  (bb_b_next_fp_out b K _ hmu _ _).mpr ⟨rfl, he1⟩
                exact hclose hreach (Relation.ReflTransGen.single hstep)
            | inr euw =>
              have hd : d = BallDir.fromChild := hdir'.2 euw
              subst hd
              have hne_wu : ¬ b.Edge (p[m]'hjm) (p[m + 1]'hn) :=
                Edge.not_edge _ euw
              have hunb := hunblock m hi
              simp only [BlockedAt] at hunb
              have huK : p[m + 1]'hn ∉ K := fun hk =>
                hunb (Or.inr ⟨fun h => hne_wu h.1, Finset.mem_coe.mpr hk⟩)
              have hstep : ((p[m + 1 + 1]'hi, BallDir.fromParent)) ∈
                  b.ballNext K ((p[m + 1]'hn, BallDir.fromChild)) :=
                (bb_b_next_fc_out b K _ huK _ _).mpr (Or.inr ⟨rfl, he1⟩)
              exact hclose hreach (Relation.ReflTransGen.single hstep)
        · intro hcon
          omega
        · intro jj hj heq
          have hjn : jj = n := by omega
          subst hjn
          constructor
          · intro _
            rfl
          · intro he2
            exact absurd he2 (Edge.not_edge _ he1)
      | inr he2 =>
        refine ⟨BallDir.fromChild, ?_, ?_, ?_⟩
        · by_cases hn0 : n = 0
          · subst hn0
            have hd : d = BallDir.fromChild := hz rfl
            subst hd
            have hx0 : p[0]'hn = x := hp0
            have huK : p[0]'hn ∉ K := by
              rw [hx0]
              exact Finset.disjoint_left.mp hJK hxJ
            have hstep : ((p[0 + 1]'hi, BallDir.fromChild)) ∈
                b.ballNext K ((p[0]'hn, BallDir.fromChild)) :=
              (bb_b_next_fc_out b K _ huK _ _).mpr (Or.inl ⟨rfl, he2⟩)
            exact hclose hreach (Relation.ReflTransGen.single hstep)
          · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            have hjm : m < p.length := by omega
            have hdir' := hdir m hjm rfl
            have hedge_pre : b.Adj (p[m]'hjm) (p[m + 1]'hn) :=
              hchain.getElem m hn
            simp only [Adj] at hedge_pre
            cases hedge_pre with
            | inl ewu =>
              have hd : d = BallDir.fromParent := hdir'.1 ewu
              subst hd
              by_cases hmu : p[m + 1]'hn ∈ K
              · have hstep : ((p[m + 1 + 1]'hi, BallDir.fromChild)) ∈
                    b.ballNext K ((p[m + 1]'hn, BallDir.fromParent)) :=
                  (bb_b_next_fp_in b K _ hmu _ _).mpr ⟨rfl, he2⟩
                exact hclose hreach (Relation.ReflTransGen.single hstep)
              · have hunb := hunblock m hi
                simp only [BlockedAt] at hunb
                have hA : ¬ (b.Edge (p[m]'hjm) (p[m + 1]'hn) ∧
                    b.Edge (p[m + 1 + 1]'hi) (p[m + 1]'hn) ∧
                    ∀ dd, b.IsDescendant (p[m + 1]'hn) dd →
                      dd ∉ (K : Set (Fin n))) := fun h => hunb (Or.inl h)
                have hopen : ¬ ∀ dd, b.IsDescendant (p[m + 1]'hn) dd →
                    dd ∉ (K : Set (Fin n)) :=
                  fun hall => hA ⟨ewu, he2, hall⟩
                push Not at hopen
                obtain ⟨dsc, hdesc, hmemK⟩ := hopen
                have hex : ∃ dsc : Fin n,
                    b.IsDescendant (p[m + 1]'hn) dsc ∧ dsc ∈ K :=
                  ⟨dsc, hdesc, Finset.mem_coe.mp hmemK⟩
                have hdet := bb_b_detour b K _ _ he2 hmu hex
                exact hclose hreach hdet
            | inr euw =>
              have hd : d = BallDir.fromChild := hdir'.2 euw
              subst hd
              have hne_wu : ¬ b.Edge (p[m]'hjm) (p[m + 1]'hn) :=
                Edge.not_edge _ euw
              have hunb := hunblock m hi
              simp only [BlockedAt] at hunb
              have huK : p[m + 1]'hn ∉ K := fun hk =>
                hunb (Or.inr ⟨fun h => hne_wu h.1, Finset.mem_coe.mpr hk⟩)
              have hstep : ((p[m + 1 + 1]'hi, BallDir.fromChild)) ∈
                  b.ballNext K ((p[m + 1]'hn, BallDir.fromChild)) :=
                (bb_b_next_fc_out b K _ huK _ _).mpr (Or.inl ⟨rfl, he2⟩)
              exact hclose hreach (Relation.ReflTransGen.single hstep)
        · intro hcon
          omega
        · intro jj hj heq
          have hjn : jj = n := by omega
          subst hjn
          constructor
          · intro he1'
            exact absurd he1' (Edge.not_edge _ he2)
          · intro _
            rfl
  have hmain := main (p.length - 1) hlenm1
  obtain ⟨d, hreach, -, -⟩ := hmain
  rw [hplast] at hreach
  exact ⟨d, hreach⟩

/-- **Completeness of Bayes-ball.** If $J$ is disjoint from $K$, $y \notin K$, and $K$ does not
d-separate $J$ from $\{y\}$, then the ball visits $y$. -/
theorem bayesBall_complete {J K : Finset (Fin n)} {y : Fin n} (hJK : Disjoint J K)
    (hyK : y ∉ K) (h : ¬ b.DSeparated (J : Set (Fin n)) {y} (K : Set (Fin n))) :
    y ∈ b.bayesBallRelevant J K := by
  simp only [DSeparated] at h
  push Not at h
  obtain ⟨x, hxJ, y', hymem, p, hpath, hnblock⟩ := h
  have hy' : y' = y := Set.mem_singleton_iff.mp hymem
  subst hy'
  have hxJ' : x ∈ J := Finset.mem_coe.mp hxJ
  simp only [IsPath] at hpath
  obtain ⟨-, hchain, hhead, hlast⟩ := hpath
  simp only [PathBlocked] at hnblock
  push Not at hnblock
  obtain ⟨d, hreach⟩ := bb_b_reach_of_path b J K hJK x y' p hxJ' hchain hhead
    hlast hnblock
  have hmem : (y', d) ∈ (b.bayesBallM J K).ret :=
    (b.mem_bayesBallM_ret_iff J K (y', d)).mpr hreach
  simp only [bayesBallRelevant, Finset.mem_filter]
  have hyK' : y' ∉ K := hyK
  cases d with
  | fromChild => exact ⟨Finset.mem_univ y', hyK', Or.inl hmem⟩
  | fromParent => exact ⟨Finset.mem_univ y', hyK', Or.inr hmem⟩

/-- **Bayes-ball decides d-separation from a node.** For $J$ disjoint from $K$ and $y \notin K$,
the node $y$ is relevant to $J$ given $K$ iff $K$ does not d-separate $J$ from $\{y\}$. -/
theorem mem_bayesBallRelevant_iff {J K : Finset (Fin n)} {y : Fin n} (hJK : Disjoint J K)
    (hyK : y ∉ K) :
    y ∈ b.bayesBallRelevant J K ↔ ¬ b.DSeparated (J : Set (Fin n)) {y} (K : Set (Fin n)) := by
  constructor
  · exact b.bayesBall_sound
  · exact b.bayesBall_complete hJK hyK

/-- **Bayes-ball decides d-separation** (Shachter 1998, Theorem 2, graph part). For $J$ and $L$
disjoint from $K$, the set $K$ d-separates $J$ from $L$ iff no node of $L$ is relevant to $J$
given $K$. -/
theorem dSeparated_iff_disjoint_bayesBallRelevant {J K L : Finset (Fin n)}
    (hJK : Disjoint J K) (hLK : Disjoint L K) :
    b.DSeparated (J : Set (Fin n)) (L : Set (Fin n)) (K : Set (Fin n)) ↔
      Disjoint L (b.bayesBallRelevant J K) := by
  constructor
  · intro hsep
    rw [Finset.disjoint_left]
    intro y hyL
    rw [b.mem_bayesBallRelevant_iff hJK (Finset.disjoint_left.mp hLK hyL)]
    intro hcon
    apply hcon
    intro x hx y' hymem p hpath
    have hy'L : y' ∈ (L : Set (Fin n)) := by
      rw [Set.mem_singleton_iff.mp hymem]
      exact Finset.mem_coe.mpr hyL
    exact hsep x hx y' hy'L p hpath
  · intro hdisj x hx y hymem p hpath
    by_contra hnblock
    have hyL : y ∈ L := Finset.mem_coe.mp hymem
    have hyK : y ∉ K := Finset.disjoint_left.mp hLK hyL
    have hmem : y ∈ b.bayesBallRelevant J K := by
      rw [b.mem_bayesBallRelevant_iff hJK hyK]
      intro hcon
      exact hnblock
        (hcon x hx y (Set.mem_singleton_iff.mpr rfl) p hpath)
    exact (Finset.disjoint_left.mp hdisj hyL) hmem

private theorem bb_a_time_loop_le {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (fuel : ℕ)
    (work : List (Fin n × BallDir))
    (vis : Finset (Fin n × BallDir)) :
    (ballLoop (b.ballNext K) fuel work vis).time ≤ work.length +
      2 * ((3 * b.numEdges) -
        ∑ s ∈ vis, (b.ballNext K s).length) := by
  induction fuel generalizing work vis with
  | zero =>
    simp [ballLoop]
  | succ fuel ih =>
    cases work with
    | nil =>
      simp [ballLoop]
    | cons hd tl =>
      by_cases hmem : hd ∈ vis
      · have htime : (ballLoop (b.ballNext K) (fuel + 1) (hd :: tl)
            vis).time =
            1 + (ballLoop (b.ballNext K) fuel tl vis).time := by
          simp [ballLoop, hmem]
        have hlen : (hd :: tl).length = tl.length + 1 :=
          List.length_cons
        have hih := ih tl vis
        omega
      · have htime : (ballLoop (b.ballNext K) (fuel + 1) (hd :: tl)
            vis).time = 1 +
            ((b.ballNext K hd).length +
              (ballLoop (b.ballNext K) fuel ((b.ballNext K hd) ++ tl)
                (insert hd vis)).time) := by
          simp [ballLoop, hmem]
        have hsum : ∑ s ∈ insert hd vis,
            (b.ballNext K s).length =
            (b.ballNext K hd).length +
              ∑ s ∈ vis, (b.ballNext K s).length :=
          Finset.sum_insert hmem
        have hlen1 : (hd :: tl).length = tl.length + 1 :=
          List.length_cons
        have hlen2 : ((b.ballNext K hd) ++ tl).length =
            (b.ballNext K hd).length + tl.length :=
          List.length_append
        have hih := ih ((b.ballNext K hd) ++ tl)
          (insert hd vis)
        have hle1 := bb_a_sum_vis_le b K vis
        have hle2 := bb_a_sum_vis_le b K (insert hd vis)
        omega

/-- **Linear step bound** (Shachter 1998, Theorem 4). Under the cost model of the module
documentation, the search takes at most $n + |J| + 7|E|$ steps, where
$|E| = \sum_k |\mathrm{pa}(k)|$ is the number of edges. -/
theorem bayesBallM_time_le (J K : Finset (Fin n)) :
    (b.bayesBallM J K).time ≤ n + J.card + 7 * b.numEdges := by
  have htime_eq : (b.bayesBallM J K).time = (n + b.numEdges) +
      (ballLoop (b.ballNext K) (J.card + 3 * b.numEdges + 1)
        (((List.finRange n).filter (· ∈ J)).map
          (·, BallDir.fromChild))
        (∅ : Finset (Fin n × BallDir))).time := by
    simp [bayesBallM, ballNext]
  have hloop := bb_a_time_loop_le b K (J.card + 3 * b.numEdges + 1)
    (((List.finRange n).filter (· ∈ J)).map (·, BallDir.fromChild))
    (∅ : Finset (Fin n × BallDir))
  have hlen : ((((List.finRange n).filter (· ∈ J)).map
      (·, BallDir.fromChild))).length = J.card :=
    bb_a_initWork_length J
  have hsum : ∑ s ∈ (∅ : Finset (Fin n × BallDir)),
      (b.ballNext K s).length = 0 :=
    Finset.sum_empty
  omega

end BayesNet

end Cslib.MachineLearning.GraphicalModels
