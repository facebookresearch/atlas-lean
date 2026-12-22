/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.LabeledDigraph
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Rotate
public import Mathlib.Logic.Function.Iterate
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The last-exit proof of the BEST theorem

Edges, rather than their endpoint pairs, are the letters of a tour. The edge-label map is
irrelevant: even parallel edges carrying the same label remain distinguishable.
-/
namespace MetaMathlibExt.LabeledDigraph.LastExit
open Finset
variable {V E L : Type*} (G : LabeledDigraph V E L) [DecidableEq V]

/-- **Walk spelled by an edge word.** The word must follow the directed endpoints in order
from its specified initial vertex to its specified final vertex. The empty word stays put.

Source: van Aardenne-Ehrenfest and de Bruijn, [§3, pp.
207–208](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=6), for balanced
positive degrees, distinct arcs, loops, parallel arcs and cyclic circuits. Farrell and Levine,
[*Multi-Eulerian tours of directed graphs*, p.
1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p21/pdf#page=1), for
the directed edge convention. -/
@[expose] public def Walk : V → List E → V → Prop
  | x, [], y => x = y
  | x, e :: l, y => G.src e = x ∧ Walk (G.tgt e) l y

/-- **Departure lists of a tour.** At $x$, record in chronological order the edges
of the word whose source is $x$. These lists retain the identities of individual arcs.

Source: van Aardenne-Ehrenfest and de Bruijn, [§6, Theorems 5a–5b and (6.1), pp.
212–213](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=11), for the
last-exit tree, fixed first arc, local orders and their forced traversal. D. Grinberg, [*Math
530 Spring 2022, Lecture 17: Trees*, §1.1, pp.
2–4](https://darijgrinberg.gitlab.io/t/22s/lec17.pdf#page=2), for the last-exit encoding. -/
@[expose] public def departures (l : List E) (x : V) := l.filter fun e => decide (G.src e = x)

private lemma row_cons (e : E) (l : List E) (v : V) : departures G (e :: l) v =
    (if G.src e = v then [e] else []) ++ departures G l v := by
  simp [departures]; split_ifs <;> simp_all

/-- **Decoder for ordered departures.** Starting at a vertex, use the first remaining edge
in its queue, erase that occurrence, and continue at its target. Stop at an empty queue
or when fuel is exhausted. Total queue length suffices as fuel.

Source: van Aardenne-Ehrenfest and de Bruijn, [§6, Theorems 5a–5b and (6.1), pp.
212–213](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=11), for the
last-exit tree, fixed first arc, local orders and their forced traversal. Grinberg, [Lecture
17, proof of Theorem 1.1.2, §1.1](https://darijgrinberg.gitlab.io/t/22s/lec17.pdf), for
following prescribed local orders. -/
@[expose] public def decode : ℕ → V → (V → List E) → List E
  | 0, _, _ => []
  | k + 1, x, q => match q x with
    | [] => []
    | e :: l => e :: decode k (G.tgt e) (Function.update q x l)

private lemma decode_word {l : List E} {x y : V} (h : Walk G x l y) (k : ℕ)
    (enough : l.length ≤ k) :
    decode G k x (departures G l) = l := by
  induction l generalizing k x with
  | nil => cases k <;> rfl
  | cons e l ih =>
    obtain ⟨eq, path⟩ := h; subst x; cases k with
    | zero => simp at enough
    | succ k =>
      have pop : Function.update (departures G (e :: l)) (G.src e) (departures G l (G.src e)) =
          departures G l := by
        funext v; by_cases hv : v = G.src e <;> simp [Function.update, row_cons, hv, Ne.symm]
      simp [decode, row_cons, pop, ih path k (by simpa using enough)]

variable [Fintype V]
private def size (q : V → List E) := ∑ x, (q x).length
private def arrivals (q : V → List E) (v : V) := ∑ x, (q x).countP fun e => decide (G.tgt e = v)
private def Sound (q : V → List E) := ∀ x, ∀ e ∈ q x, G.src e = x
private lemma sum_pop (f : V → List E → ℕ) (q : V → List E) {x : V} (l : List E) :
    ∑ v, f v (Function.update q x l v) = f x l + ∑ v ∈ univ.erase x, f v (q v) := by
  rw [← add_sum_erase _ _ (mem_univ x), Function.update_self]; congr 1
  apply sum_congr rfl; intro v hv; rw [Function.update_of_ne (ne_of_mem_erase hv)]

private lemma consume (k : ℕ) (x : V) (q : V → List E) (ok : Sound G q) (fuel : size q ≤ k) :
    ∃ y r, Walk G x (decode G k x q) y ∧ r y = [] ∧
      (∀ v, q v = departures G (decode G k x q) v ++ r v) ∧
      ∀ v, (r v).length + (if x = v then 1 else 0) + arrivals G q v =
        arrivals G r v + (if y = v then 1 else 0) + (q v).length := by
  induction k generalizing x q with
  | zero =>
    refine ⟨x, q, rfl, ?_, by simp [decode, departures], fun v => by omega⟩
    have h : (q x).length ≤ size q :=
      single_le_sum (f := fun v => (q v).length) (fun _ _ => Nat.zero_le _) (mem_univ x)
    exact List.length_eq_zero_iff.mp (by omega)
  | succ k ih =>
    cases eq : q x with
    | nil =>
      rw [show decode G (k + 1) x q = [] by simp [decode, eq]]
      exact ⟨x, q, rfl, eq, by simp [departures], fun v => by omega⟩
    | cons e l =>
      let q' := Function.update q x l; have src := ok x e (eq ▸ List.mem_cons_self)
      have sound : Sound G q' := by
        intro v f hf; by_cases hv : v = x
        · subst v; apply ok x; rw [eq]; exact List.mem_cons_of_mem _ (by simpa [q'] using hf)
        · apply ok v; simpa [q', Function.update_of_ne hv] using hf
      have diff : size q = size q'+1 := by
        unfold size; rw [sum_pop]; rw [← add_sum_erase _ _ (mem_univ x), eq]; simp; omega
      obtain ⟨y, r, path, stuck, rows, conserve⟩ := ih (G.tgt e) q' sound (by omega)
      have go : decode G (k + 1) x q = e :: decode G k (G.tgt e) q' := by simp [decode, eq, q']
      refine ⟨y, r, go ▸ ⟨src, path⟩, stuck, ?_, ?_⟩
      · intro v; rw [go, row_cons, src, List.append_assoc, ← rows]
        by_cases h : x = v
        · subst v; simp [q', eq]
        · simp [q', h, Function.update_of_ne (Ne.symm h)]
      · intro v
        have inDiff : arrivals G q v = arrivals G q' v + (if G.tgt e = v then 1 else 0) := by
          unfold arrivals; rw [sum_pop, ← add_sum_erase _ _ (mem_univ x), eq]
          simp [List.countP_cons]; split_ifs <;> omega
        have outDiff : (q v).length = (q' v).length + (if x = v then 1 else 0) := by
          by_cases h : x = v
          · subst v; simp [q', eq]
          · simp [q', h, Function.update_of_ne (Ne.symm h)]
        have h := conserve v; omega

/-- **In-arborescence from selected departures.** Away from $r$, following the selected arc
at each vertex must eventually reach $r$. The orbit condition is independent of which
arc is put in the root slot: it stops at the first visit there. The source condition on
selected arcs is imposed by the tree encoding below.

Source: van Aardenne-Ehrenfest and de Bruijn, [§6, Theorems 5a–5b and (6.1), pp.
212–213](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=11), for the
last-exit tree, fixed first arc, local orders and their forced traversal. Grinberg, [Lecture
17, §1.1, Theorem 1.1.3 and Claim 1, pp.
1–5](https://darijgrinberg.gitlab.io/t/22s/lec17.pdf#page=4). -/
@[expose] public def LeadsTo (r : V) (p : V → E) : Prop := ∀ x, ∃ n : ℕ, (G.tgt ∘ p)^[n] x = r

private lemma no_remains (q : V → List E) (r : V) (p : V → E)
    (balance : ∀ v, arrivals G q v = (q v).length) (ok : Sound G q)
    (last : ∀ v, v ≠ r → (q v).getLast? = some (p v)) (tree : LeadsTo G r p) :
    let l := decode G (size q) r q
    Walk G r l r ∧ ∀ v, departures G l v = q v := by
  intro l; obtain ⟨y, rem, path, stuck, rows, flow⟩ := consume G (size q) r q ok le_rfl
  have root : y = r := by
    by_contra ne; have h := flow y; rw [balance, stuck] at h; simp [Ne.symm ne] at h
  subst y
  have same (v : V) : arrivals G rem v = (rem v).length := by
    have h := flow v; rw [balance] at h; omega
  have step {v} (live : rem v ≠ []) : rem (G.tgt (p v)) ≠ [] := by
    have ne : v ≠ r := fun eq => live (eq ▸ stuck)
    have h := last v ne; rw [rows, List.getLast?_append_of_ne_nil _ live] at h
    have mem : p v ∈ rem v := List.mem_of_mem_getLast? h
    have small : 0 < (rem v).countP (fun e => decide (G.tgt e = G.tgt (p v))) := by
      apply List.countP_pos_iff.mpr; exact ⟨p v, mem, by simp⟩
    have bd : (rem v).countP (fun e => decide (G.tgt e = G.tgt (p v))) ≤
        arrivals G rem (G.tgt (p v)) :=
      single_le_sum (f := fun u => (rem u).countP (fun e => decide (G.tgt e = G.tgt (p v))))
        (fun _ _ => Nat.zero_le _) (mem_univ v)
    have := small.trans_le (bd.trans_eq (same _)); exact List.ne_nil_of_length_pos this
  refine ⟨path, fun v => ?_⟩; by_cases empty : rem v = []
  · simpa [empty] using (rows v).symm
  · have live (n : ℕ) : rem ((G.tgt ∘ p)^[n] v) ≠ [] := by
      induction n with
      | zero => exact empty
      | succ n ih => rw [Function.iterate_succ_apply']; exact step ih
    obtain ⟨n, hit⟩ := tree v; exact (live n (hit ▸ stuck)).elim

-- The last visit to a set not containing the terminal vertex crosses its boundary.
omit [Fintype V] in
private lemma last_cross {l : List E} {x r : V} (path : Walk G x l r) (S : Set V) (nr : r ∉ S)
    (visit : ∃ e ∈ l, G.src e ∈ S) :
    ∃ v ∈ S, ∃ e, (departures G l v).getLast? = some e ∧ G.tgt e ∉ S := by
  classical
  induction l generalizing x with
  | nil => simp at visit
  | cons e l ih =>
    obtain ⟨src, tail⟩ := path
    by_cases more : ∃ j ∈ l, G.src j ∈ S
    · obtain ⟨v, hv, j, fin, out⟩ := ih tail more
      have ne : departures G l v ≠ [] := fun h => by simp [h] at fin
      exact ⟨v, hv, j, by rw [row_cons, List.getLast?_append_of_ne_nil _ ne, fin], out⟩
    · have start : G.src e ∈ S := by simpa [more] using visit
      have noRow : departures G l (G.src e) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr; intro j mem
        obtain ⟨hj, hsrc⟩ := List.mem_filter.mp mem
        exact more ⟨j, hj, of_decide_eq_true hsrc ▸ start⟩
      refine ⟨G.src e, start, e, by simp [row_cons, noRow], ?_⟩
      intro inside; cases l with
      | nil => have eq : G.tgt e = r := tail; exact nr (eq ▸ inside)
      | cons f rest => exact more ⟨f, List.mem_cons_self, tail.1 ▸ inside⟩

omit [Fintype V] in
private lemma tree_of_walk {r : V} {l : List E} (path : Walk G r l r) (p : V → E)
    (last : ∀ v, v ≠ r → (departures G l v).getLast? = some (p v)) : LeadsTo G r p := by
  classical
  let S : Set V := {v | ¬ ∃ n : ℕ, (G.tgt ∘ p)^[n] v = r}
  have root : r ∉ S := fun no => no ⟨0, rfl⟩
  intro x; by_contra bad
  have hx : x ∈ S := bad; have ne : x ≠ r := fun eq => root (eq ▸ hx)
  have mem := List.mem_of_mem_getLast? (last x ne)
  obtain ⟨inL, source⟩ := List.mem_filter.mp mem
  obtain ⟨v, hv, e, h, out⟩ := last_cross G path S root
    ⟨p x, inL, (of_decide_eq_true source).symm ▸ hx⟩
  have ve : v ≠ r := fun eq => root (eq ▸ hv); rw [last v ve] at h
  obtain rfl := Option.some.inj h
  have reach : ∃ n : ℕ, (G.tgt ∘ p)^[n] (G.tgt (p v)) = r := not_not.mp out
  obtain ⟨n, endpt⟩ := reach; exact hv ⟨n + 1, by rw [Function.iterate_succ_apply]; exact endpt⟩

variable [Fintype E]
/-- **Outgoing arc set.** All edge identities with a given source, including loops and
parallel arcs. Its cardinality is the outdegree.

Source: van Aardenne-Ehrenfest and de Bruijn, [§3, pp.
207–208](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=6), for balanced
positive degrees, distinct arcs, loops, parallel arcs and cyclic circuits. Farrell and Levine,
[Theorem 1, p.
2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p21/pdf#page=2). -/
@[expose] public def outgoing (x : V) : Finset E := univ.filter (fun e => G.src e = x)

/-- **Balanced directed degrees.** At each vertex the outdegree equals the indegree,
counting arcs with multiplicity, a loop once in each degree.

Source: van Aardenne-Ehrenfest and de Bruijn, [§3, pp.
207–208](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=6), for balanced
positive degrees, distinct arcs, loops, parallel arcs and cyclic circuits. Farrell and Levine,
[pp. 1–2, Theorem
1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p21/pdf#page=2). -/
@[expose] public def Balanced : Prop :=
  ∀ x, (outgoing G x).card = (univ.filter (fun e => G.tgt e = x)).card

private def Full (q : V → List E) := ∀ x, (q x).Perm (outgoing G x).toList
private lemma degree_balance {q : V → List E} (full : Full G q) (bal : Balanced G) :
    ∀ v, arrivals G q v = (q v).length := by
  classical
  intro v; rw [(full v).length_eq, length_toList, bal]
  let target := univ.filter (fun e => G.tgt e = v)
  have eq (x) : (q x).countP (fun e => decide (G.tgt e = v)) =
      (target.filter (fun e => G.src e = x)).card := by
    rw [List.countP_eq_length_filter]; apply List.Perm.length_eq ?_ |>.trans (length_toList _)
    apply (List.perm_ext_iff_of_nodup
      ((full x).nodup_iff.mpr (nodup_toList _)|>.filter _) (nodup_toList _)).mpr
    intro e; simp [target, List.mem_filter, (full x).mem_iff, outgoing, and_comm]
  unfold arrivals; simp_rw [eq]
  exact (card_eq_sum_card_fiberwise (f := G.src) (s := target) (t := univ)
    (fun _ _ => mem_univ _)).symm

omit [Fintype V] in
private lemma all_rows (l : List E) : Full G (departures G l) ↔ l.Perm univ.toList := by
  classical
  have base (x : V) : (departures G (univ : Finset E).toList x).Perm (outgoing G x).toList := by
    apply (List.perm_ext_iff_of_nodup ((nodup_toList _).filter _) (nodup_toList _)).mpr
    intro e; simp [outgoing]
  constructor
  · intro h; apply List.perm_iff_count.mpr; intro e
    have eq := List.perm_iff_count.mp ((h (G.src e)).trans (base _).symm) e
    simpa only [departures, List.count_filter (p := fun j => decide (G.src j = G.src e))
      (a := e) (by simp)] using eq
  · intro h x; exact (h.filter _).trans (base x)

private lemma size_full {q : V → List E} (full : Full G q) : size q = Fintype.card E := by
  unfold size; simp only [(full _).length_eq, length_toList, outgoing]
  exact (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := G.src)
    (fun _ _ => mem_univ _)).symm

omit [Fintype V] in
/-- **Exact last-exit test for prescribed departure orders.** On a balanced directed
multigraph, let each queue list all outgoing arcs exactly once. If its last arc away from
$r$ is $p(v)$, the decoder gives a closed Euler tour from $r$ respecting every queue
exactly when the selected arcs lead to $r$. The root queue has no last-arc constraint.

Source: van Aardenne-Ehrenfest and de Bruijn, [§6, Theorems 5a–5b and (6.1), pp.
212–213](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=11), for the
last-exit tree, fixed first arc, local orders and their forced traversal. Grinberg, [Lecture
17, §1.1, proof of Theorem 1.1.2, Claims 1 and
2](https://darijgrinberg.gitlab.io/t/22s/lec17.pdf#page=4), for the last-exit and
reconstruction directions. -/
public theorem decode_iff (bal : Balanced G) (r : V) (q : V → List E) (p : V → E)
    (full : ∀ x, (q x).Perm (outgoing G x).toList)
    (last : ∀ x, x ≠ r → (q x).getLast? = some (p x)) :
    let word := decode G (Fintype.card E) r q
    (Walk G r word r ∧ word.Perm univ.toList ∧ departures G word = q) ↔ LeadsTo G r p := by
  have finiteV : Finite V := Finite.of_surjective (fun e : Option E => e.elim r G.src) (by
    intro v; by_cases eq : v = r
    · exact ⟨none, eq.symm⟩
    · have mem := (full v).mem_iff.mp (List.mem_of_mem_getLast? (last v eq))
      exact ⟨some (p v), (mem_filter.mp (mem_toList.mp mem)).2⟩)
  let _ := Fintype.ofFinite V
  intro word; constructor
  · rintro ⟨h, _, eq⟩; exact tree_of_walk G h p (by rwa [eq])
  · intro tree
    have ok : Sound G q := fun x e he =>
      (mem_filter.mp (mem_toList.mp ((full x).mem_iff.mp he))).2
    obtain ⟨walk, rows⟩ := no_remains G q r p (degree_balance G full bal) ok last tree
    rw [size_full G full] at walk rows; have eq : departures G word = q := funext rows
    exact ⟨walk, (all_rows G word).mp (eq ▸ full), eq⟩

/-- **Euler tours with specified first arc.** Count linear edge words, starting and
ending at the source of the specified edge, with this edge first. Every edge identity
must occur exactly once. Neither cyclic shifts nor reversals are identified here.

Source: van Aardenne-Ehrenfest and de Bruijn, [§3, pp.
207–208](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=6), for balanced
positive degrees, distinct arcs, loops, parallel arcs and cyclic circuits. Fixing the first
edge chooses one representative per cyclic circuit. Farrell and Levine, [Theorem 1, p.
2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p21/pdf#page=2), for
the fixed-first-edge normalization. -/
public abbrev Tours (first : E) := {l : List E // Walk G (G.src first) l (G.src first) ∧
  l.head? = some first ∧ l.Perm univ.toList}

/-- **Rooted last-exit trees with a fixed root slot.** A choice of one arc out of every
nonroot vertex is an in-arborescence when following it reaches the root. Store the
prescribed initial arc at the root only as a placeholder; it is not a tree edge.

Source: van Aardenne-Ehrenfest and de Bruijn, [§6, Theorems 5a–5b and (6.1), pp.
212–213](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=11), for the
last-exit tree, fixed first arc, local orders and their forced traversal. Farrell and Levine,
[Theorem 1 and the definition following it, p.
2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p21/pdf#page=2). -/
public abbrev Trees (first : E) := {p : V → E // p (G.src first) = first ∧
  (∀ v, G.src (p v) = v) ∧ LeadsTo G (G.src first) p}

/-- **Linear orders on a set of distinct arcs.** These are lists containing the specified
arc identities once each. There are factorially many, including one empty order.

Source: van Aardenne-Ehrenfest and de Bruijn, [§6, Theorems 5a–5b and (6.1), pp.
212–213](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=11), for the
last-exit tree, fixed first arc, local orders and their forced traversal. Grinberg, [Lecture
17, §1.1, Claim 2, pp. 5 ff.](https://darijgrinberg.gitlab.io/t/22s/lec17.pdf#page=5), for the
orders of the remaining arcs. -/
public abbrev Orders (s : Finset E) := {l : List E // l.Perm s.toList}

variable [DecidableEq E]
omit [Fintype E] in
private lemma erase_order {s : Finset E} {l : List E} (ord : l.Perm s.toList) (e : E) :
    (l.erase e).Perm (s.erase e).toList := by
  apply Multiset.coe_eq_coe.mp
  rw [← Multiset.coe_erase, Multiset.coe_eq_coe.mpr ord, Finset.coe_toList, Finset.coe_toList,
    Finset.erase_val]

omit [Fintype E] in
private lemma insert_order {s : Finset E} {p : E} (mem : p ∈ s) (u : Orders (s.erase p)) :
    (p :: u.val).Perm s.toList ∧ (u.val ++ [p]).Perm s.toList := by
  have nd := u.prop.nodup_iff.mpr (nodup_toList _)
  have omitP : p ∉ u.val := by simp [u.prop.mem_iff]
  have head : (p :: u.val).Perm s.toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨omitP, nd⟩) (nodup_toList _)).mpr
    intro j; by_cases eq : j = p
    · subst j; simp [mem]
    · simp [eq, u.prop.mem_iff]
  exact ⟨head, (List.perm_append_comm (l₁ := u.val) (l₂ := [p])).trans head⟩

private def pin (first : E) (l : List E) (x : V) :=
  if x = G.src first then first else (departures G l x).getLast?.getD first
omit [DecidableEq E] [Fintype V] in
private lemma pin_spec (first : E) (l : Tours G first) (pos : ∀ x, (outgoing G x).Nonempty) :
    (∀ x, x ≠ G.src first → (departures G l.val x).getLast? = some (pin G first l.val x)) ∧
    pin G first l.val (G.src first) = first ∧ (∀ x, G.src (pin G first l.val x) = x) ∧
    LeadsTo G (G.src first) (pin G first l.val) := by
  have full := (all_rows G l.val).mpr l.prop.2.2
  have ne (x : V) : departures G l.val x ≠ [] := by
    obtain ⟨e, mem⟩ := pos x
    have h := (full x).mem_iff.mpr (mem_toList.mpr mem); intro eq; simp [eq] at h
  have last (x : V) := List.getLast?_eq_some_getLast (ne x)
  have eq (x : V) (off : x ≠ G.src first) :
      (departures G l.val x).getLast? = some (pin G first l.val x) := by
    simp [pin, off, last x]
  refine ⟨eq, by simp [pin], ?_, tree_of_walk G l.prop.1 _ eq⟩
  intro x; by_cases root : x = G.src first
  · simp [pin, root]
  · exact (mem_filter.mp (mem_toList.mp
      ((full x).mem_iff.mp (List.mem_of_mem_getLast? (eq x root))))).2

private def queues (first : E) (p : Trees G first)
    (u : ∀ x, Orders ((outgoing G x).erase (p.val x))) (x : V) :=
  if x = G.src first then p.val x :: (u x).val else (u x).val ++ [p.val x]
omit [Fintype V] in
private lemma queue_full (first : E) (p : Trees G first)
    (u : ∀ x, Orders ((outgoing G x).erase (p.val x))) :
    Full G (queues G first p u) := by
  intro x
  have ok := insert_order (s := outgoing G x)
    (show p.val x ∈ outgoing G x by simp [outgoing, p.prop.2.1]) (u x)
  unfold queues; split_ifs <;> tauto
omit [Fintype V] in
private lemma queue_last (first : E) (p : Trees G first)
    (u : ∀ x, Orders ((outgoing G x).erase (p.val x)))
    (x : V) (off : x ≠ G.src first) : (queues G first p u x).getLast? = some (p.val x) := by
  simp [queues, off]
omit [Fintype V] in
private lemma tour_decode (bal : Balanced G) (first : E) (p : Trees G first)
    (u : ∀ x, Orders ((outgoing G x).erase (p.val x))) :
    let q := queues G first p u; let l := decode G (Fintype.card E) (G.src first) q
    (Walk G (G.src first) l (G.src first) ∧ l.head? = some first ∧ l.Perm univ.toList) ∧
    departures G l = q := by
  intro q l
  obtain ⟨walk, all, rows⟩ :=
    (decode_iff G bal _ q _ (queue_full G first p u)
      (queue_last G first p u)).mpr p.prop.2.2
  refine ⟨⟨walk, ?_, all⟩, rows⟩; have : Nonempty E := ⟨first⟩
  have ne : Fintype.card E ≠ 0 := Fintype.card_ne_zero
  cases hk : Fintype.card E with
  | zero => contradiction
  | succ k => simp [l, hk, decode, q, queues, p.prop.1]

private abbrev Code (first : E) :=
  (p : Trees G first) × ∀ v, Orders ((outgoing G v).erase (p.val v))
private def readCode (bal : Balanced G) (first : E) (c : Code G first) : Tours G first :=
  ⟨_, (tour_decode G bal first c.1 c.2).1⟩
omit [Fintype V] in
private lemma undo (first : E) (c : Code G first) (x : V) :
    (queues G first c.1 c.2 x).erase (c.1.val x) = (c.2 x).val := by
  have off : c.1.val x ∉ (c.2 x).val := by simp [(c.2 x).prop.mem_iff]
  by_cases h : x = G.src first <;> simp [queues, h, List.erase_append_right _ off]

omit [Fintype V] in
private lemma read_inj (bal : Balanced G) (first : E) :
    Function.Injective (readCode G bal first) := by
  rintro ⟨p, u⟩ ⟨p', u'⟩ eq
  have same : queues G first p u = queues G first p' u' :=
    (tour_decode G bal first p u).2.symm.trans
      ((congrArg (fun l : Tours G first => departures G l.val) eq).trans
        (tour_decode G bal first p' u').2)
  have peq : p = p' := by
    apply Subtype.ext; funext x; by_cases r : x = G.src first
    · subst x; exact p.prop.1.trans p'.prop.1.symm
    · have h := congrArg List.getLast? (congrFun same x)
      rw [queue_last G first p u x r, queue_last G first p' u' x r] at h; exact Option.some.inj h
  subst p'; congr 1; funext x; apply Subtype.ext
  exact (undo G first ⟨p, u⟩ x).symm.trans
    ((congrArg (fun q : V → List E => (q x).erase (p.val x)) same).trans
      (undo G first ⟨p, u'⟩ x))

omit [Fintype V] in
private lemma read_surj (bal : Balanced G) (pos : ∀ x, (outgoing G x).Nonempty) (first : E) :
    Function.Surjective (readCode G bal first) := by
  intro l
  obtain ⟨last, root, src, tree⟩ := pin_spec G first l pos
  let p : Trees G first := ⟨_, root, src, tree⟩
  let q := departures G l.val; have full := (all_rows G l.val).mpr l.prop.2.2
  let u (x : V) : Orders ((outgoing G x).erase (p.val x)) :=
    ⟨(q x).erase (p.val x), erase_order (full x) _⟩
  have encode : queues G first p u = q := by
    funext x; by_cases h : x = G.src first
    · subst x; obtain ⟨rest, start⟩ := List.head?_eq_some_iff.mp l.prop.2.1
      have pinroot : p.val (G.src first) = first := p.prop.1
      simp [queues, pinroot, u, q, start, row_cons]
    · obtain ⟨s, hs⟩ := List.getLast?_eq_some_iff.mp (last x h)
      change q x = s ++ [p.val x] at hs
      have nd : (s ++ [p.val x]).Nodup := hs ▸ (full x).nodup_iff.mpr (nodup_toList _)
      have off : p.val x ∉ s := fun hit =>
        (List.nodup_append.mp nd).2.2 _ hit _ (List.mem_singleton_self _) rfl
      simp [queues, h, u, hs, List.erase_append_right _ off]
  refine ⟨⟨p, u⟩, Subtype.ext ?_⟩; change decode G _ _ (queues G first p u) = l.val
  rw [encode]
  exact decode_word G l.prop.1 _ (by rw [l.prop.2.2.length_eq, length_toList, card_univ])

/-- **Last-exit bijection for directed Euler tours.** In a finite balanced multidigraph
without isolated vertices, choose the first edge. Tours starting with that edge are in
bijection with a tree directed toward its source together with, at each vertex, a linear
order of its outgoing edges except the distinguished one. At the root that edge is used
first; at every other vertex the tree edge is used last.

Source: van Aardenne-Ehrenfest and de Bruijn, [§6, Theorems 5a–5b and (6.1), pp.
212–213](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=11), for the
last-exit tree, fixed first arc, local orders and their forced traversal. Grinberg, [Lecture
17, §1.1, Theorem 1.1.2 and its two
claims](https://darijgrinberg.gitlab.io/t/22s/lec17.pdf#page=4), for the fixed-first-arc
construction. -/
public noncomputable def lastExitEquiv (bal : Balanced G) (pos : ∀ x, (outgoing G x).Nonempty)
    (first : E) :
    ((p : Trees G first) × ∀ x, Orders ((outgoing G x).erase (p.val x))) ≃ Tours G first :=
  Equiv.ofBijective (readCode G bal first) ⟨read_inj G bal first, read_surj G bal pos first⟩

private noncomputable def ordersEquiv (s : Finset E) : Orders s ≃ ↥s.toList.permutations.toFinset :=
  Equiv.subtypeEquivRight (fun _ => by simp [List.mem_permutations])
private instance finiteOrders {α : Type*} (s : Finset α) : Finite (Orders s) := by
  classical exact Finite.of_equiv _ (ordersEquiv s).symm
omit [Fintype E] [DecidableEq E] in
private lemma card_orders (s : Finset E) : Nat.card (Orders s) = s.card.factorial := by
  classical
  rw [Nat.card_congr (ordersEquiv s), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
    List.length_permutations, length_toList]

omit [DecidableEq E] in
/-- **BEST theorem for distinguishable directed edges.** Fix an initial edge in a finite
balanced multidigraph with positive outdegrees. The number of closed Euler tours with
that first edge equals the number of spanning in-arborescences toward its source times
$\prod_v(d^+(v)-1)!$. Loops and parallel edges are allowed. Strong connectivity need not
be assumed separately: when no such arborescence exists the count is zero.

Source: van Aardenne-Ehrenfest and de Bruijn, [§6, Theorem 6 and (6.4), pp.
213–214](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=12), for the count
and its independence of the root. van Aardenne-Ehrenfest and de Bruijn, [§6, Theorems 5a–5b and
(6.1), pp. 212–213](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=11), for
the last-exit tree, fixed first arc, local orders and their forced traversal. Tutte and Smith
(1941) announced the 2-in/2-out case, as credited in the [1951 note added in proof, p.
217](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=16). There is no extra
outdegree factor at the root: the first arc is prescribed. Farrell and Levine, [*Multi-Eulerian
tours of directed graphs*, Theorem 1, p.
2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p21/pdf#page=2),
crediting de Bruijn, Ehrenfest, Smith and Tutte; Grinberg, [Lecture 17, Theorem 1.1.2, p.
1](https://darijgrinberg.gitlab.io/t/22s/lec17.pdf#page=1), for the balanced formulation. -/
public theorem best (bal : Balanced G) (pos : ∀ x, (outgoing G x).Nonempty) (first : E) :
    Nat.card (Tours G first) = Nat.card (Trees G first) *
      ∏ v, ((outgoing G v).card - 1).factorial := by
  classical
  let _ := Fintype.ofFinite (Trees G first)
  rw [← Nat.card_congr (lastExitEquiv G bal pos first), Nat.card_sigma]
  have each (p : Trees G first) :
      Nat.card (∀ x, Orders ((outgoing G x).erase (p.val x))) =
      ∏ v, ((outgoing G v).card - 1).factorial := by
    rw [Nat.card_pi]; apply prod_congr rfl; intro v _
    rw [card_orders, card_erase_of_mem (by simp [outgoing, p.prop.2.1])]
  simp [each, Nat.card_eq_fintype_card]

omit [DecidableEq V] in
private lemma bounded_hit {f : V → V} {x r : V} (h : ∃ n : ℕ, f^[n] x = r) :
    ∃ i : Fin (Fintype.card V), f^[i.val] x = r := by
  classical
  let n := Nat.find h; have hit : f^[n] x = r := Nat.find_spec h
  have inj : Function.Injective (fun i : Fin (n + 1) => f^[i.val] x) := by
    intro i j eq; apply Fin.ext
    have no (i j : ℕ) (lt : i < j) (le : j ≤ n) (eq : f^[i] x = f^[j] x) : False := by
      have a := congrArg (f^[n - j]) eq
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        Nat.sub_add_cancel le, hit] at a
      exact (Nat.find_min h (show n - j + i < n by omega)) a
    rcases lt_trichotomy i.val j.val with lt|same|gt
    · exact (no _ _ lt (by omega) eq).elim
    · exact same
    · exact (no _ _ gt (by omega) eq.symm).elim
  have bound := Fintype.card_le_of_injective _ inj; simp only [Fintype.card_fin] at bound
  exact ⟨⟨n, by omega⟩, hit⟩

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **Bounded last-exit tree test.** Following the chosen arcs from any vertex of a
rooted exit tree first reaches the root in fewer than $|V|$ steps. Conversely the
bounded test certifies that the choices lead to the root.

Source: van Aardenne-Ehrenfest and de Bruijn, [§6, Theorems 5a–5b and (6.1), pp.
212–213](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=11), for the
last-exit tree, fixed first arc, local orders and their forced traversal. The finite search
bound follows here by counting distinct states before the first hit. Grinberg, [Lecture 17,
§1.1, proof of Claim 1, pp. 4–5](https://darijgrinberg.gitlab.io/t/22s/lec17.pdf#page=4), for
reachability in the selected arcs; the bound counts distinct states before the first hit. -/
public theorem leadsTo_iff_bounded (root : V) (p : V → E) : LeadsTo G root p ↔
    ∀ x, ∃ j : Fin (Fintype.card V), (G.tgt ∘ p)^[j.val] x = root :=
  ⟨fun h x => bounded_hit (h x), fun h x => by obtain ⟨j, hj⟩ := h x; exact ⟨j.val, hj⟩⟩

/-- **Computable fixed-first-edge tree count.** Count exit choices by testing endpoint
incidence, the fixed root slot, and bounded iteration, without enumerating tours or
permutations of all edges. Parallel arcs are different choices.

Source: van Aardenne-Ehrenfest and de Bruijn, [§6, Theorem 6 and (6.4), pp.
213–214](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=12), for the count
and its independence of the root. Here the tree factor is computed by bounded orbit
enumeration. Farrell and Levine, [Theorem 1, p.
2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p21/pdf#page=2), for
the tree factor in the BEST theorem. -/
@[expose] public def treeCount (first : E) : ℕ := (univ.filter fun p : V → E =>
  p (G.src first) = first ∧ (∀ x, G.src (p x) = x) ∧
    ∀ x, ∃ j : Fin (Fintype.card V), (G.tgt ∘ p)^[j.val] x = G.src first).card

/-- **Correctness of the last-exit tree counter.** The bounded enumeration counts exactly
the in-arborescences at the source of the prescribed first edge.

Source: van Aardenne-Ehrenfest and de Bruijn, [§6, Theorem 6 and (6.4), pp.
213–214](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=12), for the count
and its independence of the root. Grinberg, [Lecture 17, §1.1, Theorems 1.1.2–1.1.3, p.
1](https://darijgrinberg.gitlab.io/t/22s/lec17.pdf#page=1), for the rooted-tree model. -/
public theorem treeCount_spec (first : E) : treeCount G first = Nat.card (Trees G first) := by
  classical
  unfold treeCount
  let S := univ.filter (fun p : V → E => p (G.src first) = first ∧
    (∀ x, G.src (p x) = x) ∧
    ∀ x, ∃ j : Fin (Fintype.card V), (G.tgt ∘ p)^[j.val] x = G.src first)
  have e : Trees G first ≃ ↥S := Equiv.subtypeEquivRight (fun p => by
    simp only [S, mem_filter, mem_univ, true_and, leadsTo_iff_bounded])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
private lemma split_walk (s t : List E) (x y : V) : Walk G x (s ++ t) y ↔
    ∃ z, Walk G x s z ∧ Walk G z t y := by
  induction s generalizing x with
  | nil => simp [Walk]
  | cons e s ih => simp only [List.cons_append, Walk, ih]; constructor
                   · rintro ⟨a, z, b, c⟩; exact ⟨z, ⟨a, b⟩, c⟩
                   · rintro ⟨z, ⟨a, b⟩, c⟩; exact ⟨a, z, b, c⟩

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
private lemma rotate_walk {l : List E} {r : V} (h : Walk G r l r) (k : ℕ) :
    ∃ v, Walk G v (l.rotate k) v := by
  by_cases empty : l = []
  · subst l; exact ⟨r, by simp [Walk]⟩
  let m := k % l.length
  have le : m ≤ l.length := (Nat.mod_lt _ (List.length_pos_of_ne_nil empty)).le
  rw [← List.rotate_mod l k, List.rotate_eq_drop_append_take le]
  obtain ⟨z, left, right⟩ := (split_walk G (l.take m) (l.drop m) r r).mp (by simpa using h)
  exact ⟨z, (split_walk G _ _ z z).mpr ⟨r, right, left⟩⟩

private def rebase {e : E} (l : Tours G e) (f : E) : Tours G f := by
  let k := l.val.idxOf f; let t := l.val.rotate k
  have mem : f ∈ l.val := l.prop.2.2.mem_iff.mpr (by simp)
  have first : t.head? = some f :=
    (List.head?_rotate (List.idxOf_lt_length_iff.mpr mem)).trans (List.getElem?_idxOf mem)
  refine ⟨t, ?_, first, (l.val.rotate_perm k).trans l.prop.2.2⟩
  obtain ⟨v, walk⟩ := rotate_walk G l.prop.1 k
  have start : G.src f = v := by
    obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp first
    change Walk G v t v at walk; rw [eq] at walk; exact walk.1
  exact start ▸ walk
omit [DecidableEq V] [Fintype V] in
private lemma rebase_val {e : E} (l : Tours G e) (f : E) :
    (rebase G l f).val = l.val.rotate (l.val.idxOf f) := rfl

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
private lemma rotated_unique (f : E) (l l' : Tours G f) (rot : l.val.IsRotated l'.val) :
    l = l' := by
  obtain ⟨n, eq⟩ := rot; have nd := l.prop.2.2.nodup_iff.mpr (nodup_toList _)
  have nonempty : l.val ≠ [] := fun h => by simpa [h] using l.prop.2.1
  have npos := List.length_pos_of_ne_nil nonempty; have low := Nat.mod_lt n npos
  have same : (l.val.rotate (n % l.val.length)).head? = (l.val.rotate 0).head? := by
    rw [List.rotate_mod, eq, List.rotate_zero, l'.prop.2.1, l.prop.2.1]
  rw [List.head?_rotate low, List.head?_rotate npos, List.getElem?_eq_getElem low,
    List.getElem?_eq_getElem npos, Option.some_inj] at same
  have zero : n % l.val.length = 0 := nd.getElem_inj_iff.mp same
  apply Subtype.ext; rw [← eq, ← List.rotate_mod l.val n, zero, List.rotate_zero]

/-- **Rotation changes the prescribed first edge bijectively.** Cut each cyclic tour at
the unique occurrence of the new first edge. This gives a bijection between the two
sets of linear tour words, even if their starting vertices are different.

Source: van Aardenne-Ehrenfest and de Bruijn, [§3, pp.
207–208](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=6), for balanced
positive degrees, distinct arcs, loops, parallel arcs and cyclic circuits. Cutting the cycle at
its unique copy of the specified arc gives the linear representative. Farrell and Levine,
[paragraph following Theorem 1, p.
2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p21/pdf#page=2), for
independence of the first edge. -/
public noncomputable def rotateEquiv (e f : E) : Tours G e ≃ Tours G f where
  toFun l := rebase G l f
  invFun l := rebase G l e
  left_inv l := rotated_unique G e _ _
    (by simp only [rebase_val, List.rotate_rotate]; exact .forall ..)
  right_inv l := rotated_unique G f _ _
    (by simp only [rebase_val, List.rotate_rotate]; exact .forall ..)

/-- **Root independence of Eulerian arborescence counts.** In a finite balanced directed
multigraph with positive outdegrees, the numbers of spanning in-arborescences at the
sources of any two edges coincide. Every vertex is such a source. The comparison counts
oriented trees, not just their underlying undirected edge sets.

Source: van Aardenne-Ehrenfest and de Bruijn, [§6, Theorem 6 and (6.4), pp.
213–214](https://pure.tue.nl/ws/portalfiles/portal/3311129/597493.pdf#page=12), for the count
and its independence of the root. Farrell and Levine, [paragraph following Theorem 1, p.
2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p21/pdf#page=2). -/
public theorem treeCount_independent (bal : Balanced G) (pos : ∀ x, (outgoing G x).Nonempty)
    (e f : E) :
    treeCount G e = treeCount G f := by
  have eq := Nat.card_congr (rotateEquiv G e f)
  rw [best G bal pos e, best G bal pos f, ← treeCount_spec, ← treeCount_spec] at eq
  exact Nat.eq_of_mul_eq_mul_right (prod_pos (fun _ _ => Nat.factorial_pos _)) eq

end MetaMathlibExt.LabeledDigraph.LastExit
