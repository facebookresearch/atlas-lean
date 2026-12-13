/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.Correctness
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.AlphabeticCostBound

/-!
# An executable optimal alphabetic merge plan

Put zero weight on every search key and put the input run lengths on the successive
unsuccessful-search gaps. Read the stored optimal roots as splits between adjacent
intervals of runs. The search table charges each gap once more than the merge plan,
so its cost exceeds the corresponding merge cost by the sum of the interval's weights.
All merge-node power annotations are set to zero: they do not enter this objective.
-/

@[expose] public section

namespace CPythonListsort.AlphabeticMerge

open Cslib.Algorithms.Lean.OptimalBST
open scoped BigOperators

variable {n : ℕ}

/-- **Contiguous leaf weights in a search-table interval.** A key interval `[a,b)`
with `0 ≤ a ≤ b ≤ n` uses gaps `a,…,b`, including both endpoints. The function drops `a`
weights and takes up to `b + 1 - a` of the rest, using natural subtraction.

Source: Munro and Wild, [§§2.1–2.3, pp. 5–6](https://arxiv.org/pdf/1805.04154v1#page=6),
for viewing adjacent run lengths as the gap weights in an alphabetic tree. -/
def intervalLeaves (q : Vector ℕ (n + 1)) (a b : ℕ) : List ℕ :=
  (q.toList.drop a).take (b + 1 - a)

private lemma slice_len (q : Vector ℕ (n + 1)) {a b : ℕ} (hb : b ≤ n) :
    (intervalLeaves q a b).length = b + 1 - a := by
  simp only [intervalLeaves, List.length_take, List.length_drop, Vector.length_toList]; omega

private lemma split_slice (q : Vector ℕ (n + 1)) {a r b : ℕ} (ar : a ≤ r) (rb : r < b) :
    intervalLeaves q a b = intervalLeaves q a r ++ intervalLeaves q (r + 1) b := by
  have eq : b + 1 - a = (r + 1 - a) + (b + 1 - (r + 1)) := by omega
  simp only [intervalLeaves, eq, List.take_add, List.drop_drop,
    show a + (r + 1 - a) = r + 1 by omega]

private lemma single_slice (q : Vector ℕ (n + 1)) (a : Fin (n + 1)) :
    intervalLeaves q a a = [q[a.val]] := by
  unfold intervalLeaves
  rw [List.drop_eq_getElem_cons (show a.val < q.toList.length by simpa using a.isLt)]
  simp [Vector.getElem_toList]

private def mass (q : Vector ℕ (n + 1)) (a b : ℕ) : ℕ :=
  ∑ i : Fin (n + 1), if a ≤ i.val ∧ i.val ≤ b then q[i.val] else 0

private lemma mass_single (q : Vector ℕ (n + 1)) (a : Fin (n + 1)) : mass q a a = q[a.val] := by
  have iff (i : Fin (n + 1)) : a.val ≤ i.val ∧ i.val ≤ a.val ↔ i = a := by
    constructor
    · rintro ⟨h,k⟩; exact Fin.ext (le_antisymm k h)
    · rintro rfl; exact ⟨le_rfl,le_rfl⟩
  simp only [mass,iff]; simp

private lemma mass_split (q : Vector ℕ (n + 1)) {a r b : ℕ} (ar : a ≤ r) (rb : r < b) :
    mass q a b = mass q a r + mass q (r + 1) b := by
  unfold mass; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
  split_ifs <;> omega

private lemma mass_eq_sum (q : Vector ℕ (n + 1)) (a b : Fin (n + 1)) (ab : a.val ≤ b.val) :
    mass q a b = (intervalLeaves q a b).sum := by
  by_cases eq : a = b
  · subst b; simp [mass_single, single_slice]
  · have lt : a.val < b.val := by exact lt_of_le_of_ne ab (fun h => eq (Fin.ext h))
    let c : Fin (n + 1) := ⟨a.val + 1, by omega⟩
    rw [mass_split q le_rfl lt, split_slice q le_rfl lt, List.sum_append, mass_single, single_slice]
    have ih := mass_eq_sum q c b (by dsimp [c]; omega)
    simp only [List.sum_singleton, Nat.add_left_cancel_iff]; exact ih
termination_by b.val - a.val
decreasing_by omega

/-- **Rebuild merge nodes from an optimal-BST root table.** At gap interval `[a,b]`,
a diagonal is the leaf `q[a]`. A saved root `r` makes a merge of the gap intervals
`[a,r]` and `[r + 1,b]`. The optional result rejects missing or invalid split records and
exhausted depth at a nondiagonal cell. For `a ≤ b` the certified table needs at most `b-a`
fuel (`rebuild_spec`).

Source: Munro and Wild, [§§2.2–2.3, p. 6](https://arxiv.org/pdf/1805.04154v1#page=6), for the
alphabetic merge-tree model. The table decoder and its validity proof are given here. -/
def rebuild? (q : Vector ℕ (n + 1)) (roots : Vector (Vector (Option (Fin n)) n) n) :
    ℕ → Fin (n + 1) → Fin (n + 1) → Option MergeTree
  | 0, a, b => if a = b then some (.leaf q[a.val]) else none
  | fuel + 1, a, b =>
    if h : a.val < b.val then do
      let r ← (roots[a.val]'(by omega))[b.val - 1]'(by omega)
      if a.val ≤ r.val ∧ r.val < b.val then
        let left ← rebuild? q roots fuel a ⟨r.val, by omega⟩
        let right ← rebuild? q roots fuel ⟨r.val + 1, by omega⟩ b
        pure (.merge 0 left right)
      else none
    else if a = b then some (.leaf q[a.val]) else none

private abbrev table (q : Vector ℕ (n + 1)) := (optimalBST (Vector.replicate n 0) q).ret
private abbrev cost (q : Vector ℕ (n + 1)) (a b : Fin (n + 1)) := (table q).1[a.val][b.val]

private lemma table_base (q : Vector ℕ (n + 1)) (a : Fin (n + 1)) : cost q a a = q[a.val] :=
  (optimalBST_table_spec n (Vector.replicate n 0) q).1 a

private lemma table_step (q : Vector ℕ (n + 1)) {a b : Fin (n + 1)} (ab : a.val < b.val) :
    ∃ r : Fin n, a.val ≤ r.val ∧ r.val < b.val ∧
      ((table q).2[a.val]'(by omega))[b.val - 1]'(by omega) = some r ∧
      cost q a b = cost q a ⟨r.val, by omega⟩ + cost q ⟨r.val + 1, by omega⟩ b +
        (intervalLeaves q a b).sum ∧
      ∀ t : Fin n, a.val ≤ t.val → t.val < b.val →
        let alt := cost q a ⟨t.val, by omega⟩ + cost q ⟨t.val + 1, by omega⟩ b +
          (intervalLeaves q a b).sum
        cost q a b ≤ alt ∧ (t.val < r.val → cost q a b < alt) := by
  obtain ⟨r,lo,hi,root,eq,all⟩ :=
    (optimalBST_table_spec n (Vector.replicate n 0) q).2 ⟨a.val,by omega⟩ b ab
  have w := mass_eq_sum q a b ab.le
  refine ⟨r,lo,hi,root,?_,?_⟩
  · simpa only [cost,table,Vector.getElem_replicate,ite_self,Finset.sum_const_zero,zero_add,
      ← w,mass] using eq
  · intro t u v; simpa only [cost,table,Vector.getElem_replicate,ite_self,Finset.sum_const_zero,
      zero_add, ← w,mass] using all t u v

/-- **Every legal table interval decodes with its exact cost offset.** With all internal key
weights zero and run weights in the gaps, take a valid interval `[a,b]` with `a ≤ b` and at least
`b-a` fuel. The stored roots reconstruct exactly the input slice, in order. The returned tree's
merge cost plus the sum of the slice equals the saved BST cost. The extra charge is one copy of
each leaf weight.

Source: Munro and Wild, [§§2.1–2.3, pp. 5–6](https://arxiv.org/pdf/1805.04154v1#page=6), for
zero key weights and external path length. The offset for this BST convention is proved here. -/
theorem rebuild_spec (q : Vector ℕ (n + 1)) (fuel : ℕ) (a b : Fin (n + 1))
    (ab : a.val ≤ b.val) (enough : b.val - a.val ≤ fuel) :
    ∃ t, rebuild? q (optimalBST (Vector.replicate n 0) q).ret.2 fuel a b = some t ∧
      t.runLengths = intervalLeaves q a b ∧ t.mergeCost + (intervalLeaves q a b).sum =
        (optimalBST (Vector.replicate n 0) q).ret.1[a.val][b.val] := by
  induction fuel generalizing a b with
  | zero =>
    obtain rfl : a = b := Fin.ext (by omega)
    exact ⟨.leaf q[a.val], by simp [rebuild?], by simp [single_slice, MergeTree.runLengths], by
      simp [single_slice, MergeTree.mergeCost, ← table_base q a]⟩
  | succ fuel ih =>
    by_cases eq : a = b
    · subst b
      exact ⟨.leaf q[a.val], by simp [rebuild?], by simp [single_slice, MergeTree.runLengths], by
        simp [single_slice, MergeTree.mergeCost, ← table_base q a]⟩
    · have lt : a.val < b.val := lt_of_le_of_ne ab (fun h => eq (Fin.ext h))
      obtain ⟨r,lo,hi,root,e,_⟩ := table_step q lt
      let mid : Fin (n + 1) := ⟨r.val,by omega⟩
      let next : Fin (n + 1) := ⟨r.val + 1,by omega⟩
      obtain ⟨l,hl,ll,cl⟩ := ih a mid lo (by dsimp [mid]; omega)
      obtain ⟨t,ht,tt,ct⟩ := ih next b (by dsimp [next]; omega) (by dsimp [next]; omega)
      have split := split_slice q lo hi
      refine ⟨.merge 0 l t, ?_, ?_, ?_⟩
      · change rebuild? q (table q).2 _ a b = _
        rw [rebuild?, dite_eq_left lt, root]
        simp only [bind, Option.bind, lo, hi, and_self, ite_true]
        change (rebuild? q (table q).2 fuel a mid).bind _ = _
        rw [hl]; change (rebuild? q (table q).2 fuel next b).bind _ = _; rw [ht]; rfl
      · exact (congrArg₂ List.append ll tt).trans split.symm
      · have sl := l.sum_runLengths; have st := t.sum_runLengths
        change l.mergeCost + t.mergeCost + l.totalLength + t.totalLength + _ = cost q a b
        rw [ll] at sl; rw [tt] at st
        rw [e]; simp only [split,List.sum_append]
        dsimp only [mid,next,cost,table] at *; omega

private lemma leaf_count_pos (t : MergeTree) : 0 < t.runLengths.length := by
  induction t with
  | leaf x => simp [MergeTree.runLengths]
  | merge _ l r ih _ => simp only [MergeTree.runLengths, List.length_append]; omega

-- Conversely every merge tree on this interval splits it after its left child's
-- final leaf. Thus the candidate comparison applies to every alphabetic competitor.
private lemma table_le_tree (q : Vector ℕ (n + 1)) (t : MergeTree) (a b : Fin (n + 1))
    (ab : a.val ≤ b.val) (lengths : t.runLengths = intervalLeaves q a b) :
    cost q a b ≤ t.mergeCost + (intervalLeaves q a b).sum := by
  induction t generalizing a b with
  | leaf x =>
    have len := congrArg List.length lengths
    rw [slice_len q (by omega : b.val ≤ n)] at len
    change 1 = _ at len
    obtain rfl : a = b := Fin.ext (by omega)
    simp [table_base, single_slice, MergeTree.mergeCost]
  | merge label l r ihl ihr =>
    change l.runLengths ++ r.runLengths = _ at lengths
    have len := congrArg List.length lengths
    rw [List.length_append, slice_len q (by omega : b.val ≤ n)] at len
    have lp := leaf_count_pos l
    have rp := leaf_count_pos r
    let j : Fin n := ⟨a.val + l.runLengths.length - 1, by omega⟩
    have lo : a.val ≤ j.val := by dsimp [j]; omega
    have hi : j.val < b.val := by dsimp [j]; omega
    let mid : Fin (n + 1) := ⟨j.val, by omega⟩
    let next : Fin (n + 1) := ⟨j.val + 1, by omega⟩
    have split := split_slice q lo hi
    have leftSize : l.runLengths.length = (intervalLeaves q a j).length := by
      rw [slice_len q (by omega : j.val ≤ n)]; dsimp [j]; omega
    obtain ⟨hl,hr⟩ := List.append_inj (lengths.trans split) leftSize
    have bl := ihl a mid lo hl
    have br := ihr next b (by dsimp [next]; omega) hr
    obtain ⟨_,_,_,_,_,compare⟩ := table_step q (lt_of_le_of_lt lo hi)
    have bound := (compare j lo hi).1
    have wl := l.sum_runLengths; have wr := r.sum_runLengths
    rw [hl] at wl; rw [hr] at wr
    change cost q a b ≤ l.mergeCost + r.mergeCost + l.totalLength + r.totalLength + _
    dsimp only [mid,next] at bl br
    omega

/-- **A zero-key BST table computes the alphabetic optimum plus the interval mass.**
For every nonempty contiguous block of gap weights, the cost saved by `optimalBST` is
`optimalAlphabeticMergeCost` of those weights plus their sum. This holds for all natural
weights, including zeros and ties, without normalization.

Source: Munro and Wild, [§§2.2–2.3, p. 6](https://arxiv.org/pdf/1805.04154v1#page=6), for optimal
alphabetic merge cost. The exact identity between library cost conventions is proved here. -/
theorem tableCost_eq_optimum_add_mass (q : Vector ℕ (n + 1)) (a b : Fin (n + 1))
    (ab : a.val ≤ b.val) : (optimalBST (Vector.replicate n 0) q).ret.1[a.val][b.val] =
    optimalAlphabeticMergeCost (intervalLeaves q a b) + (intervalLeaves q a b).sum := by
  obtain ⟨t,_,ht,ct⟩ := rebuild_spec q (b.val - a.val) a b ab le_rfl
  have lo := optimalAlphabeticMergeCost_le _ (.tree t) ht
  change optimalAlphabeticMergeCost _ ≤ t.mergeCost at lo
  obtain ⟨plan,leaves,val⟩ := optimalAlphabeticMergeCost_spec (intervalLeaves q a b)
  cases plan with
  | empty =>
    have len := congrArg List.length leaves
    rw [slice_len q (by omega : b.val ≤ n)] at len; change 0 = _ at len; omega
  | tree u =>
    have up := table_le_tree q u a b ab leaves
    change u.mergeCost = _ at val
    change cost q a b = _; change _ = cost q a b at ct; omega

/-- **The saved root is the earliest optimal alphabetic split.** For two or more gaps, combine the
two child optima and pay the sum of the weights being merged. In the BST table with zero key
weights and the run lengths as gap weights, the saved split attains this minimum. Any smaller
boundary gives strictly greater cost. Zero weights therefore still give a deterministic split, not
an omitted leaf.

Source: Munro and Wild, [§§2.2–2.3, p. 6](https://arxiv.org/pdf/1805.04154v1#page=6), for the merge
objective. The earliest-tie property follows here from the public BST table specification. -/
theorem saved_split_spec (q : Vector ℕ (n + 1)) (a b : Fin (n + 1)) (ab : a.val < b.val) :
    let opt := fun i j => optimalAlphabeticMergeCost (intervalLeaves q i j)
    let joint := fun k => opt a k + opt (k + 1) b + (intervalLeaves q a b).sum
    ∃ r : Fin n, a.val ≤ r.val ∧ r.val < b.val ∧
      ((optimalBST (Vector.replicate n 0) q).ret.2[a.val]'(by omega))[b.val - 1]'(by omega) =
        some r ∧ opt a b = joint r ∧
      ∀ t : Fin n, a.val ≤ t.val → t.val < b.val →
        opt a b ≤ joint t ∧ (t.val < r.val → opt a b < joint t) := by
  dsimp only
  obtain ⟨r, lo, hi, rt, eq, all⟩ := table_step q ab
  have candidate (k : Fin n) (lo : a.val ≤ k.val) (hi : k.val < b.val) :
      cost q a ⟨k.val, by omega⟩ + cost q ⟨k.val + 1, by omega⟩ b =
        optimalAlphabeticMergeCost (intervalLeaves q a k) +
        optimalAlphabeticMergeCost (intervalLeaves q (k.val + 1) b) +
        (intervalLeaves q a b).sum := by
    rw [show cost q a ⟨k.val, by omega⟩ = _ from tableCost_eq_optimum_add_mass q a _ lo,
      show cost q ⟨k.val + 1, by omega⟩ b = _ from tableCost_eq_optimum_add_mass q _ b hi,
      split_slice q lo hi, List.sum_append]; ac_rfl
  have full : cost q a b = _ := tableCost_eq_optimum_add_mass q a b ab.le
  rw [full, candidate r lo hi] at eq
  refine ⟨r,lo,hi,rt,by omega,?_⟩
  intro t lower upper
  obtain ⟨le,strict⟩ := all t lower upper
  rw [full, candidate t lower upper] at le strict
  exact ⟨by omega, fun early => by have := strict early; omega⟩

/-- **Construct an optimal merge tree on a nonempty weight vector.** Run the existing
BST optimizer once, with all key weights zero. Follow its stored split choices from the
full interval, using the validity theorem to extract a tree without an arbitrary fallback.
The internal power tags are zero; this is a merge tree, not a PowerSort trace.

Source: Munro and Wild, [§§2.1–2.3, pp. 5–6](https://arxiv.org/pdf/1805.04154v1#page=6), for
alphabetic trees with weights on the gaps. -/
def vectorTree (q : Vector ℕ (n + 1)) : MergeTree :=
  let tables := (optimalBST (Vector.replicate n 0) q).ret
  let out := rebuild? q tables.2 n 0 (Fin.last n)
  out.get (by
    obtain ⟨t, ht, _, _⟩ := rebuild_spec q n 0 (Fin.last n) (Nat.zero_le _) (by simp)
    exact Option.isSome_of_eq_some ht)

/-- **The returned vector tree realizes the exact leaf order and cost.** Its leaves
are the input weights from left to right, and its merge cost attains the previously
specified optimum. The root table therefore supplies the witness as well as the value.

Source: Munro and Wild, [§2.3, p. 6](https://arxiv.org/pdf/1805.04154v1#page=6), for the
weighted external path length; this specification of the reconstructed tree is proved here. -/
theorem vectorTree_spec (q : Vector ℕ (n + 1)) :
    (vectorTree q).runLengths = q.toList ∧
      (vectorTree q).mergeCost = optimalAlphabeticMergeCost q.toList := by
  obtain ⟨t, ht, leaves, val⟩ := rebuild_spec q n 0 (Fin.last n) (Nat.zero_le _) (by simp)
  have actual : vectorTree q = t := by simp only [vectorTree]; simp [ht]
  have full : intervalLeaves q 0 n = q.toList := by simp [intervalLeaves]
  have opt := tableCost_eq_optimum_add_mass q 0 (Fin.last n) (Nat.zero_le _)
  rw [actual]; change t.runLengths = intervalLeaves q 0 n at leaves; rw [full] at leaves
  refine ⟨leaves,?_⟩
  rw [opt] at val
  exact Nat.add_right_cancel (by simpa only [Fin.val_zero, Fin.val_last, full] using val)

/-- **Executable optimal alphabetic merge plan.** On the empty list return the empty
plan. Otherwise reconstruct from the real BST root table. Keep even zero-length and
repeated runs as distinct ordered leaf positions.

Source: Munro and Wild, [§§2.2–2.3, p. 6](https://arxiv.org/pdf/1805.04154v1#page=6), for merging
adjacent runs and its weighted path-length objective. -/
def optimalPlan : List ℕ → MergePlan
  | [] => .empty
  | x :: xs => .tree (vectorTree (n := xs.length) ⟨(x :: xs).toArray, by simp⟩)

/-- **The executable plan attains `optimalAlphabeticMergeCost`.** It preserves the whole
list of leaf lengths, not just their sum or multiset, and its cost equals the minimum
over all `MergePlan`s with that same list. The empty and singleton cases are included.

Source: Munro and Wild, [§§2.2–2.3, p. 6](https://arxiv.org/pdf/1805.04154v1#page=6); the bridge
to the executable root-table decoder is proved here. -/
theorem optimalPlan_spec (lengths : List ℕ) :
    (optimalPlan lengths).runLengths = lengths ∧
      (optimalPlan lengths).mergeCost = optimalAlphabeticMergeCost lengths := by
  cases lengths with
  | nil => simp [optimalPlan, MergePlan.runLengths, MergePlan.mergeCost]
  | cons x xs =>
    let q : Vector ℕ (xs.length + 1) := ⟨(x :: xs).toArray, by simp⟩
    simpa [optimalPlan, MergePlan.runLengths, MergePlan.mergeCost, q] using vectorTree_spec q

/-- **Least merge cost among all plans for the displayed runs.** The computed plan is
a witness in the feasible cost set and beats or ties every competing alphabetic plan.

Source: Munro and Wild, [§§2.2–2.3, p. 6](https://arxiv.org/pdf/1805.04154v1#page=6), for the exact
optimization problem over order-preserving merge trees. -/
theorem optimalPlan_isLeast (lengths : List ℕ) :
    IsLeast {cost | HasAlphabeticMergeCost lengths cost} (optimalPlan lengths).mergeCost := by
  obtain ⟨order, val⟩ := optimalPlan_spec lengths
  refine ⟨⟨_, order, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩; rw [val]; exact optimalAlphabeticMergeCost_le _ p hp

end CPythonListsort.AlphabeticMerge
