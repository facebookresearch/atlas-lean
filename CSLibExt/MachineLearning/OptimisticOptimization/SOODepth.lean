/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.Assumptions
public import CSLibExt.MachineLearning.OptimisticOptimization.SOO
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The depth reached by SOO along an optimal branch

Let `f` be locally smooth around a maximizer `x*` with respect to a semi-metric `ℓ`, and let `δ`
bound the diameters of the cells of a hierarchical partition. For each depth `l`, let `I_l` be the
set of indices `i` of the nodes `(l, i)` with `f (x_{l,i}) + δ l ≥ f x*`. For a run of SOO with a
constant depth function `H ≥ 1` and every `t ≥ 1` at most its budget, if `t ≥ H ∑_{l ≤ h} |I_l|`
for some `h ≤ H`, then one of the first `t` nodes that the run expands contains `x*` in its cell
and has depth at least `h`.

## Main statements

* `HierarchicalPartition.IsSOORun.exists_lt_mem_cell_and_le_fst`: the depth reached by SOO along
  an optimal branch.

## Implementation notes

The sources state the result for any depth function `t ↦ h_max(t)`, with `h_max(t)` in place of
`H`. For a depth function that varies along the run that statement can fail, so the result is
stated for a constant depth function, as in the proof of the loss bound of SOO, which uses only
that case.

The proof follows that of the monograph, with the count of expansions per sweep made exact, and
is organised as an induction over the sweeps of the run. Suppose that no node among the first `t`
that contains `x*` has depth `h` or more. Let `U` be the set of the nodes `(l, i)` with `l ≤ h`
and `i ∈ I_l`, so that `|U| ≤ ∑_{l ≤ h} |I_l|`, and `U'` the set `U` without the root and the node
`o_h` of depth `h` that contains `x*`. The first sweep expands only the root. Every later sweep
that starts before the `t`-th expansion expands at most `H` nodes, at distinct depths among
`1, …, H`, and either expands a node of `U'` among the first `t` expansions, or makes the `t`-th
expansion before it visits the depth `g + 1`, where `g` is the largest depth of an expanded node
that contains `x*` when the sweep starts, so that at most `H - 1` of its expansions are among the
first `t`. Since the expanded nodes are distinct, counting the sweeps gives
`t ≤ H (∑_{l ≤ h} |I_l| - 1)`.

## References

* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 4.1.1, Lemma 4.1 and its proof.
* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011), Lemma 2.
-/

@[expose] public section

open Set Finset

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} {K : ℕ}

namespace HierarchicalPartition

variable {P : HierarchicalPartition X K}

open Node

variable {f : X → ℝ} {n : ℕ} {e : ℕ → Node K}

/- A node of depth `0` is the root. -/
theorem _root_.Cslib.MachineLearning.OptimisticOptimization.Node.eq_root_of_fst_eq_zero
    {m : Node K} (h : m.1 = 0) : m = Node.root := by
  obtain ⟨d, i⟩ := m
  simp only at h
  subst h
  have := i.2
  simp only [pow_zero, Nat.lt_one_iff] at this
  exact Node.ext_iff'.2 ⟨rfl, this⟩

/- A node lies in the tree `expansionTrees e s` iff it is the root or a child of one of
`e 0, …, e (s - 1)`. -/
theorem mem_expansionTrees {s : ℕ} {m : Node K} :
    m ∈ expansionTrees e s ↔ m = Node.root ∨ ∃ s' < s, ∃ k, (e s').child k = m := by
  induction s with
  | zero => simp [expansionTrees_zero]
  | succ s ih =>
    rw [expansionTrees_succ, mem_expand, ih]
    constructor
    · rintro ((h | ⟨s', hs', k, hk⟩) | ⟨k, hk⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s', by omega, k, hk⟩
      · exact Or.inr ⟨s, by omega, k, hk⟩
    · rintro (h | ⟨s', hs', k, hk⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hs' with hs' | rfl
        · exact Or.inl (Or.inr ⟨s', hs', k, hk⟩)
        · exact Or.inr ⟨k, hk⟩

/- For `0 < K`, a node is a leaf of `expansionTrees e s` iff it lies in it and is none of
`e 0, …, e (s - 1)`. -/
theorem isLeaf_expansionTrees_iff (hK : 0 < K) {s : ℕ} {m : Node K} :
    IsLeaf (expansionTrees e s) m ↔ m ∈ expansionTrees e s ∧ ∀ s' < s, e s' ≠ m := by
  constructor
  · rintro ⟨hm, hleaf⟩
    refine ⟨hm, fun s' hs' he ↦ hleaf ⟨0, hK⟩ ?_⟩
    rw [← he]
    exact expansionTrees_mono e (Nat.succ_le_of_lt hs') (child_mem_expand _ _ _)
  · rintro ⟨hm, hne⟩
    refine ⟨hm, fun k hk ↦ ?_⟩
    rcases mem_expansionTrees.1 hk with h | ⟨s', hs', k', hk'⟩
    · exact child_ne_root _ _ h
    · exact hne s' hs' (child_inj.1 hk').1

/- For `0 < K`, if each `e s`, `s < n`, is a leaf of `expansionTrees e s`, then `e` is injective
on the times `s < n`. -/
theorem injOn_of_isLeaf (hK : 0 < K) (hleaf : ∀ s < n, IsLeaf (expansionTrees e s) (e s)) :
    Set.InjOn e {s | s < n} := by
  intro s₁ h₁ s₂ h₂ he
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact ((isLeaf_expansionTrees_iff hK).1 (hleaf s₂ h₂)).2 s₁ hlt he
  · exact ((isLeaf_expansionTrees_iff hK).1 (hleaf s₁ h₁)).2 s₂ hlt he.symm

namespace SOOSweep

variable {htop i h : ℕ} {v : WithBot ℝ} {j : ℕ}

/- A sweep that reaches a depth `h` past its range `0, …, htop` ends at once. -/
theorem eq_of_lt (hs : P.SOOSweep f n e htop i h v j) (hlt : htop < h) : j = i := by
  cases hs with
  | done => rfl
  | stop => rfl
  | skip _ hle _ _ => omega
  | expand _ hle _ _ _ _ _ => omega

/- A sweep that reaches the depth `h` at time `i` makes at most `htop + 1 - h` more expansions,
one per depth `h, …, htop`. -/
theorem le_add (hs : P.SOOSweep f n e htop i h v j) : j ≤ i + (htop + 1 - h) := by
  induction hs with
  | done _ hlt => omega
  | stop => omega
  | skip _ hle _ _ ih => omega
  | expand _ hle _ _ _ _ _ ih => omega

/- A sweep that reaches the depth `h` at time `i` with `v_max = v` reaches every depth `d` with
`h ≤ d ≤ htop`: at a time `s` with `i ≤ s ≤ j` and `s ≤ i + (d - h)`, after expansions at depths
from `h` to `d - 1`, and with `v_max` equal to `v` if it has made no expansion since the depth `h`
(`s = i`), and otherwise to the value of its last expansion, at time `s - 1`. (When the sweep has
stopped at the budget before the depth `d`, it reaches `d` at time `n` and stops there.) -/
theorem reach (hs : P.SOOSweep f n e htop i h v j) {d : ℕ} (hhd : h ≤ d) (hd : d ≤ htop) :
    ∃ s v', i ≤ s ∧ s ≤ j ∧ s ≤ i + (d - h) ∧
      (∀ s', i ≤ s' → s' < s → h ≤ (e s').1 ∧ (e s').1 < d) ∧
      ((s = i ∧ v' = v) ∨
        (i < s ∧ v' = (f (P.center (e (s - 1)).1 (e (s - 1)).2) : WithBot ℝ))) ∧
      P.SOOSweep f n e htop s d v' j := by
  induction hs generalizing d with
  | done _ hlt => omega
  | @stop h v =>
    exact ⟨n, v, le_rfl, le_rfl, by omega, fun _ _ _ ↦ by omega, Or.inl ⟨rfl, rfl⟩, .stop⟩
  | @skip i h v j hin hle hskip hrest ih =>
    rcases Nat.eq_or_lt_of_le hhd with rfl | hlt
    · exact ⟨i, v, le_rfl, hrest.le, by omega, fun _ _ _ ↦ by omega, Or.inl ⟨rfl, rfl⟩,
        .skip hin hle hskip hrest⟩
    · obtain ⟨s, v', h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih hlt hd
      exact ⟨s, v', h₁, h₂, by omega, fun s' a b ↦ ⟨by have := (h₄ s' a b).1; omega,
        (h₄ s' a b).2⟩, h₅, h₆⟩
  | @expand i h v j hin hle hleaf hfst hmax hv hrest ih =>
    rcases Nat.eq_or_lt_of_le hhd with rfl | hlt
    · exact ⟨i, v, le_rfl, (Nat.le_succ i).trans hrest.le, by omega, fun _ _ _ ↦ by omega,
        Or.inl ⟨rfl, rfl⟩, .expand hin hle hleaf hfst hmax hv hrest⟩
    · obtain ⟨s, v', h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih hlt hd
      refine ⟨s, v', by omega, h₂, by omega, fun s' a b ↦ ?_, ?_, h₆⟩
      · rcases Nat.eq_or_lt_of_le a with rfl | a
        · exact ⟨hfst.ge, by omega⟩
        · have := h₄ s' a b
          exact ⟨by omega, this.2⟩
      · rcases h₅ with ⟨rfl, rfl⟩ | ⟨h₇, h₈⟩
        · exact Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]⟩
        · exact Or.inr ⟨by omega, h₈⟩

end SOOSweep

/- One sweep in the proof of the depth reached by SOO. Let `ℓ` be a semi-metric on `X`, let `f`
satisfy `f x ≤ f x*` and `f x* - f x ≤ ℓ x x*` for every `x`, let `δ` bound the diameters of the
cells (`BoundsDiameters`), and let `e : ℕ → Node K` with `e 0` the root and each `e s`, `s < n`, a
leaf of `expansionTrees e s`. Let `1 ≤ h ≤ H` and `1 ≤ i < t ≤ n`, and suppose that each `e s`,
`s < t`, whose cell contains `x*` has depth less than `h`. Then a sweep of SOO with budget `n`
and expanded nodes `e`, with the range of depths `0, …, min (depth T_i) H` for the tree
`T_i = expansionTrees e i`, that starts at time `i` (at the depth `0`, with `v_max = -∞`) and ends
at time `j` makes at most `H` expansions, `j ≤ i + H`, and either expands at a time `s` with
`i ≤ s < j` and `s < t` a node of depth between `1` and `h` with `f x* ≤ f (x_{e s}) + δ (depth)`,
or ends after the `t`-th expansion (`t ≤ j`) with `t ≤ i + (H - 1)`. -/
private theorem sweep_le_and_good_or_le {ℓ : SemiMetric X} {xstar : X}
    (hf : ∀ x, f x ≤ f xstar ∧ f xstar - f x ≤ ℓ x xstar) {δ : ℕ → ℝ}
    (hδ : P.BoundsDiameters ℓ δ) {H h t i j : ℕ} (he0 : e 0 = Node.root)
    (hleaf : ∀ s < n, IsLeaf (expansionTrees e s) (e s)) (hh1 : 1 ≤ h) (hh : h ≤ H) (hi : 1 ≤ i)
    (hit : i < t) (htn : t ≤ n)
    (hno : ∀ s < t, xstar ∈ P.cell (e s).1 (e s).2 → (e s).1 < h)
    (hs : P.SOOSweep f n e (min (depth (expansionTrees e i)) H) i 0 ⊥ j) :
    j ≤ i + H ∧ ((∃ s, i ≤ s ∧ s < j ∧ s < t ∧ 1 ≤ (e s).1 ∧ (e s).1 ≤ h ∧
      f xstar ≤ f (P.center (e s).1 (e s).2) + δ (e s).1) ∨ (t ≤ j ∧ t ≤ i + (H - 1))) := by
  classical
  have hK : 0 < K := P.branching_pos
  set htop := min (depth (expansionTrees e i)) H with hhtop
  have hin : i < n := by omega
  have hδanti : Antitone δ := antitone_nat_of_succ_le hδ.2.1
  -- After the first expansion, the root is not a leaf, so the sweep skips the depth `0`.
  have hroot : ∀ s, 1 ≤ s → ¬ IsLeaf (expansionTrees e s) Node.root := fun s hs hl ↦
    ((isLeaf_expansionTrees_iff hK).1 hl).2 0 (by omega) he0
  have hs1 : P.SOOSweep f n e htop i 1 ⊥ j := by
    rcases hs with ⟨-, hlt⟩ | _ | ⟨-, -, -, hrest⟩ | ⟨-, -, hl, hfst, -, -, -⟩
    · omega
    · omega
    · exact hrest
    · exact absurd (Node.eq_root_of_fst_eq_zero hfst ▸ hl) (hroot i hi)
  have hj : j ≤ i + H := by
    have := hs1.le_add
    have : htop ≤ H := min_le_right _ _
    omega
  refine ⟨hj, ?_⟩
  -- The nodes `o l` of depth `l` whose cells contain `x*`.
  have hex := fun l ↦ P.existsUnique_mem_cell l xstar
  let o : ℕ → Node K := fun l ↦ ⟨l, (hex l).exists.choose⟩
  have ho_mem : ∀ l, xstar ∈ P.cell l (o l).2 := fun l ↦ (hex l).exists.choose_spec
  have ho_uniq : ∀ m : Node K, xstar ∈ P.cell m.1 m.2 → m = o m.1 := fun m hm ↦
    Node.ext_iff'.2 ⟨rfl, congrArg Fin.val ((hex m.1).unique hm (ho_mem m.1))⟩
  have ho_val : ∀ l, f xstar ≤ f (P.center l (o l).2) + δ l := fun l ↦ by
    have h₁ := (hf (P.center l (o l).2)).2
    have h₂ := hδ.2.2 l (o l).2 xstar (ho_mem l)
    linarith
  have ho_child : ∀ l, ∃ k, (o l).child k = o (l + 1) := fun l ↦ by
    have hm := ho_mem l
    rw [← P.iUnion_children l (o l).2, Set.mem_iUnion] at hm
    obtain ⟨k, hk⟩ := hm
    exact ⟨k, ho_uniq ((o l).child k) hk⟩
  -- `g1 = g + 1`, the least depth `l` such that `o l` is not expanded before the time `i`.
  have hp : ∃ l, ∀ s < i, e s ≠ o l := ⟨h, fun s hs he ↦ by
    have := hno s (by omega) (he ▸ ho_mem h)
    rw [he] at this
    exact lt_irrefl _ this⟩
  set g1 := Nat.find hp with hg1def
  have hg1 : ∀ s < i, e s ≠ o g1 := Nat.find_spec hp
  have hg1_le : g1 ≤ h := Nat.find_min' hp fun s hs he ↦ by
    have := hno s (by omega) (he ▸ ho_mem h)
    rw [he] at this
    exact lt_irrefl _ this
  have hg1_pos : 1 ≤ g1 := by
    by_contra h0
    have h0 : g1 = 0 := by omega
    have := hg1 0 (by omega)
    rw [h0, he0] at this
    exact this (Node.eq_root_of_fst_eq_zero rfl).symm
  obtain ⟨s₁, hs₁, he₁⟩ : ∃ s₁ < i, e s₁ = o (g1 - 1) := by
    have := Nat.find_min hp (show g1 - 1 < g1 by omega)
    simpa only [not_forall, not_not, exists_prop] using this
  obtain ⟨k₁, hk₁⟩ := ho_child (g1 - 1)
  rw [Nat.sub_add_cancel hg1_pos] at hk₁
  have hmemi : o g1 ∈ expansionTrees e i := by
    rw [← hk₁, ← he₁]
    exact expansionTrees_mono e (Nat.succ_le_of_lt hs₁) (child_mem_expand _ _ _)
  have hfin : (expansionTrees e i).Finite :=
    IsExplorationTree.finite ⟨i, isExplorationTreeAfter_expansionTrees fun s hs ↦
      hleaf s (by omega)⟩
  have hg1_top : g1 ≤ htop :=
    le_min (le_depth hfin hmemi) (hg1_le.trans hh)
  -- The sweep reaches the depth `g1`.
  obtain ⟨s₀, v₀, h₁, h₂, h₃, h₄, h₅, hsd⟩ := hs1.reach hg1_pos hg1_top
  by_cases hts : t ≤ s₀
  · exact Or.inr ⟨hts.trans h₂, by omega⟩
  rw [not_le] at hts
  left
  -- `o g1` is a leaf of the tree when the sweep reaches the depth `g1`.
  have hleaf₀ : IsLeaf (expansionTrees e s₀) (o g1) := by
    refine (isLeaf_expansionTrees_iff hK).2 ⟨expansionTrees_mono e h₁ hmemi, fun s' hs' he ↦ ?_⟩
    by_cases hsi : s' < i
    · exact hg1 s' hsi he
    · have := (h₄ s' (by omega) hs').2
      rw [he] at this
      exact lt_irrefl _ this
  rcases hsd with ⟨-, hlt⟩ | _ | ⟨-, -, hskip, -⟩ | ⟨-, -, -, hfst, hmax, -, hrest⟩
  · omega
  · omega
  · -- The sweep expands nothing at the depth `g1`: `v_max` is the value of an earlier expansion.
    have hlt := hskip (o g1) hleaf₀ rfl
    rcases h₅ with ⟨-, rfl⟩ | ⟨h₆, rfl⟩
    · exact absurd hlt not_lt_bot
    · have hd := h₄ (s₀ - 1) (by omega) (by omega)
      have hv := WithBot.coe_lt_coe.1 hlt
      have hδle : δ g1 ≤ δ (e (s₀ - 1)).1 := hδanti hd.2.le
      have := ho_val g1
      exact ⟨s₀ - 1, by omega, by omega, by omega, hd.1, by omega, by linarith⟩
  · -- The sweep expands `e s₀`, a leaf of depth `g1` of largest value.
    have hle := hmax (o g1) hleaf₀ rfl
    have := ho_val g1
    have hδeq : δ (e s₀).1 = δ g1 := by rw [hfst]
    exact ⟨s₀, h₁, hrest.le, hts, by omega, by omega, by linarith⟩

/-- **Depth reached by SOO along an optimal branch.** Let `(X_{h,i}, x_{h,i})` be a hierarchical
partition `P` of a set `X` with branching factor `K`, let `ℓ` be a semi-metric on `X`, and let
`f : X → ℝ` be locally smooth around a maximizer `x* ∈ X` with respect to `ℓ`, the condition of
`IsLocallySmoothAroundMax` at the point `x*`: `f x ≤ f x*` and `f x* - f x ≤ ℓ x x*` for every
`x ∈ X`. Let `f* = f x*`, and let `δ` bound the diameters of the cells (`BoundsDiameters`). For
`l ≥ 0` let `I_l = {i : 0 ≤ i ≤ K ^ l - 1, f (x_{l,i}) + δ l ≥ f*}`. Let `H ≥ 1` and `t ≥ 1` be
integers, and consider a run of SOO (`IsSOORun`) with budget `n ≥ t` and the constant depth
function equal to `H`, which expands the nodes `e 0, e 1, …` in this order (the first is the
root). Then, for every integer `h` with `0 ≤ h ≤ H`, if `t ≥ H ∑_{l=0}^{h} |I_l|`, one of the first
`t` nodes `e 0, …, e (t - 1)` that the run expands has a cell that contains `x*` and a depth at
least `h`.

In Lean, `hf` is the local smoothness around `x*`, `I_l` is the finite set of the indices
`i : Fin (K ^ l)` with `f x* ≤ f (P.center l i) + δ l`, and `|I_l|` its cardinality. The run
returns the node `r`, and the conclusion reads: some `s < t` has `x* ∈ P.cell (e s).1 (e s).2` and
`h ≤ (e s).1`. With `h*_t` the largest depth of a node whose cell contains `x*` among
`e 0, …, e (t - 1)`, which exists as `e 0` is the root, the conclusion is `h*_t ≥ h`, the form in
which the sources state it.

The sources state this for any depth function, with `h_max(t)` in place of `H`. For a depth
function that varies along the run, that statement can fail, and the statement here is restricted
to a constant depth function, the case that the loss bound of SOO uses. -/
theorem IsSOORun.exists_lt_mem_cell_and_le_fst {ℓ : SemiMetric X} {f : X → ℝ} {xstar : X}
    (hf : ∀ x, f x ≤ f xstar ∧ f xstar - f x ≤ ℓ x xstar) {δ : ℕ → ℝ}
    (hδ : P.BoundsDiameters ℓ δ) {H n t : ℕ} (hH : 1 ≤ H) (ht : 1 ≤ t) (htn : t ≤ n)
    {e : ℕ → Node K} {r : Node K} (hrun : P.IsSOORun f (fun _ ↦ H) n e r) {h : ℕ} (hh : h ≤ H)
    (hcount : H * ∑ l ∈ range (h + 1),
      (univ.filter fun i : Fin (K ^ l) ↦ f xstar ≤ f (P.center l i) + δ l).card ≤ t) :
    ∃ s < t, xstar ∈ P.cell (e s).1 (e s).2 ∧ h ≤ (e s).1 := by
  classical
  have hK : 0 < K := P.branching_pos
  have hn : 1 ≤ n := ht.trans htn
  have hleaf : ∀ s < n, IsLeaf (expansionTrees e s) (e s) := fun s hs ↦ hrun.isLeaf hs
  have he0 : e 0 = Node.root := Set.mem_singleton_iff.1 (hleaf 0 hn).1
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  -- `hcon`: every node among the first `t` whose cell contains `x*` has depth less than `h`.
  have hroot_mem : xstar ∈ P.cell (e 0).1 (e 0).2 := by
    rw [he0]
    exact (P.cell_zero _).symm ▸ Set.mem_univ xstar
  rcases Nat.eq_zero_or_pos h with rfl | hh1
  · exact absurd (hcon 0 ht hroot_mem) (Nat.not_lt_zero _)
  -- The nodes `o l` of depth `l` whose cells contain `x*`, and the sets `I_l`, `U` and `U'`.
  have hex := fun l ↦ P.existsUnique_mem_cell l xstar
  let o : ℕ → Node K := fun l ↦ ⟨l, (hex l).exists.choose⟩
  have ho_mem : ∀ l, xstar ∈ P.cell l (o l).2 := fun l ↦ (hex l).exists.choose_spec
  have hval : ∀ m : Node K, xstar ∈ P.cell m.1 m.2 →
      f xstar ≤ f (P.center m.1 m.2) + δ m.1 := fun m hm ↦ by
    have h₁ := (hf (P.center m.1 m.2)).2
    have h₂ := hδ.2.2 m.1 m.2 xstar hm
    linarith
  have ho_val : ∀ l, f xstar ≤ f (P.center l (o l).2) + δ l := fun l ↦ hval (o l) (ho_mem l)
  set I : (l : ℕ) → Finset (Fin (K ^ l)) := fun l ↦
    univ.filter fun i : Fin (K ^ l) ↦ f xstar ≤ f (P.center l i) + δ l with hI
  set M := ∑ l ∈ range (h + 1), (I l).card with hM
  let U : Finset (Node K) := (range (h + 1)).biUnion fun l ↦ (I l).image fun i ↦ (⟨l, i⟩ : Node K)
  have mem_U : ∀ m : Node K, m ∈ U ↔ m.1 ≤ h ∧ f xstar ≤ f (P.center m.1 m.2) + δ m.1 := by
    rintro ⟨l, i⟩
    simp only [U, I, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l', hl', i', hi', he⟩
      cases he
      exact ⟨by omega, hi'⟩
    · rintro ⟨hl, hi⟩
      exact ⟨l, by omega, i, hi, rfl⟩
  -- `|U| ≤ M`: a union of the sets `U_l = {(l, i) : i ∈ I_l}`, `l ≤ h`, with `|U_l| ≤ |I_l|`.
  have hUcard : U.card ≤ M := by
    have key : ∀ k, ((range k).biUnion fun l ↦ (I l).image fun i ↦ (⟨l, i⟩ : Node K)).card ≤
        ∑ l ∈ range k, (I l).card := by
      intro k
      induction k with
      | zero => rw [sum_range_zero]; simp
      | succ k ih =>
        rw [sum_range_succ, Finset.range_add_one, Finset.biUnion_insert]
        calc _ ≤ ((I k).image fun i ↦ (⟨k, i⟩ : Node K)).card +
              ((range k).biUnion fun l ↦ (I l).image fun i ↦ (⟨l, i⟩ : Node K)).card :=
                card_union_le _ _
          _ ≤ (I k).card + ∑ l ∈ range k, (I l).card := add_le_add card_image_le ih
          _ = _ := add_comm _ _
    exact key (h + 1)
  have hroot_U : Node.root ∈ U := by
    rw [mem_U]
    refine ⟨Nat.zero_le _, hval _ ?_⟩
    rw [← he0]
    exact hroot_mem
  have ho_U : o h ∈ U := (mem_U _).2 ⟨le_rfl, ho_val h⟩
  have hne : o h ≠ Node.root := fun he ↦ by
    have := congrArg Sigma.fst he
    simp only [o, Node.root] at this
    omega
  let U' := (U.erase Node.root).erase (o h)
  have hU'card : U'.card + 2 ≤ M := by
    have h₁ : (U.erase Node.root).card + 1 = U.card := card_erase_add_one hroot_U
    have h₂ : U'.card + 1 = (U.erase Node.root).card := card_erase_add_one (mem_erase.2 ⟨hne, ho_U⟩)
    omega
  -- `A i`: the number of times `s < i` at which the run expands a node of `U'`.
  let A : ℕ → ℕ := fun i ↦ ((range i).filter fun s ↦ e s ∈ U').card
  have hA : ∀ i ≤ n, A i ≤ U'.card := fun i hi ↦
    card_le_card_of_injOn (fun s ↦ e s) (fun s hs ↦ (Finset.mem_filter.1 hs).2)
      fun s₁ hs₁ s₂ hs₂ he ↦ injOn_of_isLeaf hK hleaf
        (show s₁ < n by have := Finset.mem_range.1 (Finset.mem_filter.1 hs₁).1; omega)
        (show s₂ < n by have := Finset.mem_range.1 (Finset.mem_filter.1 hs₂).1; omega) he
  have hA_lt : ∀ i s j, i ≤ s → s < j → e s ∈ U' → A i + 1 ≤ A j := fun i s j his hsj hs ↦ by
    have hsub : insert s ((range i).filter fun s ↦ e s ∈ U') ⊆
        (range j).filter fun s ↦ e s ∈ U' := by
      intro s' hs'
      rcases mem_insert.1 hs' with rfl | hs'
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hsj, hs⟩
      · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hs'
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 h₁; omega), h₂⟩
    have hnot : s ∉ (range i).filter fun s ↦ e s ∈ U' := fun h' ↦ by
      have := Finset.mem_range.1 (Finset.mem_filter.1 h').1
      omega
    have := Finset.card_le_card hsub
    rw [card_insert_of_notMem hnot] at this
    exact this
  -- A node expanded at a time `s < t`, of depth between `1` and `h`, whose index is in `I`, is in
  -- `U'`: it is not `o h`, which is not expanded among the first `t` expansions.
  have hgood : ∀ s < t, 1 ≤ (e s).1 → (e s).1 ≤ h →
      f xstar ≤ f (P.center (e s).1 (e s).2) + δ (e s).1 → e s ∈ U' := fun s hs h₁ h₂ h₃ ↦ by
    refine mem_erase.2 ⟨fun he ↦ ?_, mem_erase.2 ⟨fun he ↦ ?_, (mem_U _).2 ⟨h₂, h₃⟩⟩⟩
    · have hlt := hcon s hs (he ▸ ho_mem h)
      rw [he] at hlt
      exact lt_irrefl _ hlt
    · rw [he] at h₁
      exact absurd h₁ (by simp [Node.root])
  -- Counting over the sweeps that start at the times `1 ≤ i < t`.
  have claim : ∀ i, P.SOORunFrom f (fun _ ↦ H) n e i → 1 ≤ i → i < t →
      t + H * A i + 1 ≤ i + H * (M - 1) := by
    intro i hr
    induction hr with
    | finish => intro _ hit; omega
    | @sweep i j hin hs hr' ih =>
      intro hi hit
      have hjn : j ≤ n := hs.le_budget
      have hAi : A i ≤ U'.card := hA i (by omega)
      have hmul : H * (A i + 1) ≤ H * (M - 1) := Nat.mul_le_mul_left H (by omega)
      have hmul' : H * (A i + 1) = H * A i + H := by rw [Nat.mul_add, Nat.mul_one]
      obtain ⟨hj, hg | ⟨-, hti⟩⟩ :=
        sweep_le_and_good_or_le hf hδ he0 hleaf hh1 hh hi hit htn hcon hs
      · obtain ⟨s, his, hsj, hst, h₁, h₂, h₃⟩ := hg
        have hsU := hgood s hst h₁ h₂ h₃
        by_cases hjt : j < t
        · have := ih (by omega) hjt
          have hAij := hA_lt i s j his hsj hsU
          have : H * (A i + 1) ≤ H * A j := Nat.mul_le_mul_left H hAij
          omega
        · have hAt := hA_lt i s t his hst hsU
          have hAt' := hA t htn
          have : H * (A i + 2) ≤ H * (M - 1) := Nat.mul_le_mul_left H (by omega)
          have : H * (A i + 2) = H * A i + 2 * H := by rw [Nat.mul_add, Nat.mul_comm H 2]
          omega
      · omega
  -- The first sweep expands only the root, and ends at time `1`.
  have hT0 : depth (expansionTrees e 0) = 0 := by
    rw [expansionTrees_zero, depth, Set.image_singleton]
    exact csSup_singleton _
  have hfirst : P.SOORunFrom f (fun _ ↦ H) n e 1 := by
    rcases hrun.runFrom with _ | ⟨-, hs₀, hr₁⟩
    · omega
    rw [hT0, Nat.zero_min] at hs₀
    rcases hs₀ with ⟨-, hlt⟩ | _ | ⟨-, -, hskip, -⟩ | ⟨-, -, -, -, -, -, hrest⟩
    · omega
    · omega
    · exact absurd (hskip Node.root (he0 ▸ hleaf 0 hn) rfl) not_lt_bot
    · rwa [hrest.eq_of_lt (by omega)] at hr₁
  have hM2 : 2 ≤ M := by omega
  have htM : t ≤ H * (M - 1) := by
    rcases Nat.lt_or_ge 1 t with h1t | h1t
    · have := claim 1 hfirst le_rfl h1t
      omega
    · have : 1 * 1 ≤ H * (M - 1) := Nat.mul_le_mul hH (by omega)
      omega
  have : H * (M - 1) < H * M := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

end HierarchicalPartition

end Cslib.MachineLearning.OptimisticOptimization
