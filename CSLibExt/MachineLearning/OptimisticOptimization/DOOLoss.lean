/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.Assumptions
public import CSLibExt.MachineLearning.OptimisticOptimization.DOO
public import CSLibExt.MachineLearning.OptimisticOptimization.Loss
import CSLibExt.MachineLearning.OptimisticOptimization.NearOptimalCells
import Mathlib.Order.Nat

/-!
# The loss of DOO

Let `f` be locally smooth around a maximizer `x*` with respect to a semi-metric `ℓ`, let `δ` bound
the diameters of the cells of a hierarchical partition, let the cells be well shaped for `ℓ` and
`δ` with constant `ν`, and let `d ≥ 0` and `C > 0` satisfy the `ν`-near-optimality condition up to
`δ(0)` for `f`. For `n : ℕ`, let `h(n)` be the least `h` with `n ≤ C ∑_{l ≤ h} δ(l)^{-d}`. Every
run of DOO with budget `n` whose b-values use `δ` returns a point `x(n)` with loss at most
`δ(h(n))`.

## Main statements

* `HierarchicalPartition.IsDOORun.exists_isLeast_and_loss_le`: the loss of DOO.

## Implementation notes

`h(n)` is stated as the least element (`IsLeast`) of the set of the integers `h` with
`n ≤ C ∑_{l ≤ h} δ(l)^{-d}`, and the theorem proves that it exists. The statements need only the
assumptions, DOO and the loss, which this module imports publicly; the number of near-optimal
cells and the least element of a nonempty set of natural numbers are used only in proofs.

## References

* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011), Theorem 1.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 3.3.1, Theorem 3.2.
-/

@[expose] public section

open Set Finset

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} {K : ℕ}

namespace HierarchicalPartition

variable {P : HierarchicalPartition X K}

open Node

/- Let `f` satisfy `f x* - f x ≤ ℓ x x*` for every `x`, and let `δ` bound the diameters of the
cells (`BoundsDiameters`). Then every node `m` whose cell contains `x*` has b-value at least
`f x*`: `f x* ≤ f (x_m) + δ m.1`. -/
theorem le_bValue_of_mem_cell {ℓ : SemiMetric X} {f : X → ℝ} {xstar : X}
    (hf : ∀ x, f xstar - f x ≤ ℓ x xstar) {δ : ℕ → ℝ}
    (hδ : P.BoundsDiameters ℓ δ) {m : Node K} (hm : xstar ∈ P.cell m.1 m.2) :
    f xstar ≤ P.bValue f δ m := by
  have h₁ := hf (P.center m.1 m.2)
  have h₂ := hδ.2.2 m.1 m.2 xstar hm
  unfold bValue
  linarith

/- For every `e : ℕ → Node K`, every `s : ℕ` and every point `x`, the tree `expansionTrees e s`
has a leaf whose cell contains `x`. -/
theorem exists_isLeaf_expansionTrees_mem_cell (P : HierarchicalPartition X K) (e : ℕ → Node K)
    (s : ℕ) (x : X) : ∃ m, IsLeaf (expansionTrees e s) m ∧ x ∈ P.cell m.1 m.2 := by
  classical
  have hK : 0 < K := P.branching_pos
  -- The nodes `o l` of depth `l` whose cells contain `x`.
  have hex := fun l ↦ P.existsUnique_mem_cell l x
  let o : ℕ → Node K := fun l ↦ ⟨l, (hex l).exists.choose⟩
  have ho_mem : ∀ l, x ∈ P.cell l (o l).2 := fun l ↦ (hex l).exists.choose_spec
  have ho_uniq : ∀ m : Node K, x ∈ P.cell m.1 m.2 → m = o m.1 := fun m hm ↦
    Node.ext_iff'.2 ⟨rfl, congrArg Fin.val ((hex m.1).unique hm (ho_mem m.1))⟩
  have ho_child : ∀ l, ∃ k, (o l).child k = o (l + 1) := fun l ↦ by
    have hm := ho_mem l
    rw [← P.iUnion_children l (o l).2, Set.mem_iUnion] at hm
    obtain ⟨k, hk⟩ := hm
    exact ⟨k, ho_uniq ((o l).child k) hk⟩
  -- The least depth `g` such that `o g` is none of `e 0, …, e (s - 1)`.
  have hp : ∃ l, ∀ s' < s, e s' ≠ o l := by
    refine ⟨(range s).sup (fun s' ↦ (e s').1) + 1, fun s' hs' he ↦ ?_⟩
    have := Finset.le_sup (f := fun s' ↦ (e s').1) (Finset.mem_range.2 hs')
    rw [he] at this
    exact absurd this (Nat.not_succ_le_self _)
  have hg : ∀ s' < s, e s' ≠ o (Nat.find hp) := Nat.find_spec hp
  -- `o g` lies in the tree: it is the root, or a child of the expanded node `o (g - 1)`.
  have hmem : o (Nat.find hp) ∈ expansionTrees e s := by
    rcases Nat.eq_zero_or_pos (Nat.find hp) with h0 | hpos
    · rw [Node.eq_root_of_fst_eq_zero (m := o (Nat.find hp)) h0]
      exact root_mem_expansionTrees e s
    · obtain ⟨s₁, hs₁, he₁⟩ : ∃ s₁ < s, e s₁ = o (Nat.find hp - 1) := by
        have := Nat.find_min hp (show Nat.find hp - 1 < Nat.find hp by omega)
        simpa only [not_forall, not_not, exists_prop] using this
      obtain ⟨k, hk⟩ := ho_child (Nat.find hp - 1)
      rw [Nat.sub_add_cancel hpos] at hk
      rw [← hk, ← he₁]
      exact expansionTrees_mono e (Nat.succ_le_of_lt hs₁) (child_mem_expand _ _ _)
  exact ⟨o (Nat.find hp), (isLeaf_expansionTrees_iff hK).2 ⟨hmem, hg⟩, ho_mem _⟩

/- For every `e : ℕ → Node K` and `s : ℕ`, an expanded node of `expansionTrees e s`, a node of it
one of whose children lies in it, is one of `e 0, …, e (s - 1)`. -/
theorem exists_eq_of_mem_expandedNodes {e : ℕ → Node K} {s : ℕ} {m : Node K}
    (hm : m ∈ expandedNodes (expansionTrees e s)) : ∃ s' < s, e s' = m := by
  obtain ⟨-, k, hk⟩ := mem_expandedNodes.1 hm
  rcases mem_expansionTrees.1 hk with h | ⟨s', hs', k', hk'⟩
  · exact absurd h (child_ne_root _ _)
  · exact ⟨s', hs', (child_inj.1 hk').1⟩

/-- **Loss of DOO.** Let `P` be a hierarchical partition of `X` with branching factor `K`, `ℓ` a
semi-metric on `X`, and `f : X → ℝ` locally smooth around a maximizer `x*` with respect to `ℓ`
(`IsLocallySmoothAroundMax ℓ f`), with maximum `f* = f x*`. Let `δ` bound the diameters of the
cells (`P.BoundsDiameters ℓ δ`), let the cells be well shaped for `ℓ` and `δ` with constant `ν`
(`P.WellShaped ℓ δ ν`), and let `d ≥ 0` and `C > 0` satisfy the `ν`-near-optimality condition up
to `δ 0` for `f` (`NearOptimalityCondition ℓ f ν (δ 0) d C`). For `n : ℕ`, let `h(n)` be the
smallest integer `h ≥ 0` such that `n ≤ C * ∑_{l=0}^{h} δ l ^ (-d)`, the sum over
`Finset.range (h + 1)` of real powers (`Real.rpow`); it exists. Then every run of DOO with budget
`n` whose b-values use `δ` (`P.IsDOORun f δ n e r`) returns the point `x(n) = P.center r.1 r.2`,
whose loss `r_n = loss f (x(n))`, which is `f* - f (x(n))` (`loss_eq_max_sub`), satisfies
`r_n ≤ δ (h(n))`. The bound is in terms of the number `n` of expansions.

The conclusion reads: some `hn` is the least element (`IsLeast`) of the set of the integers `h`
with `n ≤ C * ∑_{l=0}^{h} δ l ^ (-d)`, and `loss f (x(n)) ≤ δ hn`. A least element is unique, so
`hn` is `h(n)` and the bound holds at `h(n)`.

The sources take `ν > 0`; the statement holds for every real `ν`, as an extension. -/
theorem IsDOORun.exists_isLeast_and_loss_le {ℓ : SemiMetric X} {f : X → ℝ}
    (hf : IsLocallySmoothAroundMax ℓ f) {δ : ℕ → ℝ} (hδ : P.BoundsDiameters ℓ δ) {ν d C : ℝ}
    (hshape : P.WellShaped ℓ δ ν) (hcond : NearOptimalityCondition ℓ f ν (δ 0) d C)
    (hd : 0 ≤ d) (hC : 0 < C) {n : ℕ} {e : ℕ → Node K} {r : Node K}
    (hrun : P.IsDOORun f δ n e r) :
    ∃ hn, IsLeast {h : ℕ | (n : ℝ) ≤ C * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-d)} hn ∧
      loss f (P.center r.1 r.2) ≤ δ hn := by
  classical
  obtain ⟨xstar, hxs⟩ := hf
  have hK : 0 < K := P.branching_pos
  have hmax : ∀ y, f y ≤ f xstar := fun y ↦ (hxs y).1
  have hsup : (⨆ y, f y) = f xstar := iSup_eq_of_isMaxOn (isMaxOn_univ_iff.2 hmax)
  have hδpos : ∀ l, 0 < δ l := hδ.1
  have hδanti : Antitone δ := antitone_nat_of_succ_le hδ.2.1
  have hδ0 : ∀ l, δ l ≤ δ 0 := fun l ↦ hδanti (Nat.zero_le l)
  -- `h(n)` exists: every term of the sum is at least `δ(0)^(-d) > 0`.
  have hterm : ∀ l, Real.rpow (δ 0) (-d) ≤ Real.rpow (δ l) (-d) := fun l ↦
    Real.rpow_le_rpow_of_nonpos (hδpos l) (hδ0 l) (by linarith)
  have hpos0 : 0 < Real.rpow (δ 0) (-d) := Real.rpow_pos_of_pos (hδpos 0) _
  have hne : {h : ℕ | (n : ℝ) ≤ C * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-d)}.Nonempty := by
    obtain ⟨h, hh⟩ := exists_nat_ge ((n : ℝ) / (C * Real.rpow (δ 0) (-d)))
    refine ⟨h, ?_⟩
    have hsum : ((h : ℝ) + 1) * Real.rpow (δ 0) (-d) ≤
        ∑ l ∈ range (h + 1), Real.rpow (δ l) (-d) := by
      have := Finset.sum_le_sum (s := range (h + 1)) fun l _ ↦ hterm l
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    have hCpos : 0 < C * Real.rpow (δ 0) (-d) := mul_pos hC hpos0
    have hn : (n : ℝ) ≤ h * (C * Real.rpow (δ 0) (-d)) := (div_le_iff₀ hCpos).1 hh
    change (n : ℝ) ≤ C * _
    nlinarith
  have hleast := hne.isLeast_natFind
  refine ⟨Nat.find hne, hleast, ?_⟩
  have hleaf : ∀ s < n, IsLeaf (expansionTrees e s) (e s) := fun s hs ↦ hrun.isLeaf hs
  -- The b-value of every expanded node is at least `f*`, as that of a leaf whose cell contains
  -- `x*` is.
  have hgood : ∀ s < n, f xstar ≤ P.bValue f δ (e s) := fun s hs ↦ by
    obtain ⟨m, hm, hmx⟩ := P.exists_isLeaf_expansionTrees_mem_cell e s xstar
    exact (le_bValue_of_mem_cell (fun x ↦ (hxs x).2) hδ hmx).trans (hrun.bValue_le hs hm)
  -- `h_max`, the largest depth of an expanded node (`0` if there is none).
  set hmaxd := (range n).sup fun s ↦ (e s).1 with hhmaxd
  -- The near-optimal cells `I_l` and the nodes `U k = {(l, i) : l < k, i ∈ I_l}`.
  set I : (l : ℕ) → Finset (Fin (K ^ l)) := fun l ↦
    univ.filter fun i : Fin (K ^ l) ↦ (⨆ y, f y) ≤ f (P.center l i) + δ l with hI
  let U : ℕ → Finset (Node K) := fun k ↦
    (range k).biUnion fun l ↦ (I l).image fun i ↦ (⟨l, i⟩ : Node K)
  have hUcard : ∀ k, (U k).card ≤ ∑ l ∈ range k, (I l).card := by
    intro k
    induction k with
    | zero => rw [Finset.sum_range_zero]; simp [U]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      calc (U (k + 1)).card
          ≤ ((I k).image fun i ↦ (⟨k, i⟩ : Node K)).card + (U k).card := by
            simp only [U, Finset.range_add_one, Finset.biUnion_insert]
            exact Finset.card_union_le _ _
        _ ≤ (I k).card + ∑ l ∈ range k, (I l).card := add_le_add Finset.card_image_le ih
        _ = _ := add_comm _ _
  have mem_U : ∀ (k : ℕ) (m : Node K), m.1 < k → f xstar ≤ P.bValue f δ m → m ∈ U k := by
    rintro k ⟨l, i⟩ hl hm
    simp only [U, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    refine ⟨l, hl, i, ?_, rfl⟩
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and, hsup]
    exact hm
  -- `n = |E|` for the expanded nodes `E` of `T_n`, and `E ⊆ U (h_max + 1)`.
  have hT := hrun.isExplorationTreeAfter (le_refl n)
  have hfinT : (expansionTrees e n).Finite := IsExplorationTree.finite ⟨n, hT⟩
  have hfinE := hfinT.subset (expandedNodes_subset _)
  have hcardE : (expandedNodes (expansionTrees e n)).ncard = n :=
    IsExplorationTreeAfter.ncard_expandedNodes hK hT
  have hEU : n ≤ (U (hmaxd + 1)).card := by
    rw [← hcardE, Set.ncard_eq_toFinset_card _ hfinE]
    refine Finset.card_le_card_of_injOn id (fun m hm ↦ ?_) (Set.injOn_id _)
    obtain ⟨s, hs, rfl⟩ := exists_eq_of_mem_expandedNodes (hfinE.mem_toFinset.1 hm)
    exact mem_U _ _ (Nat.lt_succ_of_le (Finset.le_sup (f := fun s ↦ (e s).1)
      (Finset.mem_range.2 hs))) (hgood s hs)
  -- So `n ≤ C ∑_{l ≤ h_max} δ(l)^(-d)`, and `h(n) ≤ h_max`.
  have hmem : (n : ℝ) ≤ C * ∑ l ∈ range (hmaxd + 1), Real.rpow (δ l) (-d) :=
    calc (n : ℝ) ≤ ((U (hmaxd + 1)).card : ℝ) := by exact_mod_cast hEU
      _ ≤ ∑ l ∈ range (hmaxd + 1), ((I l).card : ℝ) := by exact_mod_cast hUcard _
      _ ≤ ∑ l ∈ range (hmaxd + 1), C * Real.rpow (δ l) (-d) :=
        Finset.sum_le_sum fun l _ ↦
          P.card_nearOptimalCells_le ℓ f hshape hcond (hδpos l) (hδ0 l)
      _ = C * ∑ l ∈ range (hmaxd + 1), Real.rpow (δ l) (-d) := (Finset.mul_sum _ _ _).symm
  have hle : Nat.find hne ≤ hmaxd := hleast.2 hmem
  -- A node of `T_n` of depth `h_max` whose b-value is at least `f*`.
  obtain ⟨m, hmT, hmd, hmgood⟩ :
      ∃ m ∈ expansionTrees e n, m.1 = hmaxd ∧ f xstar ≤ P.bValue f δ m := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · refine ⟨Node.root, root_mem_expansionTrees e 0, by simp [hmaxd, Node.root],
        le_bValue_of_mem_cell (fun x ↦ (hxs x).2) hδ ?_⟩
      exact (P.cell_zero _).symm ▸ Set.mem_univ xstar
    · obtain ⟨s, hs, hsd⟩ := Finset.exists_mem_eq_sup (range n)
        (Finset.nonempty_range_iff.2 (by omega)) fun s ↦ (e s).1
      have hs' := Finset.mem_range.1 hs
      exact ⟨e s, expansionTrees_mono e hs'.le (hleaf s hs').1, hsd.symm, hgood s hs'⟩
  -- `f(x(n)) ≥ f(x_m) ≥ f* - δ(h_max) ≥ f* - δ(h(n))`.
  rw [loss_eq_max_sub hmax]
  have h₁ := hrun.2.2 m hmT
  have h₂ : δ hmaxd ≤ δ (Nat.find hne) := hδanti hle
  unfold bValue at hmgood
  have h₃ : δ m.1 = δ hmaxd := by rw [hmd]
  linarith

end HierarchicalPartition

end Cslib.MachineLearning.OptimisticOptimization
