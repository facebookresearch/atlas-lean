/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.Indivisible
import Mathlib.Data.Fintype.EquivFin

/-!
# Envy after removing positively valued goods

`IsEFX` tests every good in the other bundle. `IsEFXPositive` skips goods worth zero to the
observer. They need not agree on a given allocation, even for nonnegative additive valuations.
See Alkassar, Fouz and Mehlhorn, *Complete EFX Allocations Exist for Four Additive Agents and
Up to Nine Goods*, Definition 1 (arXiv:2608.08590). For proportionality and complete allocations,
see Bouveret, Chevaleyre and Maudet, *Handbook of Computational Social Choice* (2016), §12.2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*}

/-- EFX tested only after removing a good of positive value to the comparing agent. -/
def IsEFXPositive [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (A : γ → ι) : Prop :=
  ∀ i j, ∀ g ∈ bundle A j, 0 < v i g →
    bundleValue v i ((bundle A j).erase g) ≤ value v A i

/-- Testing all goods includes testing all positively valued goods. -/
theorem IsEFX.isEFXPositive [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    {v : ι → γ → ℝ} {A : γ → ι} (h : IsEFX v A) : IsEFXPositive v A :=
  fun i j g hg _ => h i j g hg

/-- For strictly positive weights the two EFX conventions coincide on every allocation. -/
theorem isEFXPositive_iff_isEFX_of_pos [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    {v : ι → γ → ℝ} (hv : ∀ i g, 0 < v i g) (A : γ → ι) :
    IsEFXPositive v A ↔ IsEFX v A :=
  ⟨fun h i j g hg => h i j g hg (hv i g), IsEFX.isEFXPositive⟩

/-- A nonnegative additive valuation is monotone under inclusion of bundles. -/
theorem monotone_bundleValue {v : ι → γ → ℝ} (i : ι) (hv : ∀ g, 0 ≤ v i g) :
    Monotone (bundleValue v i) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hv g)

/-- Under nonnegative additivity the positive-good convention implies EF1. A nonempty
bundle containing no positive good is worth zero even before an item is removed. -/
theorem IsEFXPositive.isEF1 [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    {v : ι → γ → ℝ} {A : γ → ι} (h : IsEFXPositive v A) (hv : ∀ i g, 0 ≤ v i g) :
    IsEF1 v A := by
  intro i j hj
  by_cases hp : ∃ g ∈ bundle A j, 0 < v i g
  · obtain ⟨g, hg, hpos⟩ := hp
    exact ⟨g, hg, h i j g hg hpos⟩
  · obtain ⟨g, hg⟩ := hj
    refine ⟨g, hg, ?_⟩
    have hz : bundleValue v i ((bundle A j).erase g) = 0 :=
      Finset.sum_eq_zero fun x hx => le_antisymm
        (le_of_not_gt fun hpos => hp ⟨x, Finset.mem_of_mem_erase hx, hpos⟩) (hv i x)
    rw [hz]
    exact Finset.sum_nonneg fun x _ => hv i x

/-- In a complete allocation the comparison of every bundle to one's own yields the
proportional guarantee by summing over owners. Negative weights need not be excluded here. -/
theorem IsEF.isProportional [Fintype ι] [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} {A : γ → ι} (h : IsEF v A) : IsProportional v A := by
  intro i
  calc
    ∑ g, v i g = ∑ j, bundleValue v i (bundle A j) :=
      (Finset.sum_fiberwise Finset.univ A (v i)).symm
    _ ≤ ∑ _j : ι, value v A i := Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp [nsmul_eq_mul]

/-- If each good has a different owner, removing the one good in an occupied bundle
leaves it empty. Thus every such assignment is EFX for nonnegative additive valuations. -/
theorem isEFX_of_injective [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {A : γ → ι} (ha : Function.Injective A) :
    IsEFX v A := by
  intro i j g hg
  have hAg : A g = j := (Finset.mem_filter.mp hg).2
  have he : (bundle A j).erase g = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    exact hne (ha ((Finset.mem_filter.mp hx).2.trans hAg.symm))
  rw [he, bundleValue_empty]
  exact Finset.sum_nonneg fun x _ => hv i x

/-- A complete all-goods EFX allocation exists when there are no more goods than agents. -/
theorem exists_isEFX_of_card_le [Fintype ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) (hc : Fintype.card γ ≤ Fintype.card ι) :
    ∃ A : γ → ι, IsEFX v A := by
  let e := (Fintype.equivFin γ).toEmbedding.trans
    ((Fin.castLEEmb hc).trans (Fintype.equivFin ι).symm.toEmbedding)
  exact ⟨e, isEFX_of_injective hv e.injective⟩

end MathlibExt.GameTheory.FairDivision.Indivisible
