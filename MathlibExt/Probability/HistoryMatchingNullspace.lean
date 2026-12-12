/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Nullspace ambiguity in history matching

For the three-cell well map, total inventory varies along its one-dimensional kernel,
while the contrast between the first and third cells is determined by noiseless observations.
Two strictly positive fields have equal observations and unequal inventories, and their
observation laws agree after adding any fixed Borel probability noise law.

## Main results

* `MathlibExt.Probability.HistoryMatchingNullspace.historyMatchingNullspaceAmbiguity`
  characterizes the kernel,
  exhibits inventory ambiguity, proves noiseless contrast identifiability, and equates
  the two observation laws.

## References

* Source for the kernel computation: J. Lebl,
  *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6
  (version 6.11), Appendix A.4.2, the kernel of a matrix, https://www.jirka.org/diffyqs/.
  The inventory ambiguity, noiseless contrast reconstruction, and equality of noisy observation laws
  are derived here. The source attribution in the theorem documentation refers only to
  the kernel computation.
-/

public section

open MeasureTheory
open scoped Matrix

namespace MathlibExt.Probability.HistoryMatchingNullspace

/-- **Nullspace ambiguity in history matching.** Three unit-volume reservoir cells with
positive concentrations `x = (x₁, x₂, x₃)`, deterministic well map `Gx = (x₁ + x₂, x₂ + x₃)`
(`hG`) and total inventory `ℓ(x) = x₁ + x₂ + x₃` (`hl`). The kernel of `G` is spanned by
`(1, -1, 1)`, on which `ℓ` is nonzero, so the inventory is not determined by the well data:
the positive fields `(1, 1, 1)` and `(3/2, 1/2, 3/2)` give the same data `(2, 2)` but totals
`3` and `7/2`. In contrast `x₁ - x₃` (`hd`), which vanishes on the kernel, is determined as
the difference of the two observations in the noiseless model. The two displayed fields
induce identical observation laws after adding any fixed, parameter-independent Borel
probability noise law, so the inventory remains statistically unidentified. The
difference-of-observations reconstruction is stated as a noiseless identity.

Noise laws are Borel probability measures on `Fin 2 → ℝ`; measurability is via the product
Borel structure, which the page leaves implicit.

Source: J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6
(version 6.11), Appendix A.4.2, the kernel of a matrix, https://www.jirka.org/diffyqs/. -/
public theorem historyMatchingNullspaceAmbiguity
    (G : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (l d : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (hG : ∀ x, G x = ![x 0 + x 1, x 1 + x 2])
    (hl : ∀ x, l x = x 0 + x 1 + x 2)
    (hd : ∀ x, d x = x 0 - x 2) :
    LinearMap.ker G = Submodule.span ℝ {![1, -1, 1]} ∧
    l ![1, -1, 1] ≠ 0 ∧
    ¬ LinearMap.ker G ≤ LinearMap.ker l ∧
    G ![1, 1, 1] = ![2, 2] ∧
    G ![3/2, 1/2, 3/2] = ![2, 2] ∧
    l ![1, 1, 1] = 3 ∧
    l ![3/2, 1/2, 3/2] = 7/2 ∧
    (∀ i, 0 < (![1, 1, 1] : Fin 3 → ℝ) i) ∧
    (∀ i, 0 < (![3/2, 1/2, 3/2] : Fin 3 → ℝ) i) ∧
    (∃ x y : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      G x = G y ∧ l x ≠ l y) ∧
    LinearMap.ker G ≤ LinearMap.ker d ∧
    (∀ x, d x = (G x) 0 - (G x) 1) ∧
    (∀ x y, G x = G y → d x = d y) ∧
    ∀ (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ],
      MeasureTheory.Measure.map (fun e => G ![1, 1, 1] + e) μ =
        MeasureTheory.Measure.map (fun e => G ![3/2, 1/2, 3/2] + e) μ
    := by
  have hv : (![1, -1, 1] : Fin 3 → ℝ) ∈ LinearMap.ker G := by
    simp [LinearMap.mem_ker, hG]
  have hkernel : LinearMap.ker G = Submodule.span ℝ {![1, -1, 1]} := by
    apply le_antisymm
    · intro x hx
      have hzero := LinearMap.mem_ker.mp hx
      have h01 : x 0 + x 1 = 0 := by
        simpa [hG] using congrArg (fun z => z 0) hzero
      have h12 : x 1 + x 2 = 0 := by
        simpa [hG] using congrArg (fun z => z 1) hzero
      apply Submodule.mem_span_singleton.mpr
      refine ⟨x 0, ?_⟩
      ext i
      fin_cases i <;> simp <;> linarith
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  have hlv : l ![1, -1, 1] ≠ 0 := by norm_num [hl]
  have hnot : ¬ LinearMap.ker G ≤ LinearMap.ker l := by
    intro h
    exact hlv (LinearMap.mem_ker.mp (h hv))
  have hG₁ : G ![1, 1, 1] = ![2, 2] := by norm_num [hG]
  have hG₂ : G ![3/2, 1/2, 3/2] = ![2, 2] := by norm_num [hG]
  have hl₁ : l ![1, 1, 1] = 3 := by norm_num [hl]
  have hl₂ : l ![3/2, 1/2, 3/2] = 7/2 := by norm_num [hl]
  have hpos₁ : ∀ i, 0 < (![1, 1, 1] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hpos₂ : ∀ i, 0 < (![3/2, 1/2, 3/2] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hreconstruct : ∀ x, d x = (G x) 0 - (G x) 1 := by
    intro x
    simp only [hd, hG, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  refine ⟨hkernel, hlv, hnot, hG₁, hG₂, hl₁, hl₂, hpos₁, hpos₂, ?_, ?_,
    hreconstruct, ?_, ?_⟩
  · refine ⟨![1, 1, 1], ![3/2, 1/2, 3/2], hpos₁, hpos₂, hG₁.trans hG₂.symm, ?_⟩
    rw [hl₁, hl₂]
    norm_num
  · intro x hx
    apply LinearMap.mem_ker.mpr
    rw [hreconstruct, LinearMap.mem_ker.mp hx]
    simp
  · intro x y hxy
    rw [hreconstruct, hreconstruct, hxy]
  · intro μ _
    rw [hG₁, hG₂]

end MathlibExt.Probability.HistoryMatchingNullspace
