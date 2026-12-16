/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.CountableCutLaw

/-! # State-dependent processing of fresh independent randomness -/

@[expose] public section

open MeasureTheory Filter Set

namespace ProbabilityTheory

/-- **A countable choice of law-preserving maps keeps the fresh input independent.**
Let $H$ and $V$ be independent measurable maps on a probability space, with values in
measurable spaces, and let $V$ have law $\nu$. Let $j(H)$ be a measurable choice in a
countable measurable space with measurable singletons. For each possible $j$, let $F_j$ be
measurable and take law $\nu$ to the same law $\mu$. Then $F_{j(H)}(V)$ has law $\mu$ and is
independent of $H$.

Source: derived here by factoring over the countably many choices. -/
theorem IndepFun.hasLaw_indepFun_of_countable_choice {Ω H V W J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure V} {μ : Measure W}
    {history : Ω → H} {fresh : Ω → V} (hInd : IndepFun history fresh P)
    (hh : Measurable history) (hv : Measurable fresh) (hl : HasLaw fresh ν P)
    (chooseIndex : H → J) (hj : Measurable chooseIndex) (F : J → V → W)
    (hF : ∀ j, Measurable (F j)) (hLaw : ∀ j, HasLaw (F j) μ ν) :
    let G (ω : Ω) := F (chooseIndex (history ω)) (fresh ω)
    HasLaw G μ P ∧ IndepFun history G P := by
  intro G
  let cut : Ω → J := chooseIndex ∘ history
  have hcut (j : J) : MeasurableSet {ω | cut ω = j} :=
    (hj.comp hh) (measurableSet_singleton j)
  let V' (j : J) := F j ∘ fresh
  have hV' (j : J) : Measurable (V' j) := (hF j).comp hv
  have hg : Measurable G := measurable_select_countable cut V' hcut hV'
  have hC (C : Set H) (hC : MeasurableSet C) (A : Set W) (hA : MeasurableSet A) :
      P (history ⁻¹' C ∩ G ⁻¹' A) = P (history ⁻¹' C) * μ A := by
    refine measure_select_countable_factor cut V' hcut hV' (hh hC) (fun j U hU ↦ ?_) hA
    let D := C ∩ chooseIndex ⁻¹' {j}
    have hD : MeasurableSet D := hC.inter (hj (measurableSet_singleton j))
    have he : history ⁻¹' C ∩ {ω | cut ω = j} = history ⁻¹' D := by
      ext ω; rfl
    rw [he]
    have hU' : P (V' j ⁻¹' U) = μ U := ((hLaw j).comp hl).measure_eq (p := (· ∈ U)) hU
    exact (hInd.measure_inter_preimage_eq_mul D (F j ⁻¹' U) hD ((hF j) hU)).trans
      (congrArg (fun x ↦ P (history ⁻¹' D) * x) hU')
  have hG : HasLaw G μ P := by
    refine ⟨hg.aemeasurable, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hg hA]
    simpa only [preimage_univ, univ_inter, measure_univ, one_mul] using
      hC univ MeasurableSet.univ A hA
  refine ⟨hG, indepFun_iff_measure_inter_preimage_eq_mul.mpr fun C A hC' hA ↦ ?_⟩
  have he : P (G ⁻¹' A) = μ A := hG.measure_eq (p := (· ∈ A)) hA
  rw [he]
  exact hC C hC' A hA

end ProbabilityTheory
