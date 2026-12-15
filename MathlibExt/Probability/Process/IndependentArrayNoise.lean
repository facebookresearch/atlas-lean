/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.IndependentPathBlocks
public import MathlibExt.Probability.Process.IndependentProductNoise

/-! # Separating a primary sample, a fresh sample, and earlier auxiliary samples -/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Independence after adding earlier auxiliary samples.**
Let $P$ and $Q$ be probability measures on measurable spaces $\Omega$ and $A$.
Let $H(\omega)$ and $V(\omega,a)$ be measurable maps with values in measurable spaces, and
assume $H(\omega)$ is independent of $V(\omega,a)$ under $P\otimes Q$. For any
$m\in\mathbb N$, under $P\otimes Q^{\otimes\mathbb N}$ the pair
$(H(\omega),(a_j)_{j<m})$ is independent of $V(\omega,a_m)$.

Source: derived here from the product law of the primary, current, and earlier samples. -/
theorem IndepFun.with_infinitePi_prefix {Ω A H V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace H] [MeasurableSpace V]
    {P : Measure Ω} {Q : Measure A} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {history : Ω → H} (hh : Measurable history) {fresh : Ω × A → V} (hf : Measurable fresh)
    (h : IndepFun (history ∘ Prod.fst) fresh (P.prod Q)) (m : ℕ) :
    let ν := Measure.infinitePi (fun _ : ℕ ↦ Q)
    IndepFun (fun w : Ω × (ℕ → A) ↦ (history w.1, fun j : Fin m ↦ w.2 j.val))
      (fun w ↦ fresh (w.1, w.2 m)) (P.prod ν) := by
  intro ν
  let pre (w : ℕ → A) (j : Fin m) := w j.val
  let ξ := ν.map pre
  have hpre : Measurable pre := Measurable.of_eval fun j ↦ measurable_pi_apply j.val
  have hpreLaw : HasLaw pre ξ ν := hasLaw_map hpre.aemeasurable
  have hEvalLaw : HasLaw (fun w : ℕ → A ↦ w m) Q ν :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) m).hasLaw
  have hEvalPre : HasLaw (fun w : ℕ → A ↦ (w m, pre w)) (Q.prod ξ) ν :=
    (indepFun_prefix_eval_infinitePi (fun _ : ℕ ↦ Q) m).symm.hasLaw_prod hEvalLaw hpreLaw
  have h₁ := (indepFun_prod₀ (HasLaw.id (μ := P)).aemeasurable hEvalPre.aemeasurable).hasLaw_prod
    ((HasLaw.id (μ := P)).comp (measurePreserving_fst (μ := P) (ν := ν)).hasLaw)
    (hEvalPre.comp (measurePreserving_snd (μ := P) (ν := ν)).hasLaw)
  have h₂ := (measurePreserving_prodAssoc P Q ξ).symm MeasurableEquiv.prodAssoc
  have hAll : HasLaw (fun w : Ω × (ℕ → A) ↦ ((w.1, w.2 m), pre w.2))
      ((P.prod Q).prod ξ) (P.prod ν) := h₂.hasLaw.comp h₁
  have hExt := h.with_product_noise (Q := ξ) (noise := id) (hh.comp measurable_fst).aemeasurable
    hf.aemeasurable measurable_id.aemeasurable
  exact hExt.comp_of_hasLaw (((hh.comp measurable_fst).comp measurable_fst).prodMk
    measurable_snd).aemeasurable (hf.comp measurable_fst).aemeasurable hAll

end ProbabilityTheory
