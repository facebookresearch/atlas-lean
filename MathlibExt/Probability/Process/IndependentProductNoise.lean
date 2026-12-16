/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.HasLaw

/-! # Enlarging an independent history by noise on a separate probability space -/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Independence after adding observations from another probability space.**
Let $H,V$ be almost surely measurable maps on a probability space with measure $P$, with
values in measurable spaces, and suppose they are independent under $P$. Let $Z$ be an almost
surely measurable map on a second probability space with measure $Q$. Under $P\otimes Q$,
the map $(\omega,\xi)\mapsto(H(\omega),Z(\xi))$ is independent of
$(\omega,\xi)\mapsto V(\omega)$.

Source: derived here by permuting the three product factors. -/
theorem IndepFun.with_product_noise {Ω Ξ H V E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace H] [MeasurableSpace V]
    [MeasurableSpace E] {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {history : Ω → H} {fresh : Ω → V} {noise : Ξ → E}
    (h : IndepFun history fresh P) (hh : AEMeasurable history P) (hf : AEMeasurable fresh P)
    (hn : AEMeasurable noise Q) :
    IndepFun (fun ω : Ω × Ξ ↦ (history ω.1, noise ω.2)) (fun ω ↦ fresh ω.1) (P.prod Q) := by
  let μ := P.map history
  let ν := P.map fresh
  let ξ := Q.map noise
  have hH : HasLaw history μ P := hasLaw_map hh
  have hF : HasLaw fresh ν P := hasLaw_map hf
  have hN : HasLaw noise ξ Q := hasLaw_map hn
  have hH' : HasLaw (fun ω : Ω × Ξ ↦ history ω.1) μ (P.prod Q) :=
    hH.comp (measurePreserving_fst (μ := P) (ν := Q)).hasLaw
  have hF' : HasLaw (fun ω : Ω × Ξ ↦ fresh ω.1) ν (P.prod Q) :=
    hF.comp (measurePreserving_fst (μ := P) (ν := Q)).hasLaw
  have hN' : HasLaw (fun ω : Ω × Ξ ↦ noise ω.2) ξ (P.prod Q) :=
    hN.comp (measurePreserving_snd (μ := P) (ν := Q)).hasLaw
  have hHN : HasLaw (fun ω : Ω × Ξ ↦ (history ω.1, noise ω.2)) (μ.prod ξ) (P.prod Q) :=
    (indepFun_prod₀ hh hn).hasLaw_prod hH' hN'
  have hPair := h.hasLaw_prod hH hF
  have hPair' := hPair.comp (measurePreserving_fst (μ := P) (ν := Q)).hasLaw
  have hAll := (indepFun_prod₀ hPair.aemeasurable hn).hasLaw_prod hPair' hN'
  let g (p : (H × V) × E) : (H × E) × V := ((p.1.1, p.2), p.1.2)
  have hg : MeasurePreserving g ((μ.prod ν).prod ξ) ((μ.prod ξ).prod ν) := by
    have h₁ := measurePreserving_prodAssoc μ ν ξ
    have h₂ := (MeasurePreserving.id μ).prod
      (Measure.measurePreserving_swap (μ := ν) (ν := ξ))
    have h₃ := (measurePreserving_prodAssoc μ ξ ν).symm MeasurableEquiv.prodAssoc
    exact h₃.comp (h₂.comp h₁)
  exact (indepFun_iff_hasLaw_prodMk_prod hHN hF').mpr (hg.hasLaw.comp hAll)

-- Pulling independent variables back along a map with the correct input law preserves their
-- independence.
lemma IndepFun.comp_of_hasLaw {Ω Ξ E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ξ → E} {Y : Ξ → F} (h : IndepFun X Y Q)
    (hX : AEMeasurable X Q) (hY : AEMeasurable Y Q) {g : Ω → Ξ} (hg : HasLaw g Q P) :
    IndepFun (X ∘ g) (Y ∘ g) P := by
  have hx : HasLaw X (Q.map X) Q := hasLaw_map hX
  have hy : HasLaw Y (Q.map Y) Q := hasLaw_map hY
  exact (indepFun_iff_hasLaw_prodMk_prod (hx.comp hg) (hy.comp hg)).mpr
    ((h.hasLaw_prod hx hy).comp hg)

end ProbabilityTheory
