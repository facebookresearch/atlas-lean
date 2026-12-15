/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib

/-! # Replacing an independent input to a measurable transformation -/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Replacing an independent input by another of the same law.**
On a probability space, let $H$ be an almost surely measurable map to a measurable space $E$.
Let $V_1,V_2$ take values in a measurable space $F$ and have the same law. Suppose each $V_i$
is independent of $H$, without assuming $V_1$ and $V_2$ are independent of one another. If
$g:E\times F\to G$ is measurable, then $(H,g(H,V_1))$ and $(H,g(H,V_2))$ have the same law.

Source: derived here by factoring the laws of the input pairs. -/
theorem IndepFun.identDistrib_replace_input {Ω H V E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace V] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure V} {history : Ω → H} {v₁ v₂ : Ω → V}
    (hh : AEMeasurable history P) (h₁ : IndepFun history v₁ P) (h₂ : IndepFun history v₂ P)
    (hv₁ : HasLaw v₁ ν P) (hv₂ : HasLaw v₂ ν P) {F : H × V → E} (hF : Measurable F) :
    IdentDistrib (fun ω ↦ (history ω, F (history ω, v₁ ω)))
      (fun ω ↦ (history ω, F (history ω, v₂ ω))) P P := by
  have hl : HasLaw history (P.map history) P := hasLaw_map hh
  have h := (h₁.hasLaw_prod hl hv₁).identDistrib (h₂.hasLaw_prod hl hv₂)
  exact h.comp (measurable_fst.prodMk hF)

/-- **Independence is preserved by a joint law.**
On probability spaces with measures $P$ and $Q$, respectively, let $(X,Y)$ and $(X',Y')$
take values in the product of two measurable spaces. Suppose the two pairs are almost surely
measurable and have the same joint law there. If $X$ and $Y$ are independent under $P$, then
$X'$ and $Y'$ are independent under $Q$.

Source: derived here from the joint product law and the two marginal laws. -/
theorem IdentDistrib.indepFun_prodMk_right {Ω Ω' E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {x : Ω → E} {y : Ω → F} {x' : Ω' → E} {y' : Ω' → F}
    (h : IdentDistrib (fun ω ↦ (x ω, y ω)) (fun ω ↦ (x' ω, y' ω)) P Q)
    (hI : IndepFun x y P) : IndepFun x' y' Q := by
  have hx : HasLaw x (P.map x) P :=
    hasLaw_map (measurable_fst.comp_aemeasurable h.aemeasurable_fst)
  have hy : HasLaw y (P.map y) P :=
    hasLaw_map (measurable_snd.comp_aemeasurable h.aemeasurable_fst)
  have hx' : HasLaw x' (P.map x) Q := (h.comp measurable_fst).hasLaw hx
  have hy' : HasLaw y' (P.map y) Q := (h.comp measurable_snd).hasLaw hy
  exact (indepFun_iff_hasLaw_prodMk_prod hx' hy').mpr (h.hasLaw (hI.hasLaw_prod hx hy))

end ProbabilityTheory
