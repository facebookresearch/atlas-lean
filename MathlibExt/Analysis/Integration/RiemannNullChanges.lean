/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Integrability

/-!
# Almost-everywhere comparison of Riemann integrals

Changing a function on a null set need not preserve its Riemann integrability. Comparison of
integrals here assumes both integrands already have Riemann integrals. One can then compare their
values in a common gauge integral where null changes are allowed.
-/

public section

open Set Filter MeasureTheory

namespace BoxIntegral

variable {n : ℕ} {I : Box (Fin n)} {f g : (Fin n → ℝ) → ℝ}

/-- **Almost-everywhere comparison for the Riemann integral on a box.** Let $I$ be a box in
$n$ real coordinates with strictly positive side lengths. Suppose $f$ and $g$ are real-valued
and Riemann integrable on $I$, using volume-weighted tagged sums with uniformly small mesh and
tags in the closed cells. If $f\le g$ Lebesgue-almost everywhere on the half-open box
$\prod_i(a_i,b_i]$, then the Riemann integral of $f$ is at most that of $g$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.6(v), p. 125. The source uses Darboux integration over bounded Jordan measurable sets by zero
extension. The fixed-box tagged-sum comparison is derived here. -/
theorem riemann_integral_mono_of_ae_le
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume)
    (hg : Integrable I IntegrationParams.Riemann g BoxAdditiveMap.volume)
    (hfg : f ≤ᵐ[volume.restrict (I : Set (Fin n → ℝ))] g) :
    integral I IntegrationParams.Riemann f BoxAdditiveMap.volume ≤
      integral I IntegrationParams.Riemann g BoxAdditiveMap.volume := by
  let k := fun x => max (g x - f x) 0
  have heq : g - f =ᵐ[volume.restrict (I : Set (Fin n → ℝ))] k :=
    hfg.mono fun x hx => (max_eq_left (sub_nonneg.mpr hx)).symm
  let y := integral I IntegrationParams.Riemann g BoxAdditiveMap.volume -
    integral I IntegrationParams.Riemann f BoxAdditiveMap.volume
  have h : HasIntegral I ⊥ (g - f) BoxAdditiveMap.volume y :=
    (hg.hasIntegral.sub hf.hasIntegral).mono bot_le
  have hk : HasIntegral I ⊥ k volume.toBoxAdditive.toSMul y :=
    HasIntegral.congr_ae (μ := volume) (l := ⊥) (I := I) (y := y) h heq rfl
  have hpos : 0 ≤ integral I ⊥ k volume.toBoxAdditive.toSMul :=
    integral_nonneg (fun x _ => le_max_right (g x - f x) 0) volume
  exact sub_nonneg.mp (hpos.trans_eq hk.integral_eq)

/-- **Zero extensions with equal values almost everywhere.** Let $s\subseteq\mathbb R^n$ and let
$I$ be a box with nondegenerate sides. Suppose the zero extensions of the real functions $f,g$
from $s$ to the whole space are Riemann integrable on $I$, using closed-cell tags and Lebesgue
volume weights. If, away from a Lebesgue-null set, $f(x)=g(x)$ for $x\in s$, then these two
extensions have equal Riemann integrals on $I$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.6(ii), p. 125. The source uses an enclosing rectangle for a bounded Jordan measurable set
and Darboux integrals; the fixed-box formulation under integrability of the two extensions is
derived here. -/
theorem riemann_integral_indicator_congr_ae {s : Set (Fin n → ℝ)}
    (hf : Integrable I IntegrationParams.Riemann (s.indicator f) BoxAdditiveMap.volume)
    (hg : Integrable I IntegrationParams.Riemann (s.indicator g) BoxAdditiveMap.volume)
    (heq : ∀ᵐ x ∂volume, x ∈ s → f x = g x) :
    integral I IntegrationParams.Riemann (s.indicator f) BoxAdditiveMap.volume =
      integral I IntegrationParams.Riemann (s.indicator g) BoxAdditiveMap.volume := by
  have H : s.indicator f =ᵐ[volume.restrict (I : Set (Fin n → ℝ))] s.indicator g := by
    filter_upwards [ae_restrict_of_ae heq] with x hx
    by_cases hs : x ∈ s <;> simp [Set.indicator, hs, hx]
  exact le_antisymm (riemann_integral_mono_of_ae_le hf hg H.le)
    (riemann_integral_mono_of_ae_le hg hf H.symm.le)

/-- **A Riemann-integrable zero extension supported on a null set has integral zero.** Let $s$
be a set in $\mathbb R^n$ and let $I$ be a box with strictly positive side lengths. Suppose the
extension of a real function $f$ by zero off $s$ is Riemann integrable on $I$, in the tagged-sum
sense with closed-cell tags and Lebesgue volume weights. If $f$ is zero on $s$ except on a
Lebesgue-null set, the Riemann integral of its zero extension on $I$ is zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.6(i), p. 125. The source uses Darboux integration on a bounded Jordan measurable set by zero
extension; the tagged-sum version for any $s$ with integrable extension is derived here. -/
theorem riemann_integral_indicator_eq_zero_of_ae {s : Set (Fin n → ℝ)}
    (hf : Integrable I IntegrationParams.Riemann (s.indicator f) BoxAdditiveMap.volume)
    (hz : ∀ᵐ x ∂volume, x ∈ s → f x = 0) :
    integral I IntegrationParams.Riemann (s.indicator f) BoxAdditiveMap.volume = 0 := by
  have H := riemann_integral_indicator_congr_ae (g := fun _ => 0) hf
    (by simpa only [Set.indicator_zero] using (integrable_zero (I := I)
      (l := IntegrationParams.Riemann) (vol := BoxAdditiveMap.volume (E := ℝ)))) hz
  simpa only [Set.indicator_zero, integral_zero] using H

/-- **Additivity of Riemann integrals over disjoint sets.** Let $I$ be a nondegenerate box in
$n$ real coordinates and let $s,t$ be disjoint subsets of $\mathbb R^n$. Suppose the extensions
of a real function by zero off $s$ and off $t$ both have Riemann integrals on $I$. Then the
extension by zero off $s\cup t$ has Riemann integral equal to the sum of those two integrals on
$I$. Here the integrals are limits of volume-weighted tagged sums with uniformly shrinking mesh
and tags in the closed cells.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.7, p. 125. The source assumes bounded Jordan measurable sets and Darboux integrability on a
containing rectangle. This fixed-box version, requiring only integrability of both extensions, is
derived here. -/
theorem hasIntegral_riemann_indicator_union_of_disjoint {s t : Set (Fin n → ℝ)} (hst : Disjoint s t)
    (hs : Integrable I IntegrationParams.Riemann (s.indicator f) BoxAdditiveMap.volume)
    (ht : Integrable I IntegrationParams.Riemann (t.indicator f) BoxAdditiveMap.volume) :
    HasIntegral I IntegrationParams.Riemann ((s ∪ t).indicator f) BoxAdditiveMap.volume
      (integral I IntegrationParams.Riemann (s.indicator f) BoxAdditiveMap.volume +
        integral I IntegrationParams.Riemann (t.indicator f) BoxAdditiveMap.volume) := by
  rw [indicator_union_of_disjoint hst]
  exact hs.hasIntegral.add ht.hasIntegral

end BoxIntegral
