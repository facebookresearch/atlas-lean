/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.TwoVelocityAlignment
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The aligned hyperbolic limit on the unit torus

The singular parameter approaches zero through positive values. The layer uses exactly
the same total initial mass as the transported bulk, so the composite approximation has
the prescribed initial value before any limit is taken.
-/

@[expose] public section

namespace TwoVelocityAlignment

open Set

local notation "𝕋" => AddCircle (1 : ℝ)

/-- For `γ > 1` there is a dominance threshold `cγ > 1`. Fix either direction `k` and two
nonnegative continuous density profiles on the unit torus with twice continuously differentiable
periodic lifts. Assume the minority is bounded below by some `μ > 0` and the minimum of the
majority is at least `cγ` times the maximum of the minority (equivalently, compare all pairs of
points). There is an initial layer, unique on `τ ≥ 0`, satisfying `0 < h(τ,x) ≤ F(-k,x) exp(-δτ)`
with a single `δ > 0`. For each `T > 0` there are `ε₀,C > 0` such that for all `0 < ε < ε₀`
a nonnegative mild solution exists on `[0,T]`. Uniformly there, the sum of the sup norms of the
two component errors relative to `(ρ₀(x-kt)-h(t/ε,x),h(t/ε,x))` in `(k,-k)` order is at most
`Cε`, with `ρ₀ = F(k)+F(-k)`. The layer and all constants in this estimate are independent of `ε`.

Sources: J. Banasiak and M. Lachowicz, *On a macroscopic limit of a kinetic model of alignment*,
arXiv:1207.2643, Lemma 5.1 and Theorem 5.2; published in Math. Models Methods Appl. Sci. 23
(2013), 2647–2670, doi:10.1142/S0218202513500425. This is the total-mass version, using (38)
and (46) rather than the single initial component printed in (41), after (47), and in Theorem
5.2. The scaled equation (16), the fast time, and the proof of Theorem 5.2 use `ε > 0`, not
the singular endpoint in the printed interval. -/
theorem_wanted alignedHyperbolicLimit : ∀ γ : ℝ, 1 < γ →
    ∃ c : ℝ, 1 < c ∧ ∀ (k : Bool) (F : Bool → C(𝕋, ℝ)),
      (∀ j x, 0 ≤ F j x) →
      (∀ j, ContDiff ℝ 2 (fun x : ℝ => F j (x : 𝕋))) →
      (∃ μ : ℝ, 0 < μ ∧ ∀ x, μ ≤ F (!k) x) →
      (∀ x y, c * F (!k) y ≤ F k x) →
      ∃ h : ℝ → C(𝕋, ℝ), IsInitialLayer γ F k h ∧
        (∀ h', IsInitialLayer γ F k h' → EqOn h' h (Ici 0)) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Ici 0, ∀ x,
          0 < h τ x ∧ h τ x ≤ F (!k) x * Real.exp (-δ * τ)) ∧
        ∀ T : ℝ, 0 < T → ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε ∈ Ioo 0 ε₀,
          ∃ f : Bool → ℝ → C(𝕋, ℝ), IsMildSolution γ ε T F f ∧ ∀ t ∈ Icc 0 T,
            ‖f k t - transportedMass F k t + h (t / ε)‖ + ‖f (!k) t - h (t / ε)‖ ≤ C * ε

end TwoVelocityAlignment
