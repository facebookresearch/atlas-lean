/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Interval.Set.Basic
public import MathlibExt.Dynamics.EquilibriumStability

/-!
# Saddle-node bifurcation normal form

Planned statement: the fold of equilibria of a scalar equation `ẋ = f (x, μ)` at a
saddle-node point, with the stability of the equilibria on each side.
-/

@[expose] public section

open Set
open MathlibExt.Dynamics.EquilibriumStability

namespace WantedExt.Dynamics.SaddleNodeBifurcationWanted

/-- **Saddle-node bifurcation normal form.** Let `U ⊆ ℝ²` be an open neighborhood of `(0, 0)`
and `f` twice continuously differentiable on `U`, with `f (0, 0) = 0`, `f_x(0, 0) = 0`,
`f_μ(0, 0) ≠ 0` and `f_{xx}(0, 0) ≠ 0` (partial derivatives written as iterated `deriv` of the
coordinate slices). Write `Solₘ` for the solutions of `ẋ = f (x, μ)` on `[0, ∞)`. Then there are
`δ, ε > 0` with the box `(-δ, δ) × (-ε, ε)` inside `U`, and a function `φ`, twice continuously
differentiable on `(-δ, δ)` with values in `(-ε, ε)`, such that `φ 0 = 0`, `φ' 0 = 0`,
`φ'' 0 = -f_{xx}(0, 0) / f_μ(0, 0)`, and for `(x, μ)` in the box, `f (x, μ) = 0` exactly when
`μ = φ x`; every function with this last property agrees with `φ` on `(-δ, δ)`. With
`σ = -sgn (f_{xx}(0, 0) / f_μ(0, 0))` and `μ ∈ (-ε, ε)`:

1. if `σ μ < 0`, `f (·, μ)` has no zero in `(-δ, δ)`;
2. for `μ = 0`, the only zero in `(-δ, δ)` is `0`, and it is semistable: for some `r > 0`,
   solutions starting in `[0, r)` tend to `0` while `0` is not Lyapunov stable for solutions
   starting in `(-r, 0]`, or the same with the two sides exchanged;
3. if `σ μ > 0`, the zeros in `(-δ, δ)` are exactly two points `x₋ < 0 < x₊`, both
   hyperbolic (`f_x ≠ 0` there), one locally asymptotically stable with `f_x < 0` (Lyapunov
   stable and attracting the solutions that start near it) and the other unstable with
   `f_x > 0` (not Lyapunov stable);

and `sgn f_x(x, φ x) = sgn (x f_{xx}(0, 0))` for `0 < |x| < δ`.

Sources: J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and
Bifurcations of Vector Fields*, Springer, 1983, Section 3.4, Theorem 3.4.1 (Sotomayor's
saddle-node criterion, pp. 148–150, https://doi.org/10.1007/978-1-4612-1140-2);
Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Springer, 2004, Chapter 3
(topological normal form of the fold bifurcation, https://doi.org/10.1007/978-1-4757-3978-7).
-/
theorem_wanted saddle_node_bifurcation
    (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hU : IsOpen U) (h0U : (0, 0) ∈ U)
    (hf : ContDiffOn ℝ 2 f U)
    (hf0 : f (0, 0) = 0)
    (hfx : deriv (fun x => f (x, 0)) 0 = 0)
    (hfmu : deriv (fun μ => f (0, μ)) 0 ≠ 0)
    (hfxx : deriv (fun x => deriv (fun u => f (u, 0)) x) 0 ≠ 0) :
    ∃ δ > 0, ∃ ε > 0, ∃ φ : ℝ → ℝ,
      Ioo (-δ) δ ×ˢ Ioo (-ε) ε ⊆ U ∧
      ContDiffOn ℝ 2 φ (Ioo (-δ) δ) ∧
      MapsTo φ (Ioo (-δ) δ) (Ioo (-ε) ε) ∧
      φ 0 = 0 ∧ deriv φ 0 = 0 ∧
      deriv (deriv φ) 0 = -(deriv (fun x => deriv (fun u => f (u, 0)) x) 0 /
        deriv (fun μ => f (0, μ)) 0) ∧
      (∀ x ∈ Ioo (-δ) δ, ∀ μ ∈ Ioo (-ε) ε, f (x, μ) = 0 ↔ μ = φ x) ∧
      (∀ ψ : ℝ → ℝ, (∀ x ∈ Ioo (-δ) δ, ∀ μ ∈ Ioo (-ε) ε, f (x, μ) = 0 ↔ μ = ψ x) →
        EqOn ψ φ (Ioo (-δ) δ)) ∧
      (∀ μ ∈ Ioo (-ε) ε,
        -Real.sign (deriv (fun x => deriv (fun u => f (u, 0)) x) 0 /
          deriv (fun μ => f (0, μ)) 0) * μ < 0 →
        ∀ x ∈ Ioo (-δ) δ, f (x, μ) ≠ 0) ∧
      ((∀ x ∈ Ioo (-δ) δ, f (x, 0) = 0 ↔ x = 0) ∧
        ∃ r > 0,
          (IsGloballyAttracting (fun p => IsIntegralCurveOn p (fun _ y => f (y, 0)) (Ici 0))
              0 (Ico 0 r) ∧
            ¬ IsLyapunovStable (fun p => IsIntegralCurveOn p (fun _ y => f (y, 0)) (Ici 0))
              0 (Ioc (-r) 0)) ∨
          (IsGloballyAttracting (fun p => IsIntegralCurveOn p (fun _ y => f (y, 0)) (Ici 0))
              0 (Ioc (-r) 0) ∧
            ¬ IsLyapunovStable (fun p => IsIntegralCurveOn p (fun _ y => f (y, 0)) (Ici 0))
              0 (Ico 0 r))) ∧
      (∀ μ ∈ Ioo (-ε) ε,
        0 < -Real.sign (deriv (fun x => deriv (fun u => f (u, 0)) x) 0 /
          deriv (fun μ => f (0, μ)) 0) * μ →
        ∃ xm ∈ Ioo (-δ) 0, ∃ xp ∈ Ioo 0 δ,
          (∀ x ∈ Ioo (-δ) δ, f (x, μ) = 0 ↔ x = xm ∨ x = xp) ∧
          deriv (fun u => f (u, μ)) xm ≠ 0 ∧ deriv (fun u => f (u, μ)) xp ≠ 0 ∧
          ((deriv (fun u => f (u, μ)) xm < 0 ∧ 0 < deriv (fun u => f (u, μ)) xp ∧
              (IsLyapunovStable (fun p => IsIntegralCurveOn p (fun _ y => f (y, μ)) (Ici 0))
                  xm univ ∧
                ∃ r > 0, IsGloballyAttracting
                  (fun p => IsIntegralCurveOn p (fun _ y => f (y, μ)) (Ici 0)) xm
                    (Ioo (xm - r) (xm + r))) ∧
              ¬ IsLyapunovStable (fun p => IsIntegralCurveOn p (fun _ y => f (y, μ)) (Ici 0))
                xp univ) ∨
            (0 < deriv (fun u => f (u, μ)) xm ∧ deriv (fun u => f (u, μ)) xp < 0 ∧
              ¬ IsLyapunovStable (fun p => IsIntegralCurveOn p (fun _ y => f (y, μ)) (Ici 0))
                xm univ ∧
              (IsLyapunovStable (fun p => IsIntegralCurveOn p (fun _ y => f (y, μ)) (Ici 0))
                  xp univ ∧
                ∃ r > 0, IsGloballyAttracting
                  (fun p => IsIntegralCurveOn p (fun _ y => f (y, μ)) (Ici 0)) xp
                    (Ioo (xp - r) (xp + r)))))) ∧
      (∀ x ∈ Ioo (-δ) δ, x ≠ 0 →
        Real.sign (deriv (fun u => f (u, φ x)) x) =
          Real.sign (x * deriv (fun x => deriv (fun u => f (u, 0)) x) 0))

end WantedExt.Dynamics.SaddleNodeBifurcationWanted
