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
public import Mathlib.Topology.Basic
public import MathlibExt.Dynamics.EquilibriumStability

/-!
# Transcritical bifurcation normal form

Planned statement: Sotomayor's transcritical bifurcation.
-/

open Set
open MathlibExt.Dynamics.EquilibriumStability

/-- **Transcritical bifurcation normal form** (Sotomayor's transcritical conditions).

Let `U ⊆ ℝ²` be an open neighborhood of `(0, 0)` and `f ∈ C²(U, ℝ)` with the trivial
equilibrium branch `f (0, μ) = 0`, vanishing linearization `f_x(0, 0) = 0`, and the
nondegeneracy conditions `f_{xμ}(0, 0) ≠ 0` and `f_{xx}(0, 0) ≠ 0` (partial derivatives
written as iterated `deriv` of the coordinate slices). Then there is a `C¹` second
equilibrium branch `φ` of slope `φ'(0) = -2 f_{xμ}(0, 0) / f_{xx}(0, 0)`, crossing `x = 0`
transversely at `μ = 0`; the equilibria of `ẋ = f (x, μ)` in a box around the origin are
exactly the two branches; and the two branches exchange local asymptotic stability as `μ`
crosses `0`, with the orientation fixed by the sign of `f_{xμ}(0, 0)`: when it is negative
the trivial branch is locally asymptotically stable for `μ > 0` (and the nontrivial branch
for `μ < 0`), and vice versa when it is positive.

Sources: J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and
Bifurcations of Vector Fields*, Springer, 1983, Section 3.4 (Sotomayor's transcritical
conditions, pp. 149–150, https://doi.org/10.1007/978-1-4612-1140-2); S. Wiggins,
*Introduction to Applied Nonlinear Dynamical Systems and Chaos*, 2nd ed., Springer, 2003,
Chapter 20, Section 20.1 (transcritical bifurcation, https://doi.org/10.1007/b97481).
-/
theorem_wanted transcritical_bifurcation
    (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hU : IsOpen U) (h0U : (0, 0) ∈ U)
    (hf : ContDiffOn ℝ 2 f U)
    (htriv : ∀ μ, (0, μ) ∈ U → f (0, μ) = 0)
    (hfx : deriv (fun x => f (x, 0)) 0 = 0)
    (hfxmu : deriv (fun μ => deriv (fun x => f (x, μ)) 0) 0 ≠ 0)
    (hfxx : deriv (fun x => deriv (fun u => f (u, 0)) x) 0 ≠ 0) :
    ∃ δ > 0, ∃ ε > 0, ∃ φ : ℝ → ℝ,
      φ 0 = 0 ∧
      ContDiffOn ℝ 1 φ (Ioo (-ε) ε) ∧
      DifferentiableAt ℝ φ 0 ∧
      deriv φ 0 = -2 * deriv (fun μ => deriv (fun x => f (x, μ)) 0) 0 /
        deriv (fun x => deriv (fun u => f (u, 0)) x) 0 ∧
      (∀ μ ∈ Ioo (-ε) ε, (φ μ, μ) ∈ U ∧ f (φ μ, μ) = 0) ∧
      (∀ μ ∈ Ioo (-ε) ε, φ μ ∈ Ioo (-δ) δ) ∧
      (∀ μ ∈ Ioo (-ε) ε, μ ≠ 0 → φ μ ≠ 0) ∧
      (∀ x ∈ Ioo (-δ) δ, ∀ μ ∈ Ioo (-ε) ε, f (x, μ) = 0 → x = 0 ∨ x = φ μ) ∧
      ((deriv (fun μ => deriv (fun x => f (x, μ)) 0) 0 < 0 →
        (∀ μ ∈ Ioo 0 ε,
          (IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) 0 univ ∧
            ∃ r > 0, IsGloballyAttracting
              (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) 0 (Ioo (-r) r)) ∧
          ¬ IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) (φ μ) univ) ∧
        (∀ μ ∈ Ioo (-ε) 0,
          ¬ IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) 0 univ ∧
          (IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) (φ μ) univ ∧
            ∃ r > 0, IsGloballyAttracting
              (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) (φ μ)
                (Ioo (φ μ - r) (φ μ + r))))) ∧
      (0 < deriv (fun μ => deriv (fun x => f (x, μ)) 0) 0 →
        (∀ μ ∈ Ioo 0 ε,
          ¬ IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) 0 univ ∧
          (IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) (φ μ) univ ∧
            ∃ r > 0, IsGloballyAttracting
              (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) (φ μ)
                (Ioo (φ μ - r) (φ μ + r)))) ∧
        (∀ μ ∈ Ioo (-ε) 0,
          (IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) 0 univ ∧
            ∃ r > 0, IsGloballyAttracting
              (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) 0 (Ioo (-r) r)) ∧
          ¬ IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) (φ μ) univ)))

/-- **Saddle-node bifurcation normal form.** Let `U ⊆ ℝ²` be an open neighborhood of `(0, 0)`
and `f` twice continuously differentiable on `U`, with `f (0, 0) = 0`, `f_x(0, 0) = 0`,
`f_μ(0, 0) ≠ 0` and `f_{xx}(0, 0) ≠ 0` (partial derivatives written as iterated `deriv` of the
coordinate slices). Solutions of `ẋ = f (x, μ)` are taken on `[0, ∞)`. Then there are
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
