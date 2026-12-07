/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Analysis.PDE.HeatMaximumPrinciple

/-!
# Weak maximum principle for second-order uniformly parabolic operators

Let `U` be a nonempty bounded open subset of `ℝⁿ` and `T > 0`. The space-time cylinder is
`U_T = (0, T] × U`, with time as the first coordinate, closure `[0, T] × closure U`, and
parabolic boundary `parabolicBoundary U T`. Let
`Lu = -∑ᵢⱼ aⁱʲ u_{xᵢxⱼ} + ∑ᵢ bⁱ u_{xᵢ} + c u` be uniformly elliptic with symmetric
coefficients `aⁱʲ = aʲⁱ` and continuous bounded coefficients on `U_T`. A classical
subsolution `u ∈ C^{2,1}(U_T) ∩ C(closure U_T)` of `u_t + Lu ≤ 0` cannot exceed the maximum
of its positive part on the parabolic boundary: if `c ≡ 0` the maximum over the closed
cylinder is attained on the parabolic boundary, and if `c ≥ 0` it is bounded by the maximum
of `u⁺ = max(u, 0)` there.

## Main results

* `weak_maximum_principle`: weak maximum principle for `c ≡ 0` and for `c ≥ 0`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, Section 7.1.4,
  Theorems 8 and 9 (Weak maximum principle for parabolic equations), pp. 390–392,
  https://doi.org/10.1090/gsm/019.
-/

@[expose] public section

open Set Topology

open MathlibExt.Analysis.PDE.HeatMaximumPrinciple

namespace WantedExt.Analysis.UniformlyParabolicMaximumPrincipleWanted

/-- **Weak maximum principle for second-order uniformly parabolic operators.** Let `U` be a
nonempty bounded open subset of `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`) and `T > 0` (nonemptiness
is the standard domain hypothesis). Let `Lu = -∑ᵢⱼ aⁱʲ u_{xᵢxⱼ} + ∑ᵢ bⁱ u_{xᵢ} + c u` with
symmetric uniformly elliptic `a` and continuous bounded coefficients on
`U_T = (0, T] × U`, and let `u ∈ C^{2,1}(U_T) ∩ C(closure U_T)` satisfy `u_t + Lu ≤ 0` on
`U_T`, with `ut` its left time derivative. If `c ≡ 0` on `U_T`, `u` attains its maximum over
`[0, T] × closure U` on the parabolic boundary; if `c ≥ 0` on `U_T`, every value of `u` on
the closed cylinder is bounded by `max (u q) 0` for some parabolic-boundary point `q`, i.e.
`max u ≤ max u⁺` on the parabolic boundary. This is Section 7.1.4, Theorems 8 and 9, of
L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, pp. 390–392,
https://doi.org/10.1090/gsm/019. -/
theorem_wanted weak_maximum_principle {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T)
    (hUb : Bornology.IsBounded U) (hU : IsOpen U) (hne : U.Nonempty)
    {u ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
      (Icc 0 T ×ˢ closure U))
    (hx : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (ht : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      HasDerivWithinAt (fun s => u s x) (ut t x) (Iic t) t)
    (hsymm : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, (a t x).IsSymm)
    (hell : ∃ θ > 0, ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a t x i j * ξ i * ξ j)
    (ha_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => a p.1 p.2 i j) (Ioc 0 T ×ˢ U))
    (hb_cont : ∀ i, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => b p.1 p.2 i) (Ioc 0 T ×ˢ U))
    (hc_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => c p.1 p.2) (Ioc 0 T ×ˢ U))
    (ha_bdd : ∃ M, ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ∀ i j, |a t x i j| ≤ M)
    (hb_bdd : ∃ M, ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ∀ i, |b t x i| ≤ M)
    (hc_bdd : ∃ M, ∀ t ∈ Ioc 0 T, ∀ x ∈ U, |c t x| ≤ M)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ut t x + (-(∑ i, ∑ j, a t x i j *
        iteratedFDeriv ℝ 2 (u t) x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) +
        (∑ i, b t x i * fderiv ℝ (u t) x (EuclideanSpace.single i 1)) +
        c t x * u t x) ≤ 0) :
    ((∀ t ∈ Ioc 0 T, ∀ x ∈ U, c t x = 0) →
      ∃ p ∈ parabolicBoundary U T,
        IsMaxOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
          (Icc 0 T ×ˢ closure U) p) ∧
    ((∀ t ∈ Ioc 0 T, ∀ x ∈ U, 0 ≤ c t x) →
      ∀ p ∈ Icc 0 T ×ˢ closure U, ∃ q ∈ parabolicBoundary U T,
        u p.1 p.2 ≤ max (u q.1 q.2) 0)

end WantedExt.Analysis.UniformlyParabolicMaximumPrincipleWanted
