/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.NeumannCylinder
public import MathlibExt.Analysis.UniformlyParabolicMaximumPrinciple

@[expose] public section

open Set

namespace MathlibExt.Analysis.UniformlyParabolicMaximumPrinciple

def topInclusiveCylinder {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  {p | (p.2, p.1) ∈ MathlibExt.Analysis.PDE.NeumannCylinder.cylinder U T} ∪
    ({T} ×ˢ U)

/-- **Strong maximum principle for uniformly parabolic operators.** Let `U ⊆ ℝⁿ` be bounded,
connected and open, and let `T > 0`. Use time-first coordinates: `U_T = (0, T] × U`, obtained
from `NeumannCylinder.cylinder U T` by exchanging coordinates and adjoining the terminal slice,
and the closed cylinder is `[0, T] × closure U`.
Let `Lu = -∑ᵢⱼ aⁱʲ u_{xᵢxⱼ} + ∑ᵢ bⁱ u_{xᵢ} + c u`, with symmetric uniformly elliptic `a`
and continuous bounded coefficients on `U_T`. Suppose `u ∈ C^{2,1}(U_T) ∩ C(closure U_T)` and
`u_t + Lu ≤ 0` there. Here `C^{2,1}` means that spatial slices are `C²` and the spatial first
and second derivatives and the left time derivative `ut` are jointly continuous on `U_T`;
time differentiation is from the left, including at `T`.
If `u` attains its global maximum `M = u t₀ x₀` over the closed cylinder at `x₀ ∈ U` and
`0 < t₀ ≤ T`, then `u t x = M` for all `x ∈ U` and `0 < t ≤ t₀`, provided either `c ≡ 0`
(with no restriction on the sign of `M`) or `c ≥ 0` and `M ≥ 0`.

Sources: L. Nirenberg, “A strong maximum principle for parabolic equations”,
*Comm. Pure Appl. Math.* 6 (1953), Theorems 1 and 2, pp. 167–177,
https://doi.org/10.1002/cpa.3160060202; L. C. Evans, *Partial Differential Equations*,
2nd ed., AMS, 2010, §7.1.4, Theorems 11 and 12, pp. 394–397,
https://doi.org/10.1090/gsm/019. -/
theorem_wanted strong_maximum_principle
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) (hUb : Bornology.IsBounded U) (hU : IsOpen U)
    (hconnected : IsConnected U)
    {u ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
      (Icc 0 T ×ˢ closure U))
    (hx : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (ht : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      HasDerivWithinAt (fun s => u s x) (ut t x) (Iic t) t)
    (hDx_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => fderiv ℝ (u p.1) p.2)
      (topInclusiveCylinder U T))
    (hDxx_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => iteratedFDeriv ℝ 2 (u p.1) p.2)
      (topInclusiveCylinder U T))
    (hut_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => ut p.1 p.2)
      (topInclusiveCylinder U T))
    (hsymm : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, (a t x).IsSymm)
    (hell : ∃ θ > 0, ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a t x i j * ξ i * ξ j)
    (ha_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => a p.1 p.2 i j)
      (topInclusiveCylinder U T))
    (hb_cont : ∀ i, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => b p.1 p.2 i)
      (topInclusiveCylinder U T))
    (hc_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => c p.1 p.2)
      (topInclusiveCylinder U T))
    (ha_bdd : ∃ A, ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ∀ i j, |a t x i j| ≤ A)
    (hb_bdd : ∃ B, ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ∀ i, |b t x i| ≤ B)
    (hc_bdd : ∃ C, ∀ t ∈ Ioc 0 T, ∀ x ∈ U, |c t x| ≤ C)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ut t x + (-(∑ i, ∑ j, a t x i j *
        iteratedFDeriv ℝ 2 (u t) x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) +
        (∑ i, b t x i * fderiv ℝ (u t) x (EuclideanSpace.single i 1)) +
        c t x * u t x) ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hx₀ : x₀ ∈ U) (ht₀ : t₀ ∈ Ioc 0 T)
    (hmax : IsMaxOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
      (Icc 0 T ×ˢ closure U) (t₀, x₀))
    (hzero_or_nonneg : (∀ t ∈ Ioc 0 T, ∀ x ∈ U, c t x = 0) ∨
      ((∀ t ∈ Ioc 0 T, ∀ x ∈ U, 0 ≤ c t x) ∧ 0 ≤ u t₀ x₀)) :
    ∀ t ∈ Ioc 0 t₀, ∀ x ∈ U, u t x = u t₀ x₀

end MathlibExt.Analysis.UniformlyParabolicMaximumPrinciple
