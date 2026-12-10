/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Analysis.ScalarConservationLawWanted

open MeasureTheory Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

@[expose] public section

namespace MathlibExt.Analysis.RankineHugoniotWanted

/-- **Rankine–Hugoniot characterization across a smooth shock curve.** Let `f` be a scalar
`C¹` flux, `T > 0`, and `γ` be `C¹` on `[0, T]`. Identify the spatial coordinate of `E 1`
with its coordinate `0`, and the scalar flux with `s ↦ EuclideanSpace.single 0 (f s)`.
Suppose `u ∈ L^∞(ℝ × (0, T))` has separate representatives `uMinus` and `uPlus` that are
`C¹` on the closed sides `0 ≤ t ≤ T, x ≤ γ(t)` and `0 ≤ t ≤ T, x ≥ γ(t)`, respectively.
They agree with `u` on their strict sides for `0 ≤ t < T`, including at time zero;
thus the essentially bounded data `u₀(x) = u(x, 0)` are the initial trace away from the
single point `x = γ(0)`. No compatibility of the two representatives on the shock is assumed.
The one-sided shock traces are `u₋(t) = uMinus(γ(t), t)` and
`u₊(t) = uPlus(γ(t), t)`.

Then `u` is an integral weak solution with data `u₀` if and only if
`u_t + (f(u))_x = 0` at every point with `0 < t < T` and `x ≠ γ(t)`, and
`γ'(t) * (u₊(t) - u₋(t)) = f(u₊(t)) - f(u₋(t))` for every `0 < t < T`.
The multiplicative jump identity includes the case of equal traces.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
Section 3.4.1, pp. 139–141, https://doi.org/10.1090/gsm/019;
P. D. Lax, *Hyperbolic systems of conservation laws II*,
Comm. Pure Appl. Math. 10 (1957), 537–566, Section 2, pp. 542–544,
https://doi.org/10.1002/cpa.3160100406. -/
theorem_wanted integral_weak_solution_iff_rankine_hugoniot
    {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T))
    {u uMinus uPlus : E 1 → ℝ → ℝ}
    (hu : MemLp (Function.uncurry u) ∞ (volume.prod (volume.restrict (Ioo 0 T))))
    (hu₀ : MemLp (fun x => u x 0) ∞ volume)
    (hMinus : ContDiffOn ℝ 1 (Function.uncurry uMinus)
      {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ p.1 0 ≤ γ p.2})
    (hPlus : ContDiffOn ℝ 1 (Function.uncurry uPlus)
      {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ γ p.2 ≤ p.1 0})
    (hMinus_eq : ∀ (x : E 1) (t : ℝ), t ∈ Ico 0 T → x 0 < γ t →
      u x t = uMinus x t)
    (hPlus_eq : ∀ (x : E 1) (t : ℝ), t ∈ Ico 0 T → γ t < x 0 →
      u x t = uPlus x t) :
    MathlibExt.Analysis.ScalarConservationLawWanted.IsIntegralWeakSolution T
        (fun s => EuclideanSpace.single 0 (f s)) (fun x => u x 0) u ↔
      (∀ (x : E 1) (t : ℝ), t ∈ Ioo 0 T → x 0 ≠ γ t →
        deriv (fun s => u x s) t + partialDeriv 0 (fun y => f (u y t)) x = 0) ∧
      (∀ t ∈ Ioo 0 T,
        deriv γ t * (uPlus (EuclideanSpace.single 0 (γ t)) t -
          uMinus (EuclideanSpace.single 0 (γ t)) t) =
        f (uPlus (EuclideanSpace.single 0 (γ t)) t) -
          f (uMinus (EuclideanSpace.single 0 (γ t)) t))

end MathlibExt.Analysis.RankineHugoniotWanted
