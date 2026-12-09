/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Order.Filter.Extr

/-! # Critical interaction for convexity of the regular solution -/

open Set Filter
open scoped Topology

namespace WantedExt.Chemistry

open Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation

/-- **The regular-solution free energy is convex exactly when $\Omega\le 2k_BT$.**

On $0<x<1$, $g'(x)=\mu(x)$ and $g''(x)=-2\Omega+k_BT/[x(1-x)]$. For `k_B > 0`, `T > 0`
and real `Ω`, the curvature of the per-site free energy on `(0,1)` attains its minimum
`4 k_B T - 2 Ω` at half filling. The threshold `Ω ≤ 2 k_B T` is equivalent to convexity
on `[0,1]`, strict increase of the chemical potential on `(0,1)`, and strict decrease of
the homogeneous-branch voltage `V₀ - μ/e` on `(0,1)`, with positive charge magnitude `e`
and arbitrary reference voltage `V₀`. At and below threshold the free energy is strictly
convex; at equality its interior curvature vanishes exactly at half filling. Above threshold,
curvature is negative near half filling, the free energy is not convex on `[0,1]`, and the
chemical potential is not monotone in either direction on `(0,1)`. Here local instability to
composition fluctuations means this negative-curvature criterion. For `Ω > 0`, the threshold is
`T ≥ T_c = Ω/(2 k_B)`. Free energy uses the model's endpoint convention `0 log 0 = 0`;
chemical-potential and curvature claims concern only interior fillings.

Source: M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare (2014),
Lecture 11, §§1.2 and 1.4, Eqs. (1)–(4) and (8),
https://ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/.

Source: M. Z. Bazant, *Theory of Chemical Kinetics and Charge Transfer Based on Nonequilibrium
Thermodynamics*, Acc. Chem. Res. 46 (2013), 1144–1160, discussion after Eq. (60) in
https://arxiv.org/abs/1208.1587v5, https://doi.org/10.1021/ar300145c. -/
public theorem_wanted regularSolution_convexity_threshold (Ω k_B T V₀ e : ℝ)
    (hk : 0 < k_B) (hT : 0 < T) (he : 0 < e) :
    let g : ℝ → ℝ := freeEnergy Ω k_B T
    let μ : ℝ → ℝ := chemPot Ω k_B T
    let V : ℝ → ℝ := fun x ↦ V₀ - μ x / e
    (∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g (μ x) x ∧
      deriv (deriv g) x = -2 * Ω + k_B * T / (x * (1 - x))) ∧
    ((1 / 2 : ℝ) ∈ Ioo 0 1 ∧
      deriv (deriv g) (1 / 2) = 4 * k_B * T - 2 * Ω ∧
      IsMinOn (deriv (deriv g)) (Ioo 0 1) (1 / 2)) ∧
    (Ω ≤ 2 * k_B * T ↔ ConvexOn ℝ (Icc 0 1) g) ∧
    (Ω ≤ 2 * k_B * T ↔ StrictMonoOn μ (Ioo 0 1)) ∧
    (Ω ≤ 2 * k_B * T ↔ StrictAntiOn V (Ioo 0 1)) ∧
    (Ω ≤ 2 * k_B * T → StrictConvexOn ℝ (Icc 0 1) g) ∧
    (Ω = 2 * k_B * T →
      ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv g) x = 0 ↔ x = 1 / 2) ∧
    (2 * k_B * T < Ω →
      (∀ᶠ x : ℝ in 𝓝 (1 / 2), x ∈ Ioo 0 1 ∧ deriv (deriv g) x < 0) ∧
      ¬ ConvexOn ℝ (Icc 0 1) g ∧
      (¬ MonotoneOn μ (Ioo 0 1) ∧ ¬ AntitoneOn μ (Ioo 0 1))) ∧
    (0 < Ω → (Ω ≤ 2 * k_B * T ↔ Ω / (2 * k_B) ≤ T))

end WantedExt.Chemistry
