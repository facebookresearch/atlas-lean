/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.GatedOrthantInvariance

@[expose] public section

namespace WantedExt.Biology.GatedUniversalDifferentialEquationsWanted

open Set Filter MathlibExt.Analysis.ODE
open scoped Topology NNReal

/-- **Non-negativity of gated universal differential equations.** For finitely many real
coordinates, if the mechanistic field points inward on every face of the non-negative orthant,
and the Lipschitz gate tends coordinatewise to zero at the corresponding coordinate boundary,
then every initially non-negative solution of the gated equation remains non-negative at all
later times in its interval of existence, for every Lipschitz learned map.

The interval is represented by an order-connected set, and the spatial Lipschitz constant of
the mechanistic field is uniform on each compact time subinterval. The gate limit is taken
with the other coordinates fixed. Network parameters are fixed but arbitrary in `U`; no
existence beyond the supplied solution's interval is asserted.

Source: Maren Philipps, Antonia Körner, Jakob Vanhoefer, Dilan Pathirana and Jan Hasenauer,
"Non-Negative Universal Differential Equations With Applications in Systems Biology",
IFAC-PapersOnLine 58(23) (2024), 25–30, Theorem 1 and Section 3.3.
https://doi.org/10.1016/j.ifacol.2024.10.005 (arXiv:2406.14246). -/
theorem_wanted gatedField_preserves_nonnegative
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → (ι → ℝ) → ι → ℝ} {N U : (ι → ℝ) → ι → ℝ}
    {I : Set ℝ} (hI : OrdConnected I)
    (hf : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∃ L, ∀ t ∈ Icc a b, LipschitzWith L (f t))
    (hin : ∀ t ∈ I, ∀ y : ι → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → 0 ≤ f t y i)
    {G H : ℝ≥0} (hN : LipschitzWith G N) (hU : LipschitzWith H U)
    (hlim : ∀ (y : ι → ℝ) (i : ι),
      Tendsto (fun r => N (Function.update y i r) i) (𝓝[≠] 0) (𝓝 0))
    {x : ℝ → ι → ℝ}
    (hx : ∀ t ∈ I, HasDerivWithinAt x (gatedField f N U t (x t)) I t)
    {a : ℝ} (ha : a ∈ I) (h₀ : ∀ i, 0 ≤ x a i) :
    ∀ b ∈ I, a ≤ b → ∀ i, 0 ≤ x b i

end WantedExt.Biology.GatedUniversalDifferentialEquationsWanted
