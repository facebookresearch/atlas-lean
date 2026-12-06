/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.LotkaCharacteristicRoot

/-!
# Shape of the Lotka characteristic function

For a net maternity function `φ`, the characteristic function `charFun φ` is continuous and
strictly decreasing on `ℝ`, tends to `∞` at `-∞` and to `0` at `∞`. This module proves
`charFun_shape`.

## References

* J. H. Jones, "Population growth in continuous time", Stanford Spring Workshop in Formal
  Demography, 5 May 2008, "Analyzing the characteristic equation", slides 12–14,
  eqs. (8)–(9).
-/

@[expose] public section

namespace Domains.Biology.Ecology.LotkaCharacteristicEquationCharFunShape

open MeasureTheory Filter Topology Real
open Domains.Biology.Ecology.LotkaCharacteristicRoot (IsNetMaternity charFun continuous_charFun
  charFun_strictAnti tendsto_charFun_atBot tendsto_charFun_atTop)

/-- **Shape of the characteristic function** (Jones 2008). Assuming `IsNetMaternity φ`
(measurable, nonnegative, vanishing on negative ages and beyond some age `β`, not almost
everywhere zero, with `a ↦ e^{-sa} φ(a)` integrable for every `s : ℝ`), `charFun φ` is
continuous and strictly decreasing on `ℝ`, with `charFun φ s → ∞` as `s → -∞` and
`charFun φ s → 0` as `s → ∞`.

Source: Jones, "Population growth in continuous time" (2008), slides 12–14, eqs. (8)–(9). -/
theorem charFun_shape {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
    Continuous (charFun φ) ∧ StrictAnti (charFun φ) ∧
      Tendsto (charFun φ) atBot atTop ∧ Tendsto (charFun φ) atTop (𝓝 0) := by
  exact ⟨continuous_charFun hφ, charFun_strictAnti hφ, tendsto_charFun_atBot hφ,
    tendsto_charFun_atTop hφ⟩

end Domains.Biology.Ecology.LotkaCharacteristicEquationCharFunShape
