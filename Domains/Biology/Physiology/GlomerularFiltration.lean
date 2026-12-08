/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Glomerular filtration rate and filtration fraction

Along an idealized glomerular capillary parametrized by `x ∈ [0, 1]`, the single-nephron
glomerular filtration rate is the drop in axial plasma flow from the afferent to the efferent
end, and the filtration fraction is its share of the entering flow.

Source: W. M. Deen, C. R. Robertson, and B. M. Brenner, "A model of glomerular ultrafiltration in
the rat", American Journal of Physiology 223(5) (1972), 1178–1183,
https://doi.org/10.1152/ajplegacy.1972.223.5.1178.
-/

@[expose] public section

namespace Domains.Biology.Physiology.GlomerularFiltration

/-- **Single-nephron glomerular filtration rate.** The drop in axial plasma flow `Qp`
from the afferent (`x = 0`) to the efferent (`x = 1`) end of the capillary,
`SNGFR = Qp 0 - Qp 1`. -/
noncomputable def sngfr (Qp : ℝ → ℝ) : ℝ :=
  Qp 0 - Qp 1

/-- **Filtration fraction.** The share of the entering plasma flow that is filtered,
`FF = SNGFR / Qp 0`, with division by zero giving `0`. -/
noncomputable def filtrationFraction (Qp : ℝ → ℝ) : ℝ :=
  sngfr Qp / Qp 0

end Domains.Biology.Physiology.GlomerularFiltration
