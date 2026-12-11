/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Storage-indication function of a level pool

On `[h₀, h₁]` with `h₀ < h₁`, where both `S` and `O` are continuous, `S` is
strictly increasing with `S h₀ = 0`, `O` is nondecreasing with `O h₀ = 0`, and
`Δt > 0`, the storage-indication function `N h = S h / Δt + O h / 2` maps the
stage interval onto its working range `[0, S h₁ / Δt + O h₁ / 2]`.

## Main results

* `MathlibExt.EarthScience.storage_indication_function`: the working-range equality above.

Sources: USDA NRCS, *National Engineering Handbook*, Part 630 Hydrology, Chapter 17
“Flood Routing” (210–VI–NEH, Amendment 69, April 2014), §630.1702(a)–(b), pp. 17–5–17–6,
§630.1702(e)–(f), pp. 17–9–17–10, Equation 17–3 and Table 17–2; Example 17–1,
Table 17–5, p. 17–15; Example 17–2, step 3, p. 17–22:
https://directives.nrcs.usda.gov/sites/default/files2/1720461124/Chapter%2017%20-%20Flood%20Routing.pdf.
FHWA, *Urban Drainage Design Manual*, HEC-22, 3rd edition, FHWA-NHI-10-009
(September 2009, revised August 2013), §8.5, Step 3, p. 8-40:
https://www.fhwa.dot.gov/engineering/hydraulics/Pubs/10009/10009.Pdf.
-/

namespace MathlibExt.EarthScience

/-- A level pool has a horizontal water surface, so storage `S` and outflow `O` are
read at the same stage `h`. On `[h₀, h₁]`, where `h₀ < h₁`, both functions are continuous,
`S` is strictly increasing with `S h₀ = 0`, and `O` is nondecreasing with `O h₀ = 0`.
For a routing interval `Δt > 0`, the storage-indication function is
`N h = S h / Δt + O h / 2`, and its working range is exactly
`[0, S h₁ / Δt + O h₁ / 2]`.

Real values encode one consistent choice of units: `S` is a volume, `Δt` is a time,
and `O` and `N` are discharges (volume per unit time). These unit conventions are
interpretations of the numerical values, rather than dimensional types. Storage is
counted above `h₀`; permanent-pool storage below `h₀` is excluded. Nondecreasing outflow
allows constant portions, including zero below the lowest outlet. The scalar `h` can
be any pool-state parameter satisfying these assumptions. In particular, taking
`h₀ = 0` and `O = id` gives an outflow-indexed storage–outflow working table whenever
storage is continuous and strictly increasing as a function of outflow, with zero
storage at the lower endpoint.

Sources: USDA NRCS, *National Engineering Handbook*, Part 630 Hydrology, Chapter 17
“Flood Routing” (210–VI–NEH, Amendment 69, April 2014), §630.1702(a)–(b), pp. 17–5–17–6,
§630.1702(e)–(f), pp. 17–9–17–10, Equation 17–3 and Table 17–2; Example 17–1,
Table 17–5, p. 17–15; Example 17–2, step 3, p. 17–22:
https://directives.nrcs.usda.gov/sites/default/files2/1720461124/Chapter%2017%20-%20Flood%20Routing.pdf.
FHWA, *Urban Drainage Design Manual*, HEC-22, 3rd edition, FHWA-NHI-10-009
(September 2009, revised August 2013), §8.5, Step 3, p. 8-40:
https://www.fhwa.dot.gov/engineering/hydraulics/Pubs/10009/10009.Pdf. -/
public theorem storage_indication_function
    (h₀ h₁ : ℝ) (hh : h₀ < h₁) (S O : ℝ → ℝ)
    (hScont : ContinuousOn S (Set.Icc h₀ h₁))
    (hSmono : StrictMonoOn S (Set.Icc h₀ h₁)) (hSzero : S h₀ = 0)
    (hOcont : ContinuousOn O (Set.Icc h₀ h₁))
    (hOmono : MonotoneOn O (Set.Icc h₀ h₁)) (hOzero : O h₀ = 0)
    (Δt : ℝ) (hΔt : 0 < Δt) :
    let N : ℝ → ℝ := fun h => S h / Δt + O h / 2
    N '' Set.Icc h₀ h₁ = Set.Icc 0 (S h₁ / Δt + O h₁ / 2) := by
  have hNcont : ContinuousOn (fun h => S h / Δt + O h / 2) (Set.Icc h₀ h₁) :=
    (hScont.div_const Δt).add (hOcont.div_const 2)
  have hNmono : MonotoneOn (fun h => S h / Δt + O h / 2) (Set.Icc h₀ h₁) := by
    apply StrictMonoOn.monotoneOn
    intro x hx y hy hxy
    exact add_lt_add_of_lt_of_le
      (div_lt_div_of_pos_right (hSmono hx hy hxy) hΔt)
      (div_le_div_of_nonneg_right (hOmono hx hy (le_of_lt hxy)) zero_le_two)
  have hN0 : (fun h => S h / Δt + O h / 2) h₀ = 0 := by simp [hSzero, hOzero]
  have h := hNcont.image_Icc_of_monotoneOn (le_of_lt hh) hNmono
  simpa [hN0] using h

end MathlibExt.EarthScience
