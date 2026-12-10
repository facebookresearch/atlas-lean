/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace WantedExt.Biology.ContinuousTimeIntrogressedAncestryWanted

open Filter Topology

/-- Continuous-time loss of neutral introgressed ancestry linked to a deleterious allele.
The recombination rate per base pair is `r`, the locus separation is `L`, and the selection
rate is `s > 0`. The normalized linked and escaped classes start at `1` and `0`.
On nonnegative real time, linked ancestry is lost at rate `r * L + s`, and recombination
transfers it to the escaped class at rate `r * L`, with no subsequent loss there.
Derivatives are taken within nonnegative time, including the right derivative at admixture.
The initial neutral-allele frequency `p` and the pre-admixture deleterious-allele frequencies
`fN` in the donor and `fH` in the recipient lie in `[0, 1]`.

For a fixed donor and absent recipient deleterious allele, total ancestry has the
survival-plus-recombination integral representation, its closed form, and its long-time
limit. For segregating backgrounds, the paragraph following Equation 2 is modelled by
independent trajectories: an unaffected component `u` starts at `1 - fN + fH` and has
zero derivative; a linked signed excess `linkedSeg` starts at `fN - fH` and follows the
same loss rate; its escaped component `escapedSeg` starts at `0` and receives recombination
at rate `r * L`, with no subsequent loss. The excess is signed because no ordering of
`fN` and `fH` is assumed. Segregating ancestry is `p` times the sum of these three
components; the stated frequency formula follows from their initial values and dynamics.

Source: K. Harris and R. Nielsen, "The genetic cost of Neanderthal introgression",
Genetics 203 (2016), 881–891, Equations 1–2 and the following paragraph,
https://doi.org/10.1534/genetics.116.186890. -/
public theorem_wanted continuous_time_introgressed_ancestry
    (p r L s fN fH : ℝ) (hp : p ∈ Set.Icc 0 1) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hs : 0 < s) (hfN : fN ∈ Set.Icc 0 1) (hfH : fH ∈ Set.Icc 0 1)
    (linked escaped : ℝ → ℝ) (hInitial : linked 0 = 1 ∧ escaped 0 = 0)
    (hDynamics : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt linked (-(r * L + s) * linked t) (Set.Ici 0) t ∧
      HasDerivWithinAt escaped (r * L * linked t) (Set.Ici 0) t)
    (u linkedSeg escapedSeg : ℝ → ℝ)
    (hSegInitial : u 0 = 1 - fN + fH ∧ linkedSeg 0 = fN - fH ∧ escapedSeg 0 = 0)
    (hSegDynamics : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt u 0 (Set.Ici 0) t ∧
      HasDerivWithinAt linkedSeg (-(r * L + s) * linkedSeg t) (Set.Ici 0) t ∧
      HasDerivWithinAt escapedSeg (r * L * linkedSeg t) (Set.Ici 0) t) :
    let f := fun T : ℝ => p * (linked T + escaped T)
    let fSeg := fun T : ℝ => p * (u T + linkedSeg T + escapedSeg T)
    f 0 = p ∧
    (∀ T : ℝ, 0 ≤ T →
      f T = p * (Real.exp (-r * L * T) * Real.exp (-s * T) +
        ∫ t in (0 : ℝ)..T, r * L * Real.exp (-r * L * t) * Real.exp (-s * t)) ∧
      f T = p * ((r * L + s * Real.exp (-T * (r * L + s))) / (r * L + s))) ∧
    Tendsto f atTop (𝓝 (p * (r * L / (r * L + s)))) ∧
    (∀ T : ℝ, 0 ≤ T →
      fSeg T = p * (1 - fN + fH +
        (fN - fH) * ((r * L + s * Real.exp (-T * (r * L + s))) / (r * L + s))))

end WantedExt.Biology.ContinuousTimeIntrogressedAncestryWanted
