/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.WithinHostCoalescentDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory
open Domains.Biology.Epidemiology.WithinHostCoalescentDensity

namespace WantedExt.Biology.WithinHostCoalescentDensityWanted

/-- **Within-host coalescent density of a coloured genealogy** (Didelot, Gardy and Colijn,
2014, Equation (3)). For a fully observed transmission tree `T` on `n` hosts and `N_e, g > 0`,
probability measures `P i` on the attachment coordinates of each host `i` such that each `P i`
is `hostReference T i` with density `hostDensity T (N_e * g) i`, and the product of the `P i`
is `genealogyReference T` with density `genealogyDensity T (N_e * g)`. Both densities vanish
off admissible coordinates (`Admissible`). `hostDensity` uses the rescaled pair survival
`pairSurvival`, defined from the two-lineage holding time of `KingmanTimes.ofPi 2`; the
explicit density is
`p(G | T, N_e g) = ∏ i, ∏ j=2,…,n_i, (N_e g)⁻¹ exp(-A_j/(N_e g)) / (1 - exp(-B_j/(N_e g)))`,
where `n_i = (T.children i).length + 1`, attachment coordinate `j` denotes source leaf
`j + 2`, and `A_j` and `B_j` are the available branch lengths of the partial genealogy to the
attachment age and to the infection age of host `i`. The reference measures are counting
measure on attachment edges times Lebesgue measure on attachment ages.

Source: X. Didelot, J. Gardy and C. Colijn, "Bayesian inference of infectious disease transmission
from whole-genome sequence data", Molecular Biology and Evolution 31(7) (2014), 1869–1879,
Materials and Methods, "Model for the Genealogical Process within Hosts" and "Bayesian
Decomposition", Equations (2)–(3), https://doi.org/10.1093/molbev/msu121. -/
def_wanted colouredGenealogyLaw {n : ℕ} (T : TransmissionTree n) (N_e g : ℝ)
    (hN_e : 0 < N_e) (hg : 0 < g) :
    {P : (i : Fin n) → ProbabilityMeasure (HostGenealogy T i) //
      (∀ i, (P i : Measure (HostGenealogy T i)) =
        (hostReference T i).withDensity (hostDensity T (N_e * g) i)) ∧
      Measure.pi (fun i => (P i : Measure (HostGenealogy T i))) =
        (genealogyReference T).withDensity (genealogyDensity T (N_e * g))}

end WantedExt.Biology.WithinHostCoalescentDensityWanted
