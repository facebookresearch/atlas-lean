/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

@[expose] public section

namespace WantedExt.Biology.NucleatedPolymerizationMomentsWanted

/-- Filament number concentration, interpreted when `f t` is summable. -/
noncomputable def numberConcentration (f : ℝ → ℤ → ℝ) (t : ℝ) : ℝ :=
  ∑' j : ℤ, f t j

/-- Filament mass concentration, interpreted when the mass-weighted family is summable. -/
noncomputable def massConcentration (f : ℝ → ℤ → ℝ) (t : ℝ) : ℝ :=
  ∑' j : ℤ, (j : ℝ) * f t j

/-- Free monomer concentration from conservation of the total polymerizable monomer units. -/
noncomputable def freeMonomerConcentration (mTot : ℝ) (f : ℝ → ℤ → ℝ) (t : ℝ) : ℝ :=
  mTot - massConcentration f t

/-- **Cohen et al., principal moment equations for nucleated polymerization with secondary
pathways.** Specify the reduced-model predicate on filament concentration trajectories over
`timeDomain`. Lengths and nucleus sizes are integers, with `2 ≤ n_c ≤ n_2`; all rates and
concentrations are nonnegative, subcritical filaments vanish, and number and mass sums converge
at every evaluated time. The ordering `n_c ≤ n_2` is a restriction of this definition; the source
allows the secondary nucleus size to differ from the critical size without this ordering.

With `P = numberConcentration f`, `M = massConcentration f`, and
`m = freeMonomerConcentration mTot f`, the predicate requires both displayed moment ODEs.
Their right-hand sides depend only on `P`, `M`, and the constant parameters after substituting
`m = mTot - M`. The integer powers agree with nonnegative natural powers on this nucleus domain.
`HasDerivAt` includes differentiability of both moments at each evaluated time.

This is the reduced model obtained by neglecting the critical-size depolymerization contribution
proportional to `kOff * f t n_c` against primary and secondary seed creation. It does not claim
that the exact moments of a solution of the master equation satisfy this pair, and does not
assert existence or uniqueness of trajectories.

Source: S. I. A. Cohen et al., "Nucleated polymerization with secondary pathways. I. Time evolution
of the principal moments", The Journal of Chemical Physics 135 (2011), 065105,
https://doi.org/10.1063/1.3608916. Authors' accepted manuscript:
https://pmc.ncbi.nlm.nih.gov/articles/PMC5017532/, Introduction after Eq. (1), Eqs. (2)–(7),
the text after Eqs. (3) and (6), and Section IV A. -/
def_wanted reduced_moment_model (timeDomain : Set ℝ) (n_c n_2 : ℤ)
    (kPlus kOff kMinus kSecondary kPrimary mTot : ℝ) :
    { model : (ℝ → ℤ → ℝ) → Prop //
      ∀ f : ℝ → ℤ → ℝ, model f ↔
        2 ≤ n_c ∧ n_c ≤ n_2 ∧
        0 ≤ kPlus ∧ 0 ≤ kOff ∧ 0 ≤ kMinus ∧
        0 ≤ kSecondary ∧ 0 ≤ kPrimary ∧ 0 ≤ mTot ∧
        ∀ t ∈ timeDomain,
          (∀ j : ℤ, 0 ≤ f t j) ∧
          (∀ j : ℤ, j < n_c → f t j = 0) ∧
          Summable (f t) ∧ Summable (fun j : ℤ => (j : ℝ) * f t j) ∧
          0 ≤ numberConcentration f t ∧ 0 ≤ massConcentration f t ∧
          0 ≤ freeMonomerConcentration mTot f t ∧
          HasDerivAt (numberConcentration f)
            (kMinus * (massConcentration f t - (2 * (n_c : ℝ) - 1) *
                numberConcentration f t) +
              kSecondary * freeMonomerConcentration mTot f t ^ n_2 *
                massConcentration f t +
              kPrimary * freeMonomerConcentration mTot f t ^ n_c) t ∧
          HasDerivAt (massConcentration f)
            (2 * (freeMonomerConcentration mTot f t * kPlus - kOff -
                kMinus * ((n_c : ℝ) * ((n_c : ℝ) - 1) / 2)) *
                numberConcentration f t +
              (n_2 : ℝ) * kSecondary * freeMonomerConcentration mTot f t ^ n_2 *
                massConcentration f t +
              (n_c : ℝ) * kPrimary * freeMonomerConcentration mTot f t ^ n_c) t }

end WantedExt.Biology.NucleatedPolymerizationMomentsWanted
