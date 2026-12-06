/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Selection
public import Domains.Biology.PopulationGenetics.Linkage
public import Mathlib.Topology.Algebra.GroupWithZero

/-! # Growth of a rare inversion at a continent–island equilibrium -/

@[expose] public section

namespace WantedExt.Biology.InversionGrowthWanted

open MathlibExt.Biology.PopulationGenetics.Selection
open MathlibExt.Biology.PopulationGenetics.Linkage
open Filter Topology
open scoped BigOperators

/-- Migration replaces a fraction `m` of standard chromosomes by `ab` migrants. -/
def migrate (m : ℝ) (x : Bool × Bool → ℝ) (g : Bool × Bool) : ℝ :=
  (1 - m) * x g + if g = (false, false) then m else 0

/-- Multiplicative haploid viabilities, with `true` denoting each locally adapted allele. -/
def viability (sA sB : ℝ) (g : Bool × Bool) : ℝ :=
  (if g.1 then 1 + sA else 1) * (if g.2 then 1 + sB else 1)

/-- One-generation multiplier of an inversion carrying `AB`, absent from migrants, with
viability `w (true, true)`, no additional fitness effect or drive, and intact transmission
without recombination. For standard frequencies `x ≥ 0` and inversion frequency `u ≥ 0`
with `(∑ g, x g) + u = 1`, migration leaves `(1 - m) * u` inversion chromosomes; selection
normalizes by the total mean fitness in the denominator. -/
noncomputable def inversionMultiplier (m : ℝ) (w x : Bool × Bool → ℝ) (u : ℝ) : ℝ :=
  (1 - m) * w (true, true) /
    (meanFitness (migrate m x) w + (1 - m) * w (true, true) * u)

/-- The inversion frequency after migration, haploid selection, and intact transmission. -/
noncomputable def inversionStep (m : ℝ) (w x : Bool × Bool → ℝ) (u : ℝ) : ℝ :=
  inversionMultiplier m w x u * u

/-- At a resident equilibrium of migration, haploid selection with positive multiplicative
advantages, and random mating with recombination, assume the `AB` frequency is positive.
An inversion capturing `AB`, with its viability and no other fitness or transmission effects,
absent from migrants and completely suppressing recombination with standard chromosomes,
has rare growth factor `λ = (1 - m) * w_AB / w̄`. This is the multiplier at frequency zero
and the limit of the multiplier's real extension as the inversion frequency tends to zero.
The selected `AB` frequency is `λ * x_AB`; thus `λ > 1` when recombination decreases `AB`,
and `λ = 1` when `r = 0`.

Source: M. Kirkpatrick and N. Barton, "Chromosome inversions, local adaptation and speciation",
Genetics 173 (2006), 419–434, https://doi.org/10.1534/genetics.105.047985,
p. 420, Figure 1; p. 421, first equality of (1) and extension (2); p. 422, "Effects of linkage". -/
public theorem_wanted inversionMultiplier_at_equilibrium
    (m sA sB r : ℝ) (x : Bool × Bool → ℝ)
    (hx_nonneg : ∀ g, 0 ≤ x g) (hx_sum : ∑ g, x g = 1)
    (hm_nonneg : 0 ≤ m) (hm_lt_one : m < 1)
    (hsA : 0 < sA) (hsB : 0 < sB)
    (hr_nonneg : 0 ≤ r) (hr_le_half : r ≤ 1 / 2)
    (heq : recombine r (select (migrate m x) (viability sA sB)) = x)
    (hAB : 0 < x (true, true)) :
    let w := viability sA sB
    let z := migrate m x
    let y := select z w
    let lam := (1 - m) * w (true, true) / meanFitness z w
    inversionMultiplier m w x 0 = lam ∧
      Tendsto (fun u : ℝ => inversionMultiplier m w x u) (𝓝 0) (𝓝 lam) ∧
      y (true, true) = lam * x (true, true) ∧
      (x (true, true) < y (true, true) → 1 < lam) ∧
      (r = 0 → lam = 1)

end WantedExt.Biology.InversionGrowthWanted
