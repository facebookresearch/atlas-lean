/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace WantedExt.Biology.RadiationModelWanted

open scoped BigOperators

open Classical in
/-- Population within the destination's distance of the origin, excluding both locations. -/
noncomputable def interveningPopulation {ι : Type*} [Fintype ι]
    (population : ι → ℝ) (distance : ι → ι → ℝ) (i j : ι) : ℝ :=
  ∑ k ∈ Finset.univ.filter
    (fun k => k ≠ i ∧ k ≠ j ∧ distance i k ≤ distance i j), population k

/-- Radiation-model commuting flux from `i` to a distinct destination `j`, with destination
population `n_j = population j`. -/
noncomputable def flux {ι : Type*} [Fintype ι]
    (population commuters : ι → ℝ) (distance : ι → ι → ℝ) (i j : ι) : ℝ :=
  let s := interveningPopulation population distance i j
  commuters i * (population i * population j /
    ((population i + s) * (population i + population j + s)))

/-- **Radiation model of commuting fluxes.** In a finite system of positive populations,
with nonnegative commuter counts and distances, the radiation weight is a difference of
two fractions. A complete enumeration of destinations in strictly increasing distance order
has intervening populations given by prefix sums, starting at zero and increasing by the
preceding destination's population. Every prefix flux sum telescopes; total outflow is
`T_i * (1 - m_i / (m_i + ∑ j ≠ i, m_j)) = T_i * (1 - m_i / M)`, where `M` includes
the origin. The absolute shortfall is `T_i * m_i / M`; strict shortfall and the relative
shortfall `m_i / M` require `T_i > 0`. Preserving the distance order, including ties,
preserves intervening populations and fluxes when populations and commuter counts are fixed.
Distances are represented by a nonnegative array; no metric axioms are needed. Closed balls
are used, with the destination excluded, so the boundary choice does not affect the
strictly ordered case.

Sources: M. Tizzoni, P. Bajardi, A. Decuyper, et al., "On the use of human mobility proxies
for modeling epidemics", PLoS Computational Biology 10(7) (2014) e1003716, Materials and
Methods, radiation model Eq. (1), doi:10.1371/journal.pcbi.1003716; F. Simini,
M. C. González, A. Maritan, A.-L. Barabási, "A universal model for mobility and migration
patterns", Nature 484 (2012) 96–100, doi:10.1038/nature10856. -/
public theorem_wanted radiationModel_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    (population commuters : ι → ℝ) (distance : ι → ι → ℝ)
    (hpopulation : ∀ j, 0 < population j) (hcommuters : ∀ j, 0 ≤ commuters j)
    (hdistance : ∀ j k, 0 ≤ distance j k) (i : ι) :
    let s := interveningPopulation population distance i
    let f := flux population commuters distance i
    let destinations := Finset.univ.erase i
    let M := ∑ j, population j
    let outflow := ∑ j ∈ destinations, f j
    (∀ j ∈ destinations,
      population i * population j /
          ((population i + s j) * (population i + population j + s j)) =
        population i / (population i + s j) -
          population i / (population i + population j + s j)) ∧
    (∀ (L : ℕ) (e : Fin L ≃ {j : ι // j ≠ i}),
      StrictMono (fun k => distance i (e k)) →
      (∀ k : Fin L,
        s (e k) = ∑ a ∈ Finset.univ.filter (fun a : Fin L => a < k), population (e a)) ∧
      (∀ hL : 0 < L, s (e ⟨0, hL⟩) = 0) ∧
      (∀ (k : Fin L) (hk : k.val + 1 < L),
        s (e ⟨k.val + 1, hk⟩) = s (e k) + population (e k)) ∧
      (∀ q : ℕ, q ≤ L →
        (∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), f (e k)) =
          commuters i * (1 - population i /
            (population i +
              ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), population (e k)))) ∧
      M = population i + ∑ j ∈ destinations, population j ∧
      outflow = commuters i *
        (1 - population i / (population i + ∑ j ∈ destinations, population j)) ∧
      outflow = commuters i * (1 - population i / M) ∧
      commuters i - outflow = commuters i * (population i / M) ∧
      0 ≤ outflow ∧ outflow ≤ commuters i ∧
      (0 < commuters i →
        outflow < commuters i ∧ (commuters i - outflow) / commuters i = population i / M)) ∧
    (∀ distance' : ι → ι → ℝ,
      (∀ j k, 0 ≤ distance' j k) →
      (∀ j ∈ destinations, ∀ k ∈ destinations,
        distance' i k ≤ distance' i j ↔ distance i k ≤ distance i j) →
      ∀ j ∈ destinations,
        interveningPopulation population distance' i j = s j ∧
        flux population commuters distance' i j = f j)

end WantedExt.Biology.RadiationModelWanted
