/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import MathlibExt.Probability.Distributions.BinomialEventCount

/-!
# Chromosome partition to distinct spindle poles

In the model of Baudoin et al., the two sisters of each replicated chromosome go to two
**distinct** poles, with all unordered pole pairs equally likely. The allocations of different
homologs and different chromosome types are independent. Fix one daughter (one pole): each
pair contributes either zero or one chromatid to it. The two finite products below separate
variation among homologs within a type from variation across types. In particular, independence
of chromosome types says nothing about independence of different daughters.

Source: Baudoin et al., *Asymmetric clustering of centrosomes defines the early evolution of
tetraploid cells*, eLife 9:e54565 (2020), doi:10.7554/eLife.54565, Materials and methods,
“Probabilistic model for karyotypic outcomes of multipolar divisions”, equations (1)–(11).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.MultipolarPartition

/-- All unordered placements of one sister pair on distinct poles among `p` labeled poles.
There are no placements when `p < 2`. -/
def polePairs (p : ℕ) : Finset (Finset (Fin p)) := univ.powersetCard 2

/-- Among `p` labeled poles there are `choose p 2` unordered pairs of distinct poles. -/
theorem card_polePairs (p : ℕ) : (polePairs p).card = p.choose 2 := by
  simp [polePairs]

/-- Exactly `p - 1` unordered pairs of distinct poles contain a specified pole `d : Fin p`. -/
theorem card_polePairs_hit {p : ℕ} (d : Fin p) :
    ((polePairs p).filter fun s => d ∈ s).card = p - 1 := by
  simpa [polePairs] using card_filter_powersetCard_subset ({d} : Finset (Fin p)) univ 2
    (subset_univ _) (by simp)

/-- Exactly `choose (p - 1) 2` unordered pairs of distinct poles avoid a fixed pole `d`. -/
theorem card_polePairs_miss {p : ℕ} (d : Fin p) :
    ((polePairs p).filter fun s => d ∉ s).card = (p - 1).choose 2 := by
  have e : (polePairs p).filter (fun s => d ∉ s) = (univ.erase d).powersetCard 2 := by
    ext s
    simp [polePairs, mem_powersetCard, subset_erase, and_comm]
  rw [e, card_powersetCard, card_erase_of_mem (mem_univ d)]
  simp

/-- The allocation measure of one replicated chromosome: uniform on the unordered two-element
subsets of `Fin p`. It is a probability measure for `p ≥ 2`; otherwise the support is empty. -/
noncomputable def pairMeasure (p : ℕ) : Measure (Finset (Fin p)) :=
  Measure.uniformOfFinset (polePairs p)

private theorem pair_isProbability {p : ℕ} (hp : 2 ≤ p) : IsProbabilityMeasure (pairMeasure p) := by
  have hn : (polePairs p).card ≠ 0 := by rw [card_polePairs]; exact (Nat.choose_pos hp).ne'
  refine ⟨?_⟩
  simpa [pairMeasure, Measure.uniformOfFinset_apply] using
    ENNReal.div_self (a := ((polePairs p).card : ℝ≥0∞)) (Nat.cast_ne_zero.mpr hn)
      (ENNReal.natCast_ne_top _)

/-- For `p ≥ 2`, a uniform unordered pair of distinct poles contains a fixed pole `d` with
probability `2 / p`: each favorable placement chooses exactly one other pole. -/
theorem pairMeasure_hit {p : ℕ} (hp : 2 ≤ p) (d : Fin p) :
    (pairMeasure p).real {s | d ∈ s} = 2 / p := by
  classical
  have hc : p.choose 2 * 2 = p * (p - 1) := by simpa using Nat.choose_succ_right_eq p 1
  have hpos : (0 : ℝ) < p.choose 2 := by exact_mod_cast Nat.choose_pos hp
  have hpp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [measureReal_def, pairMeasure, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, card_polePairs]
  have hcount : ∀ (S : Finset (Finset (Fin p))),
      (∀ s, s ∈ S ↔ s ∈ polePairs p ∧ d ∈ s) → S.card = p - 1 := by
    intro S hS
    convert card_polePairs_hit d using 2
    ext s
    rw [hS, mem_filter]
  rw [hcount _ (fun s => by simp), div_eq_div_iff hpos.ne' hpp.ne', mul_comm, mul_comm (2 : ℝ)]
  exact_mod_cast hc.symm

/-- Product of the sister-pair placement measures over `k` homologs of one chromosome type.
For `p ≥ 2` this samples `k` independent uniform unordered pairs of distinct labeled poles. -/
noncomputable def rowMeasure (p k : ℕ) : Measure (Fin k → Finset (Fin p)) :=
  Measure.pi fun _ => pairMeasure p

/-- For a fixed pole `d`, count the homolog coordinates whose assigned set contains `d`.
This counts chromatids at that daughter when each assigned set is a valid sister-pair placement. -/
noncomputable def hitCount {p k : ℕ} (d : Fin p) (x : Fin k → Finset (Fin p)) : ℕ :=
  {i | d ∈ x i}.ncard

/-- Finite product over `M` chromosome types, each with `k` homologs. For `p ≥ 2` the law
samples a uniform distinct-pole pair independently at every `(type, homolog)` coordinate. -/
noncomputable def allocationMeasure (p k M : ℕ) : Measure (Fin M → Fin k → Finset (Fin p)) :=
  Measure.pi fun _ => rowMeasure p k

private theorem coord_indep {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) (A : Set α) (hA : MeasurableSet A) :
    iIndepSet (fun i : Fin n => Function.eval i ⁻¹' A) (Measure.pi fun _ => μ) := by
  have h : iIndepFun (fun (i : Fin n) (x : Fin n → α) => x i)
      (Measure.pi fun _ => μ) := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  apply (iIndepSet_iff_meas_biInter fun i => (measurable_pi_apply i) hA).2
  exact fun S => h.measure_inter_preimage_eq_mul S fun _ _ => hA

private theorem coord_mass {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (i : Fin n) (A : Set α) (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin n => μ).real (Function.eval i ⁻¹' A) = μ.real A :=
  congrArg ENNReal.toReal ((measurePreserving_eval (fun _ => μ) i).measure_preimage
    hA.nullMeasurableSet)

/-- For `p ≥ 2`, the product of `k` independent uniform unordered distinct-pole placements is
normalized, including the empty product for `k = 0`. -/
theorem row_isProbability {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    IsProbabilityMeasure (rowMeasure p k) := by
  have := pair_isProbability hp
  unfold rowMeasure
  infer_instance

private theorem hit_coord_mass {p k : ℕ} (hp : 2 ≤ p) (d : Fin p) (i : Fin k) :
    (rowMeasure p k).real {x | d ∈ x i} = 2 / p := by
  have := pair_isProbability hp
  exact (coord_mass (pairMeasure p) i _ (measurableSet_mem_finset d)).trans (pairMeasure_hit hp d)

/-- In `k` independent uniform unordered distinct-pole placements on `p ≥ 2` poles, the number
of chromatids received by a fixed daughter `d` has law `Bin(k, 2/p)`. This also gives the
point mass at zero for the empty family `k = 0`. -/
theorem hasLaw_hitCount {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (d : Fin p) :
    HasLaw (hitCount (k := k) d) (binomial k ⟨2 / p, by
      constructor
      · positivity
      · exact (div_le_one (by positivity : (0 : ℝ) < p)).2 (by exact_mod_cast hp)⟩)
      (rowMeasure p k) := by
  have := pair_isProbability hp
  exact (coord_indep (pairMeasure p) k _ (measurableSet_mem_finset d)).hasLaw_ncard_binomial
    (fun i => (measurable_pi_apply i) (measurableSet_mem_finset d)) (hit_coord_mass hp d)

private theorem hit_mass {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (d : Fin p) (j : ℕ) :
    (rowMeasure p k).real {x | hitCount d x = j} =
      k.choose j * (2 / p : ℝ) ^ j * (1 - 2 / p) ^ (k - j) := by
  have := pair_isProbability hp
  exact (coord_indep (pairMeasure p) k _ (measurableSet_mem_finset d)).measureReal_ncard_eq
    (fun i => (measurable_pi_apply i) (measurableSet_mem_finset d)) (hit_coord_mass hp d) j

private theorem miss_eq {p : ℕ} (hp : 2 ≤ p) : (1 : ℝ) - 2 / p = (p - 2) / p := by
  have h : (p : ℝ) ≠ 0 := by positivity
  field_simp

/-- Nullisomy of one chromosome type at a fixed daughter `d`: for `k` independent homologs,
each placing its sisters on a uniform unordered pair of distinct poles among `p ≥ 2` poles,
the probability of no hit is `((p - 2) / p)^k` (equation 5). -/
theorem nullisomy_probability {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (d : Fin p) :
    (rowMeasure p k).real {x | hitCount d x = 0} = ((p - 2) / p : ℝ) ^ k := by
  simpa [miss_eq hp] using hit_mass hp k d 0

/-- For one chromosome type and a fixed daughter `d` among `p ≥ 2` poles, let each of `k`
homologs independently place its sisters on a uniform unordered pair of distinct poles. The
one-hit probability is `2k(p - 2)^(k - 1) / p^k` (equation 8 for `k ≥ 1`). The exponent `k - 1`
is the natural predecessor: the mass is zero for `k = 0` and one for `p = 2, k = 1`. -/
theorem monosomy_probability {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (d : Fin p) :
    (rowMeasure p k).real {x | hitCount d x = 1} =
      2 * k * (p - 2 : ℝ) ^ (k - 1) / p ^ k := by
  cases k with
  | zero => simp [hit_mass hp]
  | succ j =>
    rw [hit_mass hp, miss_eq hp]
    simp only [Nat.choose_one_right, pow_one, Nat.succ_sub_one, div_pow, pow_succ (p : ℝ)]
    ring

/-- For a fixed daughter among `p ≥ 2` poles and one type with `k` homologs, each assigned
an independent uniform unordered pair of distinct poles, zero and one hits are disjoint events.
Their union has the sum of their masses (equation 10 for `k ≥ 1`). With the natural predecessor
`k - 1`, the formula also gives mass one for the empty product `k = 0`. -/
theorem nullisomy_or_monosomy_probability {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (d : Fin p) :
    (rowMeasure p k).real {x | hitCount d x = 0 ∨ hitCount d x = 1} =
      ((p - 2) / p : ℝ) ^ k + 2 * k * (p - 2 : ℝ) ^ (k - 1) / p ^ k := by
  have := row_isProbability hp k
  change (rowMeasure p k).real ({x | hitCount d x = 0} ∪ {x | hitCount d x = 1}) = _
  rw [measureReal_union, nullisomy_probability hp, monosomy_probability hp k]
  · exact Set.disjoint_left.mpr fun _ h₀ h₁ => Nat.zero_ne_one (h₀.symm.trans h₁)
  · exact (Set.to_countable _).measurableSet

/-- For a fixed daughter `d` and set `A` of copy numbers, count the types whose row hits `A`.
On valid placements each row has one unordered distinct-pole pair per homolog, and its hit
count is the number of chromatids of that type received by `d`. -/
noncomputable def affectedCount {p k M : ℕ} (d : Fin p) (A : Set ℕ)
    (x : Fin M → Fin k → Finset (Fin p)) : ℕ := {m | hitCount d (x m) ∈ A}.ncard

/-- For `p ≥ 2`, `k` independent uniform sister-pair placements on unordered distinct poles,
and fixed daughter `d`, the probability that its one-type hit count lies in `A`, as a number
in `[0,1]`. Taking `A = {0}`, `{1}`, or `{0,1}` selects nullisomy, monosomy, or either. -/
noncomputable def typeChance {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (d : Fin p) (A : Set ℕ) :
    unitInterval := by
  have := row_isProbability hp k
  exact ⟨(rowMeasure p k).real {x | hitCount d x ∈ A}, measureReal_nonneg,
    probReal_univ (μ := rowMeasure p k) ▸ measureReal_mono (Set.subset_univ _)⟩

/-- With `p ≥ 2` poles, `k` homologs and `M` chromosome types, let every homolog of every
type choose an independent uniform unordered pair of distinct poles. For a fixed daughter `d`
and any set of copy numbers `A`, the `M` events of receiving a count in `A` are mutually
independent: each depends on a different type's block of coordinates. -/
theorem independent_type_events {p : ℕ} (hp : 2 ≤ p) (k M : ℕ) (d : Fin p) (A : Set ℕ) :
    iIndepSet (fun m => {x | hitCount d (x m) ∈ A}) (allocationMeasure p k M) := by
  have := row_isProbability hp k
  exact coord_indep (rowMeasure p k) M {x | hitCount d x ∈ A} (Set.to_countable _).measurableSet

private theorem type_coord_mass {p k M : ℕ} (hp : 2 ≤ p) (m : Fin M) (d : Fin p) (A : Set ℕ) :
    (allocationMeasure p k M).real {x | hitCount d (x m) ∈ A} = typeChance hp k d A := by
  have := row_isProbability hp k
  exact coord_mass (rowMeasure p k) m {x | hitCount d x ∈ A} (Set.to_countable _).measurableSet

/-- Under independent uniform unordered sister-pair placements on `p ≥ 2` poles, for `M`
chromosome types each with `k` homologs, the number of types whose chromatid count at one
fixed daughter `d` lies in `A` has law `Bin(M, q)`. Here `q` is the probability of that
same event for a single type. The result includes `M = 0`. -/
theorem hasLaw_affectedCount {p : ℕ} (hp : 2 ≤ p) (k M : ℕ) (d : Fin p) (A : Set ℕ) :
    HasLaw (affectedCount (k := k) (M := M) d A) (binomial M (typeChance hp k d A))
      (allocationMeasure p k M) :=
  (independent_type_events hp k M d A).hasLaw_ncard_binomial
    (fun _ => (Set.to_countable _).measurableSet) (fun m => type_coord_mass hp m d A)

/-- Under independent uniform unordered sister-pair placements on `p ≥ 2` poles, for `M`
chromosome types with `k` homologs each, the probability that at least one type's hit count
at a fixed daughter `d` belongs to `A` is `1 - (1 - q)^M`, with `q` the one-type probability
of membership in `A` (equation 1). For `M = 0` this probability is zero. -/
theorem atLeastOne_probability {p : ℕ} (hp : 2 ≤ p) (k M : ℕ) (d : Fin p) (A : Set ℕ) :
    (allocationMeasure p k M).real {x | 1 ≤ affectedCount d A x} =
      1 - (1 - (typeChance hp k d A : ℝ)) ^ M := by
  have hi := independent_type_events hp k M d A
  have := hi.isProbabilityMeasure
  have hz := hi.measureReal_ncard_eq (fun _ => (Set.to_countable _).measurableSet)
    (fun m => type_coord_mass hp m d A) 0
  have hc : {x | 1 ≤ affectedCount (k := k) (M := M) d A x} =
      {x | affectedCount d A x = 0}ᶜ := by ext x; exact Nat.one_le_iff_ne_zero
  rw [hc, measureReal_compl (Set.to_countable _).measurableSet, probReal_univ]
  simpa [affectedCount] using congrArg (fun t : ℝ => 1 - t) hz

/-- With `p ≥ 2` poles, `k` independent homologs per type and uniform unordered sister-pair
placements on distinct poles, the single-type parameter for zero hits at a fixed daughter `d`
is `((p - 2)/p)^k`. This is the parameter for the type count and the at-least-one probability. -/
theorem typeChance_nullisomy {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (d : Fin p) :
    (typeChance hp k d {0} : ℝ) = ((p - 2) / p : ℝ) ^ k :=
  nullisomy_probability hp k d

/-- For a fixed daughter among `p ≥ 2` poles, with each of `k` homologs independently assigned
a uniform unordered pair of distinct poles, the one-type parameter for exactly one hit is
`2k(p - 2)^(k - 1)/p^k`. Here `k - 1` is the natural predecessor. The parameter is zero for
`k = 0` and one for `p = 2, k = 1`. -/
theorem typeChance_monosomy {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (d : Fin p) :
    (typeChance hp k d {1} : ℝ) = 2 * k * (p - 2 : ℝ) ^ (k - 1) / p ^ k :=
  monosomy_probability hp k d

/-- For a fixed daughter among `p ≥ 2` poles, with each of `k` homologs independently assigned
a uniform unordered pair of distinct poles, the one-type parameter for zero or one hit is the
sum of the two disjoint masses. With `k - 1` the natural predecessor, this sum is one at `k = 0`. -/
theorem typeChance_nullisomy_or_monosomy {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (d : Fin p) :
    (typeChance hp k d {0, 1} : ℝ) =
      ((p - 2) / p : ℝ) ^ k + 2 * k * (p - 2 : ℝ) ^ (k - 1) / p ^ k :=
  nullisomy_or_monosomy_probability hp k d

/-- For `k` labeled homologs and `p` poles, the number of allocations in which each sister pair
occupies two distinct poles is `choose(p, 2)^k` (equations 2–3). -/
theorem card_allocations (p k : ℕ) :
    (Fintype.piFinset fun _ : Fin k => polePairs p).card = (p.choose 2) ^ k := by
  simp [card_polePairs]

/-- For `k` labeled homologs, each occupying two distinct labeled poles, the number of
allocations avoiding a fixed pole `d : Fin p` is `choose(p - 1, 2)^k` (equation 4). -/
theorem card_allocations_no_hit {p : ℕ} (k : ℕ) (d : Fin p) :
    (Fintype.piFinset fun _ : Fin k => (polePairs p).filter fun s => d ∉ s).card =
      ((p - 1).choose 2) ^ k := by
  simp [card_polePairs_miss]

private def onlyHitAt {p k : ℕ} (d : Fin p) (i : Fin k) : Finset (Fin k → Finset (Fin p)) :=
  Fintype.piFinset fun j => if j = i then (polePairs p).filter (d ∈ ·)
    else (polePairs p).filter (d ∉ ·)

private theorem mem_onlyHitAt {p k : ℕ} (d : Fin p) (i : Fin k) (x : Fin k → Finset (Fin p)) :
    x ∈ onlyHitAt d i ↔ (∀ j, x j ∈ polePairs p) ∧ {j | d ∈ x j} = {i} := by
  rw [onlyHitAt, Fintype.mem_piFinset]
  constructor
  · intro h
    have hv (j : Fin k) : x j ∈ polePairs p ∧ (d ∈ x j ↔ j = i) := by
      specialize h j
      split_ifs at h with hj <;> simpa [hj] using h
    exact ⟨fun j => (hv j).1, Set.ext fun j => (hv j).2⟩
  · rintro ⟨hv, he⟩ j
    have hj : d ∈ x j ↔ j = i := Set.ext_iff.mp he j
    split_ifs with h
    · exact mem_filter.mpr ⟨hv j, hj.mpr h⟩
    · exact mem_filter.mpr ⟨hv j, fun a => h (hj.mp a)⟩

private theorem card_onlyHitAt {p k : ℕ} (d : Fin p) (i : Fin k) :
    (onlyHitAt d i).card = (p - 1) * ((p - 1).choose 2) ^ (k - 1) := by
  rw [onlyHitAt, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [ite_true, card_polePairs_hit]
  congr 1
  calc
    _ = ∏ _j ∈ univ.erase i, (p - 1).choose 2 := by
      apply prod_congr rfl
      intro j hj
      simp [(mem_erase.mp hj).1, card_polePairs_miss]
    _ = _ := by simp

/-- Count valid allocations of `k` labeled homologs that give a fixed pole `d : Fin p` precisely
one chromatid, each sister pair occupying an unordered pair of distinct poles. There are `k`
choices of the unique hitting homolog, `p - 1` choices of its other pole, and `choose(p - 1, 2)`
choices for each remaining homolog (equation 7; with no homologs the count is zero). -/
theorem card_allocations_one_hit {p : ℕ} (k : ℕ) (d : Fin p) :
    Set.ncard {x : Fin k → Finset (Fin p) | (∀ j, x j ∈ polePairs p) ∧ hitCount d x = 1} =
      k * (p - 1) * ((p - 1).choose 2) ^ (k - 1) := by
  classical
  have he : {x : Fin k → Finset (Fin p) | (∀ j, x j ∈ polePairs p) ∧ hitCount d x = 1} =
      (↑(univ.biUnion (onlyHitAt (k := k) d)) : Set (Fin k → Finset (Fin p))) := by
    ext x
    simp only [Set.mem_ofPred_eq, hitCount, Set.ncard_eq_one, mem_coe, mem_biUnion, mem_univ,
      true_and, mem_onlyHitAt, exists_and_left]
  have hd : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (onlyHitAt d) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    apply hij
    apply Set.singleton_injective
    exact ((mem_onlyHitAt d i x).mp hi).2.symm.trans ((mem_onlyHitAt d j x).mp hj).2
  rw [he, Set.ncard_coe_finset, card_biUnion hd]
  simp [card_onlyHitAt, mul_assoc]

end Domains.Biology.CancerGenomics.MultipolarPartition
