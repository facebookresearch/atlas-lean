/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.IBDScore
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.NormNum

/-! # Tests for the IBD score of a founder population

* Counting: `betweenPairs n` has `0`, `0`, `4` and `12` elements for `n = 0, 1, 2, 3`, as
  `card_betweenPairs` gives, and for `n = 2` it consists of the four pairs `s((0, h), (1, h'))`.
* The window is closed: segments of length exactly `ℓmin` or `ℓmax` count, shorter and longer ones
  do not.
* Self-matches are left out: IBD shared only by the two haplotypes of one individual, or by a
  haplotype with itself, gives the score `0`; so does any sample of fewer than two individuals.
* A sample of two individuals with given IBD segments, scored with the source's window `[3, 20]`
  cM, and samples whose pairs all share the same segments.
* Non-vacuity of `integral_ibdScore`: under a fair coin, the pairs of haplotypes of two different
  individuals have windowed IBD lengths of mean `7` with different laws, and the expected score
  is `7`.
* Non-vacuity of `integral_ibdScore_of_exchangeable`: the haplotypes of a fixed configuration
  relabeled by a uniformly random permutation are exchangeable, and the theorem applies.
-/

set_option autoImplicit false

namespace DomainsTest.Biology.PopulationGenetics.IBDScore

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.PopulationGenetics.IBDScore
open scoped ENNReal NNReal

/-! ### Counting the pairs -/

example : #(betweenPairs 0) = 0 := by decide
example : #(betweenPairs 1) = 0 := by decide
example : #(betweenPairs 2) = 4 := by decide
example : #(betweenPairs 3) = 12 := by decide

example : #(betweenPairs 3) = (2 * 3).choose 2 - 3 := (card_betweenPairs 3).2.1
example : #(betweenPairs 3) + 3 = (2 * 3).choose 2 := (card_betweenPairs 3).1
example : (2 * 3).choose 2 - 3 = 12 ∧ 4 * (3 : ℕ).choose 2 = 12 := by decide

/-- The pairs of haplotypes of the two individuals of a sample of two. -/
theorem betweenPairs_two :
    betweenPairs 2 = {s((0, 0), (1, 0)), s((0, 0), (1, 1)), s((0, 1), (1, 0)), s((0, 1), (1, 1))} :=
  by decide

example : s(((0 : Fin 2), (0 : Fin 2)), (0, 1)) ∉ betweenPairs 2 := by decide
example : s(((0 : Fin 2), (1 : Fin 2)), (0, 1)) ∉ betweenPairs 2 := by decide

/-! ### The window -/

example : windowedLength 3 20 {3, 20, 2, 21, 10} = 33 := by
  norm_num [windowedLength, Multiset.filter_cons, Multiset.filter_singleton]

example : windowedLength 3 20 {2.5, 25} = 0 := by
  norm_num [windowedLength, Multiset.filter_cons, Multiset.filter_singleton]

/-! ### Self-matches and small samples -/

/-- IBD shared only within individuals gives the score `0`. -/
example (n : ℕ) (ℓmin ℓmax : ℝ) (s : Multiset ℝ) :
    ibdScore n ℓmin ℓmax (fun p ↦ if (p.map Prod.fst).IsDiag then s else 0) = 0 := by
  rw [ibdScore_eq_sum_div_card, Finset.sum_eq_zero, zero_div]
  intro p hp
  simp [mem_betweenPairs.1 hp, windowedLength]

example (ℓmin ℓmax : ℝ) (seg : Sym2 (Fin 1 × Fin 2) → Multiset ℝ) :
    ibdScore 1 ℓmin ℓmax seg = 0 := by
  rw [ibdScore_eq_sum_div_card, show betweenPairs 1 = ∅ by decide]
  simp

/-! ### Scores of given samples -/

/-- IBD segments of a sample of two individuals: the four pairs of haplotypes of the two
individuals share segments of lengths `{5, 25}`, `{3}`, `{2}` and `{20, 10}` cM, and every other
pair, a self-match or a haplotype with itself, shares a segment of `10` cM. -/
noncomputable def twoSample (p : Sym2 (Fin 2 × Fin 2)) : Multiset ℝ :=
  if p = s((0, 0), (1, 0)) then {5, 25} else
  if p = s((0, 0), (1, 1)) then {3} else
  if p = s((0, 1), (1, 0)) then {2} else
  if p = s((0, 1), (1, 1)) then {20, 10} else {10}

/-- With the window `[3, 20]` cM, the four pairs contribute `5 + 3 + 0 + 30 = 38` cM, and the score
is `38 / 4`: the self-matches are left out, though their segments lie in the window. -/
example : ibdScore 2 3 20 twoSample = 38 / 4 := by
  rw [ibdScore_eq_sum_div_card, betweenPairs_two]
  norm_num [twoSample, windowedLength, Multiset.filter_cons, Multiset.filter_singleton]

/-- When every pair shares the same segments, the score of a sample of `n ≥ 2` individuals is the
windowed length of those segments. -/
theorem ibdScore_const {n : ℕ} (hn : 2 ≤ n) (ℓmin ℓmax : ℝ) (s : Multiset ℝ) :
    ibdScore n ℓmin ℓmax (fun _ ↦ s) = windowedLength ℓmin ℓmax s := by
  have : (#(betweenPairs n) : ℝ) ≠ 0 := by exact_mod_cast (card_betweenPairs_pos hn).ne'
  rw [ibdScore_eq_sum_div_card, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ this]

/-! ### Non-vacuity of `integral_ibdScore` -/

/-- A fair coin. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := by
  constructor
  rw [coin, smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- IBD under a fair coin: each pair of haplotypes `s((k, h), (k', h'))` with `h = h'` shares a
segment of `10` cM on heads and of `4` cM on tails, and each other pair shares a segment of `7` cM.
So all pairs have the windowed IBD length `7` cM on average, under the window `[3, 20]` cM, but not
the same law. -/
noncomputable def coinSegments {n : ℕ} (ω : Bool) (p : Sym2 (Fin n × Fin 2)) : Multiset ℝ :=
  if (p.map Prod.snd).IsDiag then (if ω then {10} else {4}) else {7}

theorem integral_coin (f : Bool → ℝ) : ∫ ω, f ω ∂coin = (f true + f false) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure (Integrable.of_finite)
    (Integrable.of_finite), integral_dirac, integral_dirac]
  norm_num
  ring

example {n : ℕ} (hn : 2 ≤ n) : ∫ ω, ibdScore n 3 20 (coinSegments ω) ∂coin = 7 := by
  refine integral_ibdScore hn (fun _ _ ↦ Integrable.of_finite) fun p _ ↦ ?_
  rw [integral_coin]
  by_cases hp : (p.map Prod.snd).IsDiag <;>
    norm_num [coinSegments, hp, windowedLength, Multiset.filter_cons, Multiset.filter_singleton]

/-! ### Non-vacuity of `integral_ibdScore_of_exchangeable` -/

instance {n : ℕ} : MeasurableSpace (Equiv.Perm (Fin n × Fin 2)) := ⊤

instance {n : ℕ} : DiscreteMeasurableSpace (Equiv.Perm (Fin n × Fin 2)) := ⟨fun _ ↦ trivial⟩

/-- The uniform probability measure on the permutations of the `2 n` haplotypes. -/
noncomputable def uniformPerm (n : ℕ) : Measure (Equiv.Perm (Fin n × Fin 2)) :=
  (Fintype.card (Equiv.Perm (Fin n × Fin 2)) : ℝ≥0∞)⁻¹ • Measure.count

instance (n : ℕ) : IsProbabilityMeasure (uniformPerm n) := by
  constructor
  rw [uniformPerm, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    smul_eq_mul, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

instance (n : ℕ) : (uniformPerm n).IsMulRightInvariant := by
  unfold uniformPerm
  infer_instance

/-- Haplotypes relabeled by a uniformly random permutation `ω` of a fixed configuration, in which
the pair `p` of haplotypes shares IBD segments of the lengths in `f p`, are exchangeable: for every
permutation `σ`, relabeling the pairs by `σ` leaves the joint law of their windowed IBD lengths
unchanged. -/
theorem identDistrib_relabel {n : ℕ} (ℓmin ℓmax : ℝ) (f : Sym2 (Fin n × Fin 2) → Multiset ℝ)
    (σ : Equiv.Perm (Fin n × Fin 2)) :
    IdentDistrib
      (fun (ω : Equiv.Perm (Fin n × Fin 2)) (p : Sym2 (Fin n × Fin 2)) ↦
        windowedLength ℓmin ℓmax (f ((p.map σ).map ω)))
      (fun (ω : Equiv.Perm (Fin n × Fin 2)) (p : Sym2 (Fin n × Fin 2)) ↦
        windowedLength ℓmin ℓmax (f (p.map ω))) (uniformPerm n) (uniformPerm n) := by
  have hT := measurePreserving_mul_right (uniformPerm n) σ
  have hcomp : (fun (ω : Equiv.Perm (Fin n × Fin 2)) (p : Sym2 (Fin n × Fin 2)) ↦
      windowedLength ℓmin ℓmax (f ((p.map σ).map ω))) =
        (fun (ω : Equiv.Perm (Fin n × Fin 2)) (p : Sym2 (Fin n × Fin 2)) ↦
          windowedLength ℓmin ℓmax (f (p.map ω))) ∘ (· * σ) := by
    funext ω p
    simp [Sym2.map_map, Equiv.Perm.coe_mul]
  rw [hcomp]
  exact ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, by
    rw [← Measure.map_map Measurable.of_discrete hT.measurable, hT.map_eq]⟩

example {n : ℕ} (hn : 2 ≤ n) (ℓmin ℓmax : ℝ) (f : Sym2 (Fin n × Fin 2) → Multiset ℝ) :
    ∫ ω, ibdScore n ℓmin ℓmax (fun p ↦ f (p.map ω)) ∂uniformPerm n =
      ∫ ω, windowedLength ℓmin ℓmax
        (f ((s((⟨0, by omega⟩, 0), (⟨1, by omega⟩, 0)) : Sym2 (Fin n × Fin 2)).map ω))
        ∂uniformPerm n :=
  (integral_ibdScore_of_exchangeable (identDistrib_relabel ℓmin ℓmax f)
    (mk_mem_betweenPairs.2 (by simp [Fin.ext_iff])) Integrable.of_finite).2

end DomainsTest.Biology.PopulationGenetics.IBDScore
