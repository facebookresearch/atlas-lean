/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.Data.Sym.Sym2
import CSLibExt.Algorithms.Lean.Random.RandomlyPermute.Probability
import MathlibExt.Data.Finset.PrefixSet
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.NormNum

/-!
# Expected crossings in a prefix of a random insertion order

For `n ≥ 2` labelled segments, let `E` be the set of unordered crossing pairs of distinct
segments. In a uniform random insertion order, the expected number of pairs in `E` among the
first `r ≤ n` segments is zero for `r < 2`. For `2 ≤ r ≤ n` it equals `|E|` times the fraction
of `r`-element subsets containing a given pair, in either binomial or product form.

## References

* Bernd Gärtner and Michael Hoffmann, *Computational Geometry*, ETH Zürich lecture notes,
  HS 2013, [Chapter 10: Trapezoidal Maps](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2010.pdf),
  Lemma 10.12, p. 110.
-/

open scoped BigOperators ENNReal
open Finset
open Cslib.Algorithms.Lean.TimeM (uniformPermutation)
open StatMech.OSSS.Coding (mem_prefixSet_iff prefixSet)

namespace Cslib.Algorithms.Lean.Geometry

private theorem uniformPermutation_finRange_eq_map (n : ℕ) :
    uniformPermutation (List.finRange n) =
      (Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
        (fun σ => List.ofFn (fun i => σ i)) := by
  let xs : Vector (Fin n) n := Vector.ofFn id
  have hxs : xs.toList = List.finRange n := by
    change (Vector.ofFn id).toList = _
    rw [Vector.toList_ofFn, List.ofFn_id]
  rw [← hxs, ← TimeM.randomlyPermuteDistribution_map_toList,
    TimeM.randomlyPermuteDistribution_eq_map_uniform, PMF.map_comp]
  congr 1
  funext σ
  simp [xs, Vector.toList_ofFn]

private theorem take_toFinset_ofFn_eq_prefixSet {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((List.ofFn fun i => σ i).take r).toFinset = prefixSet σ r := by
  ext i
  rw [List.mem_toFinset, mem_prefixSet_iff, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, hval⟩
    have hlt : j < min r n := by simpa only [List.length_take, List.length_ofFn] using hj
    refine ⟨⟨j, hlt.trans_le (min_le_right _ _)⟩, hlt.trans_le (min_le_left _ _), ?_⟩
    simpa only [List.getElem_take, List.getElem_ofFn] using hval
  · rintro ⟨j, hj, hval⟩
    refine ⟨j.val, ?_, ?_⟩
    · simp only [List.length_take, List.length_ofFn]
      omega
    · simpa only [List.getElem_take, List.getElem_ofFn] using hval

private theorem card_prefixSet {n r : ℕ} (hrn : r ≤ n) (σ : Equiv.Perm (Fin n)) :
    (prefixSet σ r).card = r := by
  have h : (List.ofFn fun i => σ i).Nodup := List.nodup_ofFn.mpr σ.injective
  rw [← take_toFinset_ofFn_eq_prefixSet, List.toFinset_card_of_nodup h.take, List.length_take,
    List.length_ofFn, min_eq_left hrn]

private theorem prefixSet_mul {n : ℕ} (r : ℕ) (τ σ : Equiv.Perm (Fin n)) :
    prefixSet (τ * σ : Equiv.Perm (Fin n)) r = (prefixSet σ r).map τ.toEmbedding := by
  ext i
  simp only [Finset.mem_map, mem_prefixSet_iff, Equiv.Perm.mul_apply, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨σ j, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩
    exact ⟨j, hj, h⟩

-- A relabelling taking one prefix set to another bijects the two fibers of the prefix map.
private theorem average_prefix {n r : ℕ} (hrn : r ≤ n) (w : Finset (Fin n) → ℝ) :
    (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), w (prefixSet σ r) =
      (n.choose r : ℝ)⁻¹ * ∑ s ∈ (univ : Finset (Fin n)).powersetCard r, w s := by
  classical
  let P := (univ : Finset (Fin n)).powersetCard r
  let fiber (s : Finset (Fin n)) := (univ : Finset (Equiv.Perm (Fin n))).filter
    (fun (σ : Equiv.Perm (Fin n)) => prefixSet σ r = s)
  let s₀ := prefixSet (1 : Equiv.Perm (Fin n)) r
  have hm : ∀ σ : Equiv.Perm (Fin n), σ ∈ univ → prefixSet σ r ∈ P :=
    fun σ _ => mem_powersetCard.mpr ⟨subset_univ _, card_prefixSet hrn σ⟩
  have hfiber (s : Finset (Fin n)) (hs : s ∈ P) : (fiber s).card = (fiber s₀).card := by
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq s₀ s
      ((card_prefixSet hrn _).trans (mem_powersetCard.mp hs).2.symm)
    have e : {σ : Equiv.Perm (Fin n) // prefixSet σ r = s₀} ≃
        {σ : Equiv.Perm (Fin n) // prefixSet σ r = s} :=
      (Equiv.mulLeft τ).subtypeEquiv fun σ => by
        change prefixSet σ r = s₀ ↔ prefixSet (τ * σ : Equiv.Perm (Fin n)) r = s
        rw [prefixSet_mul, ← hτ, (Finset.map_injective τ.toEmbedding).eq_iff]
    simpa only [fiber, Fintype.card_subtype] using (Fintype.card_congr e).symm
  have hsum (f : Finset (Fin n) → ℝ) :
      (∑ σ : Equiv.Perm (Fin n), f (prefixSet σ r)) =
        ((fiber s₀).card : ℝ) * ∑ s ∈ P, f s := by
    rw [← sum_fiberwise_of_maps_to' hm f, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_const]
    change (fiber s).card • f s = _
    rw [hfiber s hs, nsmul_eq_mul]
  have htotal : (n.factorial : ℝ) = ((fiber s₀).card : ℝ) * (n.choose r : ℝ) := by
    simpa [P, Fintype.card_perm, card_powersetCard] using hsum (fun _ => 1)
  have hchoose : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hrn
  have hfact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [hsum, ← mul_assoc]
  congr 1
  apply mul_right_cancel₀ hchoose
  rw [inv_mul_cancel₀ hchoose, mul_assoc, ← htotal, inv_mul_cancel₀ hfact]

private theorem choose_ratio {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) :
    ((n - 2).choose (r - 2) : ℝ) / n.choose r = (r : ℝ) * (r - 1) / (n * (n - 1)) := by
  have h (m : ℕ) (hm : 1 ≤ m) : 2 * (m.choose 2 : ℝ) = m * (m - 1) := by
    have h₀ : 2 * m.choose 2 = m * (m - 1) := by
      simpa [Nat.descFactorial_succ, Nat.mul_comm] using
        (Nat.descFactorial_eq_factorial_mul_choose m 2).symm
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm, Nat.cast_one] using
      congrArg (fun k : ℕ => (k : ℝ)) h₀
  have hrel : (n.choose r : ℝ) * (r.choose 2 : ℝ) =
      (n.choose 2 : ℝ) * ((n - 2).choose (r - 2) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := n) hr
  have hnr : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hrn
  have hn₂ : (n.choose 2 : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hn
  rw [← h n (by omega), ← h r (by omega), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (div_eq_div_iff hnr hn₂).2 (by simpa only [mul_comm] using hrel.symm)

/-- **Expected number of crossings among the first `r` segments.** Label the `n ≥ 2` segments
by `Fin n`, and let `E` contain their unordered crossing pairs, with distinct labels in each pair.
The identity uses only these pairs, so it also holds for any such `E` without requiring a geometric
realization. In a uniformly random rearrangement of the labels, `kᵣ` counts the pairs in `E` with
both labels among the first `r ≤ n` entries. A prefix of length less than two has no crossings, so
its expected count is zero. For `2 ≤ r ≤ n`, the finite expectation of `kᵣ`, read in `ℝ`, is both
`|E| * choose (n - 2) (r - 2) / choose n r` and `|E| * (r * (r - 1) / (n * (n - 1)))`.

Source: Bernd Gärtner and Michael Hoffmann, *Computational Geometry*, Chapter 10,
Lemma 10.12, p. 110. -/
public theorem expected_prefix_crossing_count {n r : ℕ} (hn : 2 ≤ n) (hrn : r ≤ n)
    (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    let mean := ((uniformPermutation (List.finRange n)).expectENN (fun order =>
      ((E.filter fun e => e.toFinset ⊆ (order.take r).toFinset).card : ℝ≥0∞))).toReal
    (r < 2 → mean = 0) ∧
      (2 ≤ r → mean = (E.card : ℝ) * ((n - 2).choose (r - 2) : ℝ) / n.choose r ∧
        mean = (E.card : ℝ) * ((r : ℝ) * (r - 1) / (n * (n - 1)))) := by
  classical
  dsimp only
  let w (s : Finset (Fin n)) : ℕ := (E.filter fun e => e.toFinset ⊆ s).card
  have havg : ((uniformPermutation (List.finRange n)).expectENN (fun order =>
      (w (order.take r).toFinset : ℝ≥0∞))).toReal =
      (n.choose r : ℝ)⁻¹ * ∑ s ∈ (univ : Finset (Fin n)).powersetCard r, (w s : ℝ) := by
    rw [uniformPermutation_finRange_eq_map, PMF.expectENN_map]
    have hd : Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) =
        PMF.uniformFintype (Equiv.Perm (Fin n)) := by ext σ; simp
    let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    let : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
    simp only [Function.comp_def]
    rw [hd, PMF.expectENN_natCast_toReal, PMF.expect_uniformOfFintype,
      Fintype.card_perm, Fintype.card_fin]
    simpa only [take_toFinset_ofFn_eq_prefixSet] using average_prefix hrn (fun s => (w s : ℝ))
  rw [havg]
  constructor
  · intro hr
    have hz (s : Finset (Fin n)) (hs : s ∈ (univ : Finset (Fin n)).powersetCard r) : w s = 0 := by
      apply card_eq_zero.mpr
      refine filter_eq_empty_iff.mpr fun e he hsub => ?_
      have hle := card_le_card hsub
      rw [Sym2.card_toFinset_of_not_isDiag e (hE e he), (mem_powersetCard.mp hs).2] at hle
      omega
    rw [sum_eq_zero (fun s hs => by rw [hz s hs, Nat.cast_zero]), mul_zero]
  · intro hr
    have hsum : (∑ s ∈ (univ : Finset (Fin n)).powersetCard r, (w s : ℝ)) =
        (E.card : ℝ) * ((n - 2).choose (r - 2) : ℝ) := by
      simp only [w, card_eq_sum_ones, Nat.cast_sum, sum_filter, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      rw [sum_comm]
      calc
        _ = ∑ e ∈ E, ((n - 2).choose (r - 2) : ℝ) := by
          refine sum_congr rfl fun e he => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
            card_filter_powersetCard_subset _ _ _ (subset_univ _)
              (by rwa [Sym2.card_toFinset_of_not_isDiag e (hE e he)]),
            card_univ, Fintype.card_fin, Sym2.card_toFinset_of_not_isDiag e (hE e he)]
        _ = _ := by simp [nsmul_eq_mul]
    rw [hsum]
    constructor
    · rw [div_eq_mul_inv, mul_comm]
    · rw [← choose_ratio hn hr hrn, div_eq_mul_inv]
      ac_rfl

end Cslib.Algorithms.Lean.Geometry
