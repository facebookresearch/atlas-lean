/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.Combinatorics.Additive.UnitSquareWeightsTwentyFive

/-!
# The unit-square-weighted consecutive constant modulo 25

Every sequence of length nine modulo $25$ has a nonempty consecutive block with a
unit-square-weighted zero sum. Partition the sequence into three triples. If a triple
consists of multiples of $5$, divide it by $5$ and find a signed zero-sum block modulo $5$.
Otherwise sum each triple modulo $5$, find a signed zero-sum block of triple totals, and
lift the sum by adjusting the weight of one unit in the first selected triple.

For sharpness, separate three copies of the bad pair $(5,10)$ by the unit terms $1$ and $2$.
A block meeting a unit is obstructed by its nonzero terms modulo $5$; a block with no unit
is obstructed by $(1,2)$ after dividing by $5$.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, pp. 1–16, Theorem 30 (p. 12).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Paul2/paul2.pdf
* Santanu Mondal, Krishnendu Paul and Shameek Paul, *On a different weighted zero-sum constant*,
  Discrete Mathematics 346 (2023), Article 113350, Theorem 4 (the signed block modulo $5$),
  and Lemma 3 and Corollary 5 (the lower bound construction).
-/

namespace MetaMathlibExt

open Finset

private theorem signed_block_three (S : Fin 3 → ZMod 5) :
    ∃ s t : Fin 3, s ≤ t ∧ ∃ b : Fin 3 → Bool,
      ∑ i ∈ Icc s t, (if b i then (-1 : ZMod 5) else 1) * S i = 0 := by
  let condition (x y z : ZMod 5) := ∃ s t : Fin 3, s ≤ t ∧ ∃ b : Fin 3 → Bool,
    ∑ i ∈ Icc s t, (if b i then (-1 : ZMod 5) else 1) * ![x, y, z] i = 0
  have h : ∀ x y z, condition x y z := by decide
  have heq : ![S 0, S 1, S 2] = S := by ext i; fin_cases i <;> rfl
  simpa only [condition, heq] using h (S 0) (S 1) (S 2)

private def tripleIndex (b : Fin 3) : Fin 3 ↪ Fin 9 where
  toFun i := ⟨3 * b.val + i.val, by omega⟩
  inj' i j h := by
    have hv := congrArg Fin.val h
    change 3 * b.val + i.val = 3 * b.val + j.val at hv
    exact Fin.ext (by omega)

private def tripleOf (i : Fin 9) : Fin 3 := ⟨i.val / 3, by omega⟩

private def offsetOf (i : Fin 9) : Fin 3 := ⟨i.val % 3, by omega⟩

private theorem tripleOf_tripleIndex (b i : Fin 3) : tripleOf (tripleIndex b i) = b := by
  apply Fin.ext
  change (3 * b.val + i.val) / 3 = b.val
  omega

private theorem offsetOf_tripleIndex (b i : Fin 3) : offsetOf (tripleIndex b i) = i := by
  apply Fin.ext
  change (3 * b.val + i.val) % 3 = i.val
  omega

private theorem tripleIndex_decompose (i : Fin 9) : tripleIndex (tripleOf i) (offsetOf i) = i := by
  apply Fin.ext
  change 3 * (i.val / 3) + i.val % 3 = i.val
  omega

private theorem map_Icc_tripleIndex (b s t : Fin 3) :
    (Icc s t).map (tripleIndex b) = Icc (tripleIndex b s) (tripleIndex b t) := by
  ext i
  simp only [mem_map, mem_Icc, Fin.le_def]
  constructor
  · rintro ⟨j, ⟨h₁, h₂⟩, rfl⟩
    change 3 * b.val + s.val ≤ 3 * b.val + j.val ∧ 3 * b.val + j.val ≤ 3 * b.val + t.val
    omega
  · rintro ⟨h₁, h₂⟩
    change 3 * b.val + s.val ≤ i.val at h₁
    change i.val ≤ 3 * b.val + t.val at h₂
    refine ⟨⟨i.val - 3 * b.val, by omega⟩, ⟨?_, ?_⟩, ?_⟩
    · dsimp; omega
    · dsimp; omega
    · apply Fin.ext
      change 3 * b.val + (i.val - 3 * b.val) = i.val
      omega

private theorem mem_Icc_triples (s t : Fin 3) (i : Fin 9) :
    i ∈ Icc (tripleIndex s 0) (tripleIndex t 2) ↔ tripleOf i ∈ Icc s t := by
  simp only [mem_Icc, Fin.le_def]
  change 3 * s.val + 0 ≤ i.val ∧ i.val ≤ 3 * t.val + 2 ↔
    s.val ≤ i.val / 3 ∧ i.val / 3 ≤ t.val
  omega

private theorem sum_Icc_triples {R : Type*} [AddCommMonoid R] (F : Fin 9 → R) (s t : Fin 3) :
    ∑ i ∈ Icc (tripleIndex s 0) (tripleIndex t 2), F i =
      ∑ j ∈ Icc s t, ∑ i : Fin 3, F (tripleIndex j i) := by
  rw [← sum_product (f := fun p : Fin 3 × Fin 3 => F (tripleIndex p.1 p.2))]
  symm
  refine sum_bij (fun p _ => tripleIndex p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    simpa only [mem_Icc_triples, tripleOf_tripleIndex] using (mem_product.mp hp).1
  · intro p _ q _ heq
    exact Prod.ext (by simpa only [tripleOf_tripleIndex] using congrArg tripleOf heq)
      (by simpa only [offsetOf_tripleIndex] using congrArg offsetOf heq)
  · intro i hi
    exact ⟨(tripleOf i, offsetOf i), mem_product.mpr ⟨(mem_Icc_triples s t i).mp hi, mem_univ _⟩,
      tripleIndex_decompose i⟩

private theorem unitSquareWeightedBlock_nine (S : Fin 9 → ZMod 25) :
    HasConsecutiveWeightedZeroSumSubseq (unitSquareSet 25) S := by
  by_cases h : ∃ j : Fin 3, ∀ i : Fin 3, (ZMod.cast (S (tripleIndex j i)) : ZMod 5) = 0
  · -- Find a signed block of the quotients in an all-nonunit triple.
    obtain ⟨j, hj⟩ := h
    obtain ⟨s, t, hst, b, hb⟩ :=
      signed_block_three (fun i => ((S (tripleIndex j i)).val / 5 : ℕ))
    have hle : tripleIndex j s ≤ tripleIndex j t := by
      change 3 * j.val + s.val ≤ 3 * j.val + t.val
      exact Nat.add_le_add_left hst _
    refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨_, _, hle,
      (exists_unitSquareWeightedSum_zero_twentyFive_iff _ S).mpr ?_⟩
    have hall : ∀ i ∈ Icc (tripleIndex j s) (tripleIndex j t), (ZMod.cast (S i) : ZMod 5) = 0 := by
      rw [← map_Icc_tripleIndex]
      intro i hi
      obtain ⟨k, _, rfl⟩ := mem_map.mp hi
      exact hj k
    refine ⟨fun i => b (offsetOf i), ?_⟩
    simp only [ite_eq_left hall]
    rw [← map_Icc_tripleIndex, sum_map]
    simpa only [offsetOf_tripleIndex] using hb
  · -- Sign the triple totals and give each term its triple's sign.
    push Not at h
    obtain ⟨s, t, hst, b, hb⟩ :=
      signed_block_three (fun j => ∑ i : Fin 3, (ZMod.cast (S (tripleIndex j i)) : ZMod 5))
    have hle : tripleIndex s 0 ≤ tripleIndex t 2 := by
      change 3 * s.val + 0 ≤ 3 * t.val + 2
      have : s.val ≤ t.val := hst
      omega
    refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨_, _, hle,
      (exists_unitSquareWeightedSum_zero_twentyFive_iff _ S).mpr ?_⟩
    obtain ⟨i, hi⟩ := h s
    have hnot : ¬∀ j ∈ Icc (tripleIndex s 0) (tripleIndex t 2),
        (ZMod.cast (S j) : ZMod 5) = 0 :=
      fun hall => hi (hall _ ((mem_Icc_triples s t _).mpr
        (by simpa only [tripleOf_tripleIndex] using mem_Icc.mpr ⟨le_rfl, hst⟩)))
    refine ⟨fun i => b (tripleOf i), ?_⟩
    simp only [ite_eq_right hnot]
    rw [sum_Icc_triples]
    simpa only [tripleOf_tripleIndex, mul_sum] using hb

private theorem sum_signs_ne_zero_of_one_two {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (f : ι → ZMod 5) (x y : ι) (hxy : x ≠ y) (hmem : x ∈ J ∨ y ∈ J)
    (hf : ∀ i ∈ J, f i = if i = x then 1 else if i = y then 2 else 0) (b : ι → Bool) :
    (∑ i ∈ J, (if b i then (-1 : ZMod 5) else 1) * f i) ≠ 0 := by
  let sign (i : ι) : ZMod 5 := if b i then -1 else 1
  change (∑ i ∈ J, sign i * f i) ≠ 0
  have hsum : (∑ i ∈ J, sign i * f i) =
      (if x ∈ J then sign x else 0) + (if y ∈ J then sign y * 2 else 0) := by
    calc
      ∑ i ∈ J, sign i * f i = ∑ i ∈ J,
          ((if i = x then sign x else 0) + (if i = y then sign y * 2 else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hf i hi]
        by_cases hix : i = x
        · subst i
          simp [hxy]
        · by_cases hiy : i = y
          · subst i
            simp [hix]
          · simp [hix, hiy]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  rw [hsum]
  have h : ∀ p q r s : Bool, p = true ∨ q = true →
      (if p then (if r then (-1 : ZMod 5) else 1) else 0) +
        (if q then (if s then (-1 : ZMod 5) else 1) * 2 else 0) ≠ 0 := by decide
  simpa only [decide_eq_true_eq, sign] using
    h (decide (x ∈ J)) (decide (y ∈ J)) (b x) (b y) (by simpa only [decide_eq_true_eq] using hmem)

/- An eight-term obstruction from separated pairs modulo $25$. Suppose the residues modulo
$5$ of a sequence of length eight are $1$ at index $2$, $2$ at index $5$, and zero elsewhere
(indices start at zero). If the quotients by $5$ at the other indices are three copies of
$(1,2)$ modulo $5$, then the sequence has no unit-square-weighted consecutive zero sum. -/
private theorem not_hasConsecutiveUnitSquareWeightedZeroSum_of_separated_pairs
    (S : Fin 8 → ZMod 25)
    (hred : ∀ i, (ZMod.cast (S i) : ZMod 5) = if i = 2 then 1 else if i = 5 then 2 else 0)
    (hquot : ∀ i : Fin 8, i ≠ 2 → i ≠ 5 →
      (((S i).val / 5 : ℕ) : ZMod 5) = ((i.val % 3 + 1 : ℕ) : ZMod 5)) :
    ¬ HasConsecutiveWeightedZeroSumSubseq (unitSquareSet 25) S := by
  rw [hasConsecutiveWeightedZeroSumSubseq_iff]
  rintro ⟨s, t, hst, hw⟩
  obtain ⟨b, hb⟩ := (exists_unitSquareWeightedSum_zero_twentyFive_iff _ _).mp hw
  by_cases hu : (2 : Fin 8) ∈ Finset.Icc s t ∨ (5 : Fin 8) ∈ Finset.Icc s t
  · have hn : ¬ ∀ j ∈ Finset.Icc s t, (ZMod.cast (S j) : ZMod 5) = 0 := by
      intro hz
      rcases hu with h₂ | h₅
      · have h := hz 2 h₂
        rw [hred, ite_eq_left rfl] at h
        exact (by decide : (1 : ZMod 5) ≠ 0) h
      · have h := hz 5 h₅
        rw [hred, ite_eq_right (by decide : (5 : Fin 8) ≠ 2), ite_eq_left rfl] at h
        exact (by decide : (2 : ZMod 5) ≠ 0) h
    simp only [ite_eq_right hn] at hb
    exact sum_signs_ne_zero_of_one_two _ _ 2 5 (by decide) hu (fun i _ => hred i) b hb
  · have havoid (i : Fin 8) (hi : i ∈ Finset.Icc s t) : i ≠ 2 ∧ i ≠ 5 :=
      ⟨fun h => hu (Or.inl (h ▸ hi)), fun h => hu (Or.inr (h ▸ hi))⟩
    have hz (i : Fin 8) (hi : i ∈ Finset.Icc s t) : (ZMod.cast (S i) : ZMod 5) = 0 := by
      obtain ⟨h₂, h₅⟩ := havoid i hi
      rw [hred, ite_eq_right h₂, ite_eq_right h₅]
    simp only [ite_eq_left hz] at hb
    -- An interval avoiding both units lies in one of the three adjacent pairs.
    have h₂ : ¬(s.val ≤ 2 ∧ 2 ≤ t.val) := fun h => hu (Or.inl (Finset.mem_Icc.mpr h))
    have h₅ : ¬(s.val ≤ 5 ∧ 5 ≤ t.val) := fun h => hu (Or.inr (Finset.mem_Icc.mpr h))
    let x : Fin 8 := ⟨3 * (s.val / 3), by omega⟩
    let y : Fin 8 := ⟨3 * (s.val / 3) + 1, by omega⟩
    have hxy : x ≠ y := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [x, y] at hv
      omega
    have hpair (i : Fin 8) (hi : i ∈ Finset.Icc s t) : i = x ∨ i = y := by
      obtain ⟨hsi, hit⟩ := Finset.mem_Icc.mp hi
      have hsiv : s.val ≤ i.val := hsi
      have hitv : i.val ≤ t.val := hit
      have hv : i.val = x.val ∨ i.val = y.val := by
        dsimp [x, y]
        omega
      exact hv.imp Fin.ext Fin.ext
    have hss : s ∈ Finset.Icc s t := Finset.mem_Icc.mpr ⟨le_rfl, hst⟩
    have hmem : x ∈ Finset.Icc s t ∨ y ∈ Finset.Icc s t := by
      rcases hpair s hss with hs | hs
      · exact Or.inl (hs ▸ hss)
      · exact Or.inr (hs ▸ hss)
    refine sum_signs_ne_zero_of_one_two _ _ x y hxy hmem (fun i hi => ?_) b hb
    have hₓ : x.val % 3 = 0 := by dsimp [x]; omega
    have hᵧ : y.val % 3 = 1 := by dsimp [y]; omega
    change (((S i).val / 5 : ℕ) : ZMod 5) = if i = x then 1 else if i = y then 2 else 0
    rw [hquot i (havoid i hi).1 (havoid i hi).2]
    rcases hpair i hi with rfl | rfl
    · simp [hₓ]
    · simp [hᵧ, hxy.symm]

private def badEight : Fin 8 → ZMod 25 := ![5, 10, 1, 5, 10, 2, 5, 10]

private theorem no_unitSquareWeightedBlock_eight :
    ¬HasConsecutiveWeightedZeroSumSubseq (unitSquareSet 25) badEight := by
  apply not_hasConsecutiveUnitSquareWeightedZeroSum_of_separated_pairs
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

private theorem not_forces_unitSquares_before_nine (k : ℕ) (hk : k ≤ 8) :
    k ∉ weightedConsecutiveDefiningSet 25 (unitSquareSet 25) := by
  intro h
  let e : Fin k ↪ Fin 8 := Fin.castLEEmb hk
  obtain ⟨s, t, hst, a, ha, hsum⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp
    ((mem_weightedConsecutiveDefiningSet.mp h).2 fun i => badEight (e i))
  let w (i : Fin 8) := if hi : i.val < k then a ⟨i.val, hi⟩ else 1
  have hw (i : Fin k) : w (e i) = a i := by simp [w, e, i.isLt]
  have hI : (Icc s t).map e = Icc (e s) (e t) := Fin.map_castLEEmb_Icc s t hk
  apply no_unitSquareWeightedBlock_eight
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨e s, e t, hst, w, ?_, ?_⟩
  · rw [← hI]
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    rw [hw]
    exact ha j hj
  · simpa only [← hI, sum_map, hw] using hsum

/-- **Unit-square-weighted consecutive constant modulo 25 equals nine.** Let $U(25)^2$ be the set
of squares of units of $\mathbb{Z}_{25} = \mathbb{Z}/25\mathbb{Z}$. Some positive length $k$ has the
property that every sequence of $k$ elements of $\mathbb{Z}_{25}$ has a nonempty block of
consecutive terms with a $U(25)^2$-weighted sum equal to zero, and the least such length, the
$U(25)^2$-weighted consecutive constant $C_{U(25)^2}$ of $\mathbb{Z}_{25}$, equals $9$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 30. -/
public theorem weightedConsecutiveConstant_unitSquares_twentyFive :
    (weightedConsecutiveDefiningSet 25 (unitSquareSet 25)).Nonempty ∧
      weightedConsecutiveConstant 25 (unitSquareSet 25) = 9 := by
  have h9 : 9 ∈ weightedConsecutiveDefiningSet 25 (unitSquareSet 25) :=
    mem_weightedConsecutiveDefiningSet.mpr ⟨by decide, unitSquareWeightedBlock_nine⟩
  refine ⟨⟨9, h9⟩, (weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mpr ⟨h9, ?_⟩⟩
  intro k hk
  by_contra! hlt
  exact not_forces_unitSquares_before_nine k (by omega) hk

end MetaMathlibExt
