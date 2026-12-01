/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import Mathlib.Data.ZMod.Units

/-!
# Reducing unit-square-weighted sums modulo 25

A unit-square-weighted zero sum on a finite set of terms modulo $25$ can be tested
with signs modulo $5$. If all terms are multiples of $5$, use their quotients.
Otherwise, use their residues and adjust the weight of one unit to lift the sum.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, pp. 1–16, Theorem 30 (p. 12).
* Santanu Mondal, Krishnendu Paul and Shameek Paul, *On a different weighted zero-sum constant*,
  Discrete Mathematics 346 (2023), Article 113350, Lemma 5 (division by a prime).
-/

namespace MetaMathlibExt

private abbrev reduce25 : ZMod 25 →+* ZMod 5 := ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)

private theorem unitSquareSet_twentyFive_residues (x : ZMod 25) :
    x ∈ unitSquareSet 25 ↔ reduce25 x = 1 ∨ reduce25 x = -1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [map_pow]
    have : Fact (1 < 5) := ⟨by decide⟩
    have h : ∀ y : ZMod 5, y ≠ 0 → y ^ 2 = 1 ∨ y ^ 2 = -1 := by decide
    exact h _ (hu.map reduce25).ne_zero
  · intro hx
    have h : ∀ w : ZMod 25, reduce25 w = 1 ∨ reduce25 w = -1 →
        ∃ u : ZMod 25, u.val.Coprime 25 ∧ w = u ^ 2 := by decide
    obtain ⟨u, hu, heq⟩ := h x hx
    have hunit := (ZMod.isUnit_iff_coprime u.val 25).mpr hu
    rw [ZMod.natCast_zmod_val] at hunit
    exact ⟨u, hunit, heq⟩

private theorem isUnit_of_reduce25_ne_zero (x : ZMod 25) (hx : reduce25 x ≠ 0) : IsUnit x := by
  have h : ∀ y : ZMod 25, reduce25 y ≠ 0 → y.val.Coprime 25 := by decide
  have hunit := (ZMod.isUnit_iff_coprime x.val 25).mpr (h x hx)
  rwa [ZMod.natCast_zmod_val] at hunit

private theorem five_mul_eq_zero_iff_reduce25 (x : ZMod 25) :
    5 * x = 0 ↔ reduce25 x = 0 := by
  exact (show ∀ y : ZMod 25, 5 * y = 0 ↔ reduce25 y = 0 by decide) x

private theorem eq_five_mul_of_reduce25_eq_zero (x : ZMod 25) (hx : reduce25 x = 0) :
    x = 5 * ((x.val / 5 : ℕ) : ZMod 25) := by
  exact (show ∀ y : ZMod 25, reduce25 y = 0 → y = 5 * ((y.val / 5 : ℕ) : ZMod 25) by decide) x hx

private theorem reduce25_sign (b : Bool) :
    reduce25 (if b then -1 else 1) = (if b then -1 else 1) := by
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_one, map_neg]

private theorem sign_of_unitSquareSet (a : ZMod 25) (ha : a ∈ unitSquareSet 25) :
    (if decide (reduce25 a = -1) then (-1 : ZMod 5) else 1) = reduce25 a := by
  rcases (unitSquareSet_twentyFive_residues _).mp ha with h | h <;>
    simp [h, show (1 : ZMod 5) ≠ -1 by decide]

/-- **Signed criterion for a unit-square-weighted zero sum modulo $25$.** On any finite set of
indices of a sequence in $\mathbb{Z}/25\mathbb{Z}$, there is a zero sum with unit-square weights
if and only if a choice of signs makes the following sum zero modulo $5$: if every indexed
term is a multiple of $5$, take the signed sum of the quotients by $5$ of their representatives
in $\{0,\ldots,24\}$; otherwise, take the signed sum of the indexed terms' residues modulo $5$.
The signs are encoded by booleans, with `true` denoting $-1$ and `false` denoting $1$. -/
public theorem exists_unitSquareWeightedSum_zero_twentyFive_iff {ι : Type*}
    (J : Finset ι) (S : ι → ZMod 25) :
    (∃ a : ι → ZMod 25, (∀ i ∈ J, a i ∈ unitSquareSet 25) ∧
      ∑ i ∈ J, a i * S i = 0) ↔
    ∃ b : ι → Bool, ∑ i ∈ J, (if b i then (-1 : ZMod 5) else 1) *
      (if ∀ j ∈ J, (ZMod.cast (S j) : ZMod 5) = 0 then (((S i).val / 5 : ℕ) : ZMod 5)
        else ZMod.cast (S i)) = 0 := by
  change _ ↔ ∃ b : ι → Bool, ∑ i ∈ J, (if b i then (-1 : ZMod 5) else 1) *
    (if ∀ j ∈ J, reduce25 (S j) = 0 then (((S i).val / 5 : ℕ) : ZMod 5) else reduce25 (S i)) = 0
  classical
  by_cases hnonunits : ∀ i ∈ J, reduce25 (S i) = 0
  · simp only [ite_eq_left hnonunits]
    have hdiv (a : ι → ZMod 25) :
        (∑ i ∈ J, a i * S i = 0) ↔
          ∑ i ∈ J, reduce25 (a i) * ((S i).val / 5 : ℕ) = 0 := by
      have heq : ∑ i ∈ J, a i * S i = 5 * ∑ i ∈ J, a i * ((S i).val / 5 : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        calc
          a i * S i = a i * (5 * ((S i).val / 5 : ℕ)) :=
            congrArg (a i * ·) (eq_five_mul_of_reduce25_eq_zero (S i) (hnonunits i hi))
          _ = 5 * (a i * ((S i).val / 5 : ℕ)) := mul_left_comm _ _ _
      rw [heq, five_mul_eq_zero_iff_reduce25, map_sum]
      simp only [map_mul, map_natCast]
    constructor
    · rintro ⟨a, ha, hsum⟩
      refine ⟨fun i => decide (reduce25 (a i) = -1), ?_⟩
      rw [← (hdiv a).mp hsum]
      exact Finset.sum_congr rfl fun i hi => by rw [sign_of_unitSquareSet _ (ha i hi)]
    · rintro ⟨b, hb⟩
      let a (i : ι) : ZMod 25 := if b i then -1 else 1
      refine ⟨a, fun i _ => (unitSquareSet_twentyFive_residues _).mpr ?_, (hdiv a).mpr ?_⟩
      · change reduce25 (if b i then -1 else 1) = 1 ∨ reduce25 (if b i then -1 else 1) = -1
        rw [reduce25_sign]
        cases b i <;> simp
      · simpa only [a, reduce25_sign] using hb
  · simp only [ite_eq_right hnonunits]
    constructor
    · rintro ⟨a, ha, hsum⟩
      have hred : ∑ i ∈ J, reduce25 (a i) * reduce25 (S i) = 0 := by
        simpa only [map_sum, map_mul, map_zero] using congrArg reduce25 hsum
      refine ⟨fun i => decide (reduce25 (a i) = -1), ?_⟩
      rw [← hred]
      exact Finset.sum_congr rfl fun i hi => by rw [sign_of_unitSquareSet _ (ha i hi)]
    · rintro ⟨b, hb⟩
      push Not at hnonunits
      obtain ⟨j, hj, hjne⟩ := hnonunits
      obtain ⟨u, hu⟩ := isUnit_of_reduce25_ne_zero (S j) hjne
      let a (i : ι) : ZMod 25 := if b i then -1 else 1
      let z := ∑ i ∈ J, a i * S i
      have hz : reduce25 z = 0 := by
        simpa only [z, map_sum, map_mul, a, reduce25_sign] using hb
      let w (i : ι) := a i - if i = j then z * (↑u⁻¹ : ZMod 25) else 0
      refine ⟨w, fun i _ => (unitSquareSet_twentyFive_residues _).mpr ?_, ?_⟩
      · have hw : reduce25 (w i) = reduce25 (a i) := by
          by_cases hi : i = j
          · simp only [w, ite_eq_left hi, map_sub, map_mul, hz, zero_mul, sub_zero]
          · simp only [w, ite_eq_right hi, sub_zero]
        rw [hw]
        change reduce25 (if b i then -1 else 1) = 1 ∨ reduce25 (if b i then -1 else 1) = -1
        rw [reduce25_sign]
        cases b i <;> simp
      · simp only [w, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          hj, ite_true, ← hu, mul_assoc, Units.inv_mul, mul_one, z, sub_self]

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

/-- **An eight-term obstruction from separated pairs modulo $25$.** Suppose the residues modulo
$5$ of a sequence of length eight are $1$ at index $2$, $2$ at index $5$, and zero elsewhere
(indices start at zero). If the quotients by $5$ at the other indices are three copies of
$(1,2)$ modulo $5$, then the sequence has no unit-square-weighted consecutive zero sum. -/
public theorem not_hasConsecutiveUnitSquareWeightedZeroSum_of_separated_pairs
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

end MetaMathlibExt
