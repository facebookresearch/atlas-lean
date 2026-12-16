/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.SumSquares.RepresentationCount
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Set.Card
import MathlibExt.NumberTheory.ArithmeticFunction.FourTriangularNumbers

/-!
# Jacobi’s four-square formula

For positive $n$, the number of ordered signed representations of $n$ by four squares is eight
times the sum of its divisors not divisible by four. At odd norms, rotations by Hurwitz units
relate the integral and half-integral coordinates. Doubling the norm exchanges the whole Hurwitz
fiber with an integral fiber. These two steps also give the even-argument divisor formula.

## References

* H. S. Bal and G. Bhatnagar, [*Glaisher’s Divisors and Infinite Products*](https://cs.uwaterloo.ca/journals/JIS/VOL27/Bhatnagar/bhat4.pdf),
  Journal of Integer Sequences 27 (2024), article 24.1.6, equation (32), p. 11.
* M. Asada et al., [*Avoiding 3-Term Geometric Progressions in Hurwitz Quaternions*](https://arxiv.org/pdf/1807.07605),
  §2, Lemma 1, p. 4, for the Hurwitz norm count.
-/

namespace SumSquares

set_option quotPrecheck false in
/-- The Hurwitz order: quaternions with all coordinates in `ℤ` or all in `ℤ + 1/2`. -/
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)

private def integral (q : Quaternion ℚ) : Prop :=
  ∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)

private def halfIntegral (q : Quaternion ℚ) : Prop :=
  ∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2

private def intFiber (N : ℕ) : Set (Quaternion ℚ) :=
  {q | integral q ∧ Quaternion.normSq q = (N : ℚ)}

private def halfFiber (N : ℕ) : Set (Quaternion ℚ) :=
  {q | halfIntegral q ∧ Quaternion.normSq q = (N : ℚ)}

private def hurwitzFiber (N : ℕ) : Set (Quaternion ℚ) :=
  {q | q ∈ 𝐇 ∧ Quaternion.normSq q = (N : ℚ)}

private lemma integral_not_half (q : Quaternion ℚ) (hi : integral q) :
    ¬ halfIntegral q := by
  rintro ⟨a, b, c, d, ha, hb, hc, hd⟩
  obtain ⟨a', b', c', d', ha', hb', hc', hd'⟩ := hi
  have h : (2 * a' : ℤ) = 2 * a + 1 := by
    exact_mod_cast (by linarith [ha, ha'] : (2 : ℚ) * a' = 2 * a + 1)
  omega

private lemma half_norm_odd (N : ℕ) (q : Quaternion ℚ) (hq : q ∈ halfFiber N) :
    Odd N := by
  obtain ⟨⟨a, b, c, d, ha, hb, hc, hd⟩, hn⟩ := hq
  have hz : a ^ 2 + a + (b ^ 2 + b) + (c ^ 2 + c) + (d ^ 2 + d) + 1 = (N : ℤ) := by
    exact_mod_cast (by
      rw [Quaternion.normSq_def', ha, hb, hc, hd] at hn
      nlinarith : (a : ℚ) ^ 2 + a + (b ^ 2 + b) + (c ^ 2 + c) + (d ^ 2 + d) + 1 = N)
  have ha2 := Int.sq_emod_two a
  have hb2 := Int.sq_emod_two b
  have hc2 := Int.sq_emod_two c
  have hd2 := Int.sq_emod_two d
  have hn : N % 2 = 1 := by omega
  exact Nat.odd_iff.mpr hn

private lemma int_sum_odd (N : ℕ) (hN : Odd N) (a b c d : ℤ)
    (hn : (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = N) :
    (a + b + c + d) % 2 = 1 := by
  have hz : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (N : ℤ) := by exact_mod_cast hn
  have ha2 := Int.sq_emod_two a
  have hb2 := Int.sq_emod_two b
  have hc2 := Int.sq_emod_two c
  have hd2 := Int.sq_emod_two d
  have ho := Nat.odd_iff.mp hN
  omega

private def intQuaternion (x : Fin 4 → ℤ) : Quaternion ℚ :=
  ⟨x 0, x 1, x 2, x 3⟩

private lemma intFiber_eq_image (N : ℕ) :
    intFiber N = intQuaternion '' SumSquares.solutions 4 N := by
  ext q
  constructor
  · rintro ⟨⟨a, b, c, d, ha, hb, hc, hd⟩, hn⟩
    refine ⟨![a, b, c, d], ?_, ?_⟩
    · change dotProduct ![a, b, c, d] ![a, b, c, d] = (N : ℤ)
      rw [dotProduct, Fin.sum_univ_four]
      dsimp
      have hr : (a : ℚ) * a + b * b + c * c + d * d = N := by
        rw [Quaternion.normSq_def', ha, hb, hc, hd] at hn
        simpa only [pow_two] using hn
      exact_mod_cast hr
    · exact Quaternion.ext _ _ ha.symm hb.symm hc.symm hd.symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x 0, x 1, x 2, x 3, rfl, rfl, rfl, rfl⟩, ?_⟩
    have hn := SumSquares.mem_solutions.mp hx
    rw [dotProduct, Fin.sum_univ_four] at hn
    simpa [Quaternion.normSq_def', intQuaternion, pow_two] using
      (show ((x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 : ℤ) : ℚ) = N from
        by exact_mod_cast hn)

private lemma intFiber_finite (N : ℕ) : (intFiber N).Finite := by
  rw [intFiber_eq_image]
  exact (SumSquares.solutions_finite 4 N).image intQuaternion

private lemma fiber_union (N : ℕ) :
    hurwitzFiber N = intFiber N ∪ halfFiber N := by
  ext q
  simp only [hurwitzFiber, intFiber, halfFiber, Set.mem_ofPred_eq, Set.mem_union]
  exact or_and_right

private lemma fiber_disjoint (N : ℕ) : Disjoint (intFiber N) (halfFiber N) := by
  apply Set.disjoint_left.mpr
  intro q hi hh
  exact integral_not_half q hi.1 hh.1

private lemma odd_divisors_double (N : ℕ) (hN : 0 < N) :
    (2 * N).divisors.filter Odd = N.divisors.filter Odd := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, ho⟩
    exact ⟨⟨ho.coprime_two_right.dvd_mul_left.mp hd, by omega⟩, ho⟩
  · rintro ⟨⟨hd, _⟩, ho⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, ho⟩

private def signedCoord (s : Bool) (k : ℕ) : ℚ :=
  if s then (k : ℚ) + 1 / 2 else -((k : ℚ) + 1 / 2)

private lemma signedCoord_sq (s : Bool) (k : ℕ) :
    signedCoord s k ^ 2 = 2 * (k * (k + 1) / 2 : ℕ) + 1 / 4 := by
  rw [Nat.cast_div_charZero (Nat.two_dvd_mul_add_one k)]
  cases s <;> simp only [signedCoord, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring

private lemma signedCoord_half (s : Bool) (k : ℕ) :
    ∃ a : ℤ, signedCoord s k = (a : ℚ) + 1 / 2 := by
  cases s
  · refine ⟨-(k : ℤ) - 1, ?_⟩
    simp [signedCoord]
    ring
  · exact ⟨k, by simp [signedCoord]⟩

private lemma signedCoord_injective (s t : Bool) (k l : ℕ)
    (h : signedCoord s k = signedCoord t l) : s = t ∧ k = l := by
  cases s <;> cases t
  · refine ⟨rfl, ?_⟩
    exact_mod_cast (by simpa [signedCoord] using h : (k : ℚ) = l)
  · simp only [signedCoord, Bool.false_eq_true, ↓reduceIte] at h
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    have hl : (0 : ℚ) ≤ l := Nat.cast_nonneg l
    exfalso
    linarith
  · simp only [signedCoord, Bool.false_eq_true, ↓reduceIte] at h
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    have hl : (0 : ℚ) ≤ l := Nat.cast_nonneg l
    exfalso
    linarith
  · refine ⟨rfl, ?_⟩
    exact_mod_cast (by simpa [signedCoord] using h : (k : ℚ) = l)

private lemma signedCoord_surjective (a : ℤ) :
    ∃ s : Bool, ∃ k : ℕ, signedCoord s k = (a : ℚ) + 1 / 2 := by
  by_cases ha : 0 ≤ a
  · have ht : (a.toNat : ℚ) = (a : ℚ) := by exact_mod_cast Int.toNat_of_nonneg ha
    exact ⟨true, a.toNat, by simp [signedCoord, ht]⟩
  · have hb : 0 ≤ -a - 1 := by omega
    have ht : ((-a - 1).toNat : ℚ) = (-a - 1 : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg hb
    refine ⟨false, (-a - 1).toNat, ?_⟩
    simp only [signedCoord, Bool.false_eq_true, ↓reduceIte, ht,
      Int.cast_sub, Int.cast_neg, Int.cast_one]
    ring

private def triangularTuples (j : ℕ) :=
  {t : Fin 4 → Fin (j + 1) // ∑ i, (t i).val * ((t i).val + 1) / 2 = j}

private def signedQuaternion (j : ℕ)
    (p : (Fin 4 → Bool) × triangularTuples j) : Quaternion ℚ :=
  ⟨signedCoord (p.1 0) (p.2.1 0).val, signedCoord (p.1 1) (p.2.1 1).val,
    signedCoord (p.1 2) (p.2.1 2).val, signedCoord (p.1 3) (p.2.1 3).val⟩

private lemma signedQuaternion_mem (j : ℕ)
    (p : (Fin 4 → Bool) × triangularTuples j) :
    signedQuaternion j p ∈ halfFiber (2 * j + 1) := by
  obtain ⟨a, ha⟩ := signedCoord_half (p.1 0) (p.2.1 0).val
  obtain ⟨b, hb⟩ := signedCoord_half (p.1 1) (p.2.1 1).val
  obtain ⟨c, hc⟩ := signedCoord_half (p.1 2) (p.2.1 2).val
  obtain ⟨d, hd⟩ := signedCoord_half (p.1 3) (p.2.1 3).val
  refine ⟨⟨a, b, c, d, ha, hb, hc, hd⟩, ?_⟩
  have ht := p.2.2
  rw [Fin.sum_univ_four] at ht
  have htq : ((p.2.1 0).val * ((p.2.1 0).val + 1) / 2 : ℕ) +
      ((p.2.1 1).val * ((p.2.1 1).val + 1) / 2 : ℕ) +
      ((p.2.1 2).val * ((p.2.1 2).val + 1) / 2 : ℕ) +
      ((p.2.1 3).val * ((p.2.1 3).val + 1) / 2 : ℕ) = j := ht
  have hcast := congrArg (fun x : ℕ => (x : ℚ)) htq
  push_cast at hcast ⊢
  simp only [Quaternion.normSq_def', signedQuaternion, signedCoord_sq]
  linarith

private lemma signedQuaternion_injective (j : ℕ) :
    Function.Injective (signedQuaternion j) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  have h0 := signedCoord_injective (s 0) (s' 0) (t.1 0).val (t'.1 0).val
    (congrArg (fun x : Quaternion ℚ => x.re) h)
  have h1 := signedCoord_injective (s 1) (s' 1) (t.1 1).val (t'.1 1).val
    (congrArg (fun x : Quaternion ℚ => x.imI) h)
  have h2 := signedCoord_injective (s 2) (s' 2) (t.1 2).val (t'.1 2).val
    (congrArg (fun x : Quaternion ℚ => x.imJ) h)
  have h3 := signedCoord_injective (s 3) (s' 3) (t.1 3).val (t'.1 3).val
    (congrArg (fun x : Quaternion ℚ => x.imK) h)
  apply Prod.ext
  · funext i
    fin_cases i
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact h3.1
  · apply Subtype.ext
    funext i
    apply Fin.ext
    fin_cases i
    · exact h0.2
    · exact h1.2
    · exact h2.2
    · exact h3.2

private lemma signedQuaternion_surjective (j : ℕ) (q : Quaternion ℚ)
    (hq : q ∈ halfFiber (2 * j + 1)) :
    ∃ p, signedQuaternion j p = q := by
  obtain ⟨⟨a, b, c, d, ha, hb, hc, hd⟩, hn⟩ := hq
  obtain ⟨sa, ka, hka⟩ := signedCoord_surjective a
  obtain ⟨sb, kb, hkb⟩ := signedCoord_surjective b
  obtain ⟨sc, kc, hkc⟩ := signedCoord_surjective c
  obtain ⟨sd, kd, hkd⟩ := signedCoord_surjective d
  have hs : ka * (ka + 1) / 2 + kb * (kb + 1) / 2 +
      kc * (kc + 1) / 2 + kd * (kd + 1) / 2 = j := by
    rw [Quaternion.normSq_def', ha, hb, hc, hd, ← hka, ← hkb, ← hkc, ← hkd,
      signedCoord_sq, signedCoord_sq, signedCoord_sq, signedCoord_sq] at hn
    have hcast : ((ka * (ka + 1) / 2 + kb * (kb + 1) / 2 +
        kc * (kc + 1) / 2 + kd * (kd + 1) / 2 : ℕ) : ℚ) = j := by
      push_cast
      push_cast at hn
      linarith
    exact_mod_cast hcast
  have bound (k : ℕ) : k ≤ k * (k + 1) / 2 := by
    have h := Nat.two_dvd_mul_add_one k
    have he := Nat.div_mul_cancel h
    by_cases hk : k = 0
    · simp [hk]
    · have hk1 : 1 ≤ k := by omega
      have hkk := Nat.mul_le_mul_left k hk1
      nlinarith
  have haB : ka < j + 1 := by have h := bound ka; omega
  have hbB : kb < j + 1 := by have h := bound kb; omega
  have hcB : kc < j + 1 := by have h := bound kc; omega
  have hdB : kd < j + 1 := by have h := bound kd; omega
  let t : triangularTuples j :=
    ⟨![⟨ka, haB⟩, ⟨kb, hbB⟩, ⟨kc, hcB⟩, ⟨kd, hdB⟩], by
      rw [Fin.sum_univ_four]
      exact hs⟩
  refine ⟨(![sa, sb, sc, sd], t), ?_⟩
  exact Quaternion.ext _ _ (hka.trans ha.symm) (hkb.trans hb.symm)
    (hkc.trans hc.symm) (hkd.trans hd.symm)

open scoped Classical in
private lemma halfFiber_count (j : ℕ) :
    (halfFiber (2 * j + 1)).ncard = 16 * ∑ d ∈ (2 * j + 1).divisors, d := by
  let : Fintype (triangularTuples j) := by unfold triangularTuples; infer_instance
  let A := (Fin 4 → Bool) × triangularTuples j
  have he : (halfFiber (2 * j + 1)) = Set.range (signedQuaternion j) := by
    ext q
    exact ⟨signedQuaternion_surjective j q, by
      rintro ⟨p, rfl⟩
      exact signedQuaternion_mem j p⟩
  rw [he, ← Set.image_univ, Set.ncard_image_of_injective _ (signedQuaternion_injective j)]
  have hc : (Set.univ : Set A).ncard = Fintype.card A := by
    simp only [Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hc, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  change 2 ^ 4 * Fintype.card (triangularTuples j) = _
  unfold triangularTuples
  rw [MetaMathlibExt.four_triangular_numbers_eq_divisor_sum]
  norm_num

private def hurwitzUnit : Quaternion ℚ := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

private lemma hurwitzUnit_norm : Quaternion.normSq hurwitzUnit = 1 := by
  norm_num [Quaternion.normSq_def', hurwitzUnit]

private lemma hurwitzUnit_cube : hurwitzUnit ^ 3 = -1 := by
  apply Quaternion.ext <;> norm_num [hurwitzUnit, pow_succ, pow_two]

private lemma hurwitzUnit_right_inverse : -(hurwitzUnit ^ 2) * hurwitzUnit = 1 := by
  rw [neg_mul, ← pow_succ, hurwitzUnit_cube, neg_neg]

private lemma hurwitzUnit_injective :
    Function.Injective (fun q : Quaternion ℚ => hurwitzUnit * q) := by
  intro q r h
  have he := congrArg (fun x => -(hurwitzUnit ^ 2) * x) h
  simpa only [← mul_assoc, hurwitzUnit_right_inverse, one_mul] using he

private lemma hurwitzUnit_sq_injective :
    Function.Injective (fun q : Quaternion ℚ => hurwitzUnit ^ 2 * q) := by
  intro q r h
  apply hurwitzUnit_injective
  apply hurwitzUnit_injective
  simpa only [pow_two, mul_assoc] using h

private lemma half_cast_coord (z : ℤ) (e : ℤ) (he : z % 2 = e) :
    (z : ℚ) / 2 = (z / 2 : ℤ) + (e : ℚ) / 2 := by
  have h : ((z % 2 : ℤ) : ℚ) + ((z / 2 : ℤ) : ℚ) * 2 = z := by
    exact_mod_cast Int.emod_add_ediv_mul z 2
  rw [he] at h
  linarith

private lemma halved_integral (a b c d : ℤ)
    (ha : a % 2 = 0) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 0) :
    integral ⟨(a : ℚ) / 2, (b : ℚ) / 2, (c : ℚ) / 2, (d : ℚ) / 2⟩ := by
  refine ⟨a / 2, b / 2, c / 2, d / 2, ?_, ?_, ?_, ?_⟩
  · simpa using half_cast_coord a 0 ha
  · simpa using half_cast_coord b 0 hb
  · simpa using half_cast_coord c 0 hc
  · simpa using half_cast_coord d 0 hd

private lemma halved_halfIntegral (a b c d : ℤ)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1) (hd : d % 2 = 1) :
    halfIntegral ⟨(a : ℚ) / 2, (b : ℚ) / 2, (c : ℚ) / 2, (d : ℚ) / 2⟩ := by
  refine ⟨a / 2, b / 2, c / 2, d / 2, ?_, ?_, ?_, ?_⟩
  · simpa using half_cast_coord a 1 ha
  · simpa using half_cast_coord b 1 hb
  · simpa using half_cast_coord c 1 hc
  · simpa using half_cast_coord d 1 hd

private lemma unit_times_integral (q : Quaternion ℚ) (a b c d : ℤ)
    (ha : q.re = a) (hb : q.imI = b) (hc : q.imJ = c) (hd : q.imK = d) :
    hurwitzUnit * q =
      ⟨((a - b - c - d : ℤ) : ℚ) / 2, ((a + b - c + d : ℤ) : ℚ) / 2,
        ((a + b + c - d : ℤ) : ℚ) / 2, ((a - b + c + d : ℤ) : ℚ) / 2⟩ := by
  apply Quaternion.ext <;> simp [hurwitzUnit, ha, hb, hc, hd] <;> ring

private lemma unit_sq_times_integral (q : Quaternion ℚ) (a b c d : ℤ)
    (ha : q.re = a) (hb : q.imI = b) (hc : q.imJ = c) (hd : q.imK = d) :
    hurwitzUnit ^ 2 * q =
      ⟨((-a - b - c - d : ℤ) : ℚ) / 2, ((a - b - c + d : ℤ) : ℚ) / 2,
        ((a + b - c - d : ℤ) : ℚ) / 2, ((a - b + c - d : ℤ) : ℚ) / 2⟩ := by
  apply Quaternion.ext <;> simp [hurwitzUnit, pow_two, ha, hb, hc, hd] <;> ring

private lemma unit_times_half (q : Quaternion ℚ) (a b c d : ℤ)
    (ha : q.re = (a : ℚ) + 1 / 2) (hb : q.imI = (b : ℚ) + 1 / 2)
    (hc : q.imJ = (c : ℚ) + 1 / 2) (hd : q.imK = (d : ℚ) + 1 / 2) :
    hurwitzUnit * q =
      ⟨((a - b - c - d - 1 : ℤ) : ℚ) / 2, ((a + b - c + d + 1 : ℤ) : ℚ) / 2,
        ((a + b + c - d + 1 : ℤ) : ℚ) / 2, ((a - b + c + d + 1 : ℤ) : ℚ) / 2⟩ := by
  apply Quaternion.ext <;> simp [hurwitzUnit, ha, hb, hc, hd] <;> ring

private lemma unit_sq_times_half (q : Quaternion ℚ) (a b c d : ℤ)
    (ha : q.re = (a : ℚ) + 1 / 2) (hb : q.imI = (b : ℚ) + 1 / 2)
    (hc : q.imJ = (c : ℚ) + 1 / 2) (hd : q.imK = (d : ℚ) + 1 / 2) :
    hurwitzUnit ^ 2 * q =
      ⟨((-a - b - c - d - 2 : ℤ) : ℚ) / 2, ((a - b - c + d : ℤ) : ℚ) / 2,
        ((a + b - c - d : ℤ) : ℚ) / 2, ((a - b + c - d : ℤ) : ℚ) / 2⟩ := by
  apply Quaternion.ext <;> simp [hurwitzUnit, pow_two, ha, hb, hc, hd] <;> ring

private lemma unit_images_half (N : ℕ) (hN : Odd N) (q : Quaternion ℚ)
    (hq : q ∈ intFiber N) :
    hurwitzUnit * q ∈ halfFiber N ∧ hurwitzUnit ^ 2 * q ∈ halfFiber N := by
  obtain ⟨⟨a, b, c, d, ha, hb, hc, hd⟩, hn⟩ := hq
  have hs : (a + b + c + d) % 2 = 1 := by
    apply int_sum_odd N hN
    simpa only [Quaternion.normSq_def', ha, hb, hc, hd] using hn
  constructor
  · refine ⟨?_, ?_⟩
    · rw [unit_times_integral q a b c d ha hb hc hd]
      apply halved_halfIntegral <;> omega
    · rw [map_mul, hurwitzUnit_norm, one_mul, hn]
  · refine ⟨?_, ?_⟩
    · rw [unit_sq_times_integral q a b c d ha hb hc hd]
      apply halved_halfIntegral <;> omega
    · rw [map_mul, map_pow, hurwitzUnit_norm, one_pow, one_mul, hn]

private lemma half_rotation_integral (q : Quaternion ℚ) (hq : halfIntegral q) :
    integral (hurwitzUnit * q) ∨ integral (hurwitzUnit ^ 2 * q) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd⟩ := hq
  by_cases hs : (a + b + c + d) % 2 = 1
  · left
    rw [unit_times_half q a b c d ha hb hc hd]
    apply halved_integral <;> omega
  · right
    rw [unit_sq_times_half q a b c d ha hb hc hd]
    apply halved_integral <;> omega

private lemma intFiber_neg (N : ℕ) (q : Quaternion ℚ) (hq : q ∈ intFiber N) :
    -q ∈ intFiber N := by
  obtain ⟨⟨a, b, c, d, ha, hb, hc, hd⟩, hn⟩ := hq
  refine ⟨⟨-a, -b, -c, -d, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [ha]
  · simp [hb]
  · simp [hc]
  · simp [hd]
  · simpa [Quaternion.normSq_def'] using hn

private lemma halfFiber_eq_unit_images (N : ℕ) (hN : Odd N) :
    halfFiber N = (fun q => hurwitzUnit * q) '' intFiber N ∪
      (fun q => hurwitzUnit ^ 2 * q) '' intFiber N := by
  ext q
  constructor
  · intro hq
    rcases half_rotation_integral q hq.1 with hi | hi
    · right
      refine ⟨-(hurwitzUnit * q), intFiber_neg N _ ⟨hi, ?_⟩, ?_⟩
      · rw [map_mul, hurwitzUnit_norm, one_mul]
        exact hq.2
      · change hurwitzUnit ^ 2 * -(hurwitzUnit * q) = q
        rw [mul_neg, ← mul_assoc, ← pow_succ, hurwitzUnit_cube, neg_one_mul, neg_neg]
    · left
      refine ⟨-(hurwitzUnit ^ 2 * q), intFiber_neg N _ ⟨hi, ?_⟩, ?_⟩
      · rw [map_mul, map_pow, hurwitzUnit_norm, one_pow, one_mul]
        exact hq.2
      · change hurwitzUnit * -(hurwitzUnit ^ 2 * q) = q
        rw [mul_neg, ← mul_assoc, ← pow_succ', hurwitzUnit_cube, neg_one_mul, neg_neg]
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact (unit_images_half N hN r hr).1
    · exact (unit_images_half N hN r hr).2

private lemma unit_images_disjoint (N : ℕ) (hN : Odd N) :
    Disjoint ((fun q => hurwitzUnit * q) '' intFiber N)
      ((fun q => hurwitzUnit ^ 2 * q) '' intFiber N) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨r, hr, he⟩ ⟨s, hs, he'⟩
  have h : r = hurwitzUnit * s := by
    apply hurwitzUnit_injective
    simpa only [pow_two, mul_assoc] using he.trans he'.symm
  exact integral_not_half r hr.1 (h ▸ (unit_images_half N hN s hs).1.1)

private lemma half_count_eq_twice (N : ℕ) (ho : Odd N) :
    (halfFiber N).ncard = 2 * (intFiber N).ncard := by
  have hi := intFiber_finite N
  rw [halfFiber_eq_unit_images _ ho, Set.ncard_union_eq (unit_images_disjoint _ ho)
      (hi.image _) (hi.image _), Set.ncard_image_of_injective _ hurwitzUnit_injective,
      Set.ncard_image_of_injective _ hurwitzUnit_sq_injective]
  omega

private lemma fiber_count_odd (j : ℕ) :
    (hurwitzFiber (2 * j + 1)).ncard = 24 * ∑ d ∈ (2 * j + 1).divisors, d := by
  have ho : Odd (2 * j + 1) := ⟨j, by omega⟩
  have hi := intFiber_finite (2 * j + 1)
  have hf : (halfFiber (2 * j + 1)).Finite := by
    rw [halfFiber_eq_unit_images _ ho]
    exact (hi.image _).union (hi.image _)
  have hc := half_count_eq_twice (2 * j + 1) ho
  have hu : (hurwitzFiber (2 * j + 1)).ncard =
      (intFiber (2 * j + 1)).ncard + (halfFiber (2 * j + 1)).ncard := by
    rw [fiber_union, Set.ncard_union_eq (fiber_disjoint _) hi hf]
  have ht := halfFiber_count j
  omega

private def doubleQuaternion (q : Quaternion ℚ) : Quaternion ℚ :=
  ⟨q.re - q.imI, q.re + q.imI, q.imJ + q.imK, q.imK - q.imJ⟩

private def halveQuaternion (q : Quaternion ℚ) : Quaternion ℚ :=
  ⟨(q.re + q.imI) / 2, (q.imI - q.re) / 2,
    (q.imJ - q.imK) / 2, (q.imJ + q.imK) / 2⟩

private lemma double_halve (q : Quaternion ℚ) :
    doubleQuaternion (halveQuaternion q) = q := by
  apply Quaternion.ext <;> simp [doubleQuaternion, halveQuaternion] <;> ring

private lemma halve_double (q : Quaternion ℚ) :
    halveQuaternion (doubleQuaternion q) = q := by
  apply Quaternion.ext <;> simp [doubleQuaternion, halveQuaternion] <;> ring

private lemma doubleQuaternion_norm (q : Quaternion ℚ) :
    Quaternion.normSq (doubleQuaternion q) = 2 * Quaternion.normSq q := by
  simp only [Quaternion.normSq_def', doubleQuaternion]
  ring

private lemma doubleQuaternion_integral (q : Quaternion ℚ) (hq : q ∈ 𝐇) :
    integral (doubleQuaternion q) := by
  rcases hq with ⟨a, b, c, d, ha, hb, hc, hd⟩ | ⟨a, b, c, d, ha, hb, hc, hd⟩
  · refine ⟨a - b, a + b, c + d, d - c, ?_, ?_, ?_, ?_⟩ <;>
      simp [doubleQuaternion, ha, hb, hc, hd]
  · refine ⟨a - b, a + b + 1, c + d + 1, d - c, ?_, ?_, ?_, ?_⟩ <;>
      simp [doubleQuaternion, ha, hb, hc, hd] <;> ring

private lemma halveQuaternion_hurwitz (N : ℕ) (q : Quaternion ℚ)
    (hq : q ∈ intFiber (2 * N)) : halveQuaternion q ∈ 𝐇 := by
  obtain ⟨⟨a, b, c, d, ha, hb, hc, hd⟩, hn⟩ := hq
  have hz : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (2 * N : ℕ) := by
    exact_mod_cast (by simpa only [Quaternion.normSq_def', ha, hb, hc, hd] using hn :
      (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (2 * N : ℕ))
  have ha2 := Int.sq_emod_two a
  have hb2 := Int.sq_emod_two b
  have hc2 := Int.sq_emod_two c
  have hd2 := Int.sq_emod_two d
  have he : halveQuaternion q =
      ⟨((a + b : ℤ) : ℚ) / 2, ((b - a : ℤ) : ℚ) / 2,
        ((c - d : ℤ) : ℚ) / 2, ((c + d : ℤ) : ℚ) / 2⟩ := by
    apply Quaternion.ext <;> simp [halveQuaternion, ha, hb, hc, hd]
  rw [he]
  by_cases hab : (a + b) % 2 = 0
  · apply Or.inl
    apply halved_integral <;> omega
  · apply Or.inr
    apply halved_halfIntegral <;> omega

private lemma intFiber_double_eq_image (N : ℕ) :
    intFiber (2 * N) = doubleQuaternion '' hurwitzFiber N := by
  ext q
  constructor
  · intro hq
    have hm : halveQuaternion q ∈ hurwitzFiber N := by
      refine ⟨halveQuaternion_hurwitz N q hq, ?_⟩
      have hn := doubleQuaternion_norm (halveQuaternion q)
      rw [double_halve, hq.2] at hn
      push_cast at hn
      linarith
    exact ⟨halveQuaternion q, hm, double_halve q⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨doubleQuaternion_integral r hr.1, ?_⟩
    rw [doubleQuaternion_norm, hr.2]
    push_cast
    rfl

private lemma fiber_count_double (N : ℕ) :
    (hurwitzFiber (2 * N)).ncard = (hurwitzFiber N).ncard := by
  have he : halfFiber (2 * N) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    have ho := half_norm_odd (2 * N) q hq
    have hn := Nat.odd_iff.mp ho
    omega
  rw [fiber_union, he, Set.union_empty, intFiber_double_eq_image]
  apply Set.ncard_image_of_injective
  exact Function.LeftInverse.injective halve_double

private lemma intFiber_ncard (n : ℕ) :
    (intFiber n).ncard = representationNumber 4 n := by
  have hinj : Function.Injective intQuaternion := by
    intro x y h
    funext i
    fin_cases i
    · apply Int.cast_injective (α := ℚ)
      exact congrArg (fun q : Quaternion ℚ ↦ q.re) h
    · apply Int.cast_injective (α := ℚ)
      exact congrArg (fun q : Quaternion ℚ ↦ q.imI) h
    · apply Int.cast_injective (α := ℚ)
      exact congrArg (fun q : Quaternion ℚ ↦ q.imJ) h
    · apply Int.cast_injective (α := ℚ)
      exact congrArg (fun q : Quaternion ℚ ↦ q.imK) h
  rw [intFiber_eq_image, Set.ncard_image_of_injective _ hinj, representationNumber]

/-- **Hurwitz norm fibers and four squares.** For $n\ge0$, the number of quaternions of norm $n$
whose four rational coordinates are all integral or all half-integral (in $\mathbb Z+1/2$) is
$r_4(2n)$, the number of ordered signed representations of $2n$ by four integer squares.

Source: M. Asada et al., [*Avoiding 3-Term Geometric Progressions in Hurwitz Quaternions*](https://arxiv.org/pdf/1807.07605),
§2, Lemma 1, p. 4, for the positive-norm enumeration. The comparison, including $n=0$, is
derived here from the norm-doubling bijection. -/
public theorem card_hurwitz_norm_eq_representationNumber_four_double (n : ℕ) :
    (Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ Quaternion.normSq q = (n : ℚ)).ncard =
      representationNumber 4 (2 * n) := by
  change (hurwitzFiber n).ncard = _
  rw [← intFiber_ncard, intFiber_double_eq_image,
    Set.ncard_image_of_injective _ (Function.LeftInverse.injective halve_double)]

/-- **Four squares at an even argument.** For every positive integer $n$, the number $r_4(2n)$
of ordered signed representations of $2n$ by four squares equals $24\sum_{d\mid n,\,d\text{ odd}}d$.

Source: H. S. Bal and G. Bhatnagar, [*Glaisher’s Divisors and Infinite Products*](https://cs.uwaterloo.ca/journals/JIS/VOL27/Bhatnagar/bhat4.pdf),
equation (32), p. 11; the even-argument form is derived here. -/
public theorem representationNumber_four_double (n : ℕ) (hn : 0 < n) :
    representationNumber 4 (2 * n) = 24 * ∑ d ∈ n.divisors with Odd d, d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have bridge (m : ℕ) : (hurwitzFiber m).ncard = representationNumber 4 (2 * m) :=
      card_hurwitz_norm_eq_representationNumber_four_double m
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨m, hm⟩ := he
      obtain rfl : n = 2 * m := by omega
      rw [← bridge, fiber_count_double, bridge, ih m (by omega) (by omega),
        odd_divisors_double m (by omega)]
    · obtain ⟨j, rfl⟩ := ho
      have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
      have hf : (2 * j + 1).divisors.filter Odd = (2 * j + 1).divisors := by
        apply Finset.filter_eq_self.mpr
        exact fun _ hd ↦ hodd.of_dvd_nat (Nat.mem_divisors.mp hd).1
      rw [← bridge, hf, fiber_count_odd]

-- Among the divisors of 2m not divisible by four, the even ones are exactly twice the odd ones.
private lemma sum_divisors_not_four_double (m : ℕ) (hm : 0 < m) :
    (∑ d ∈ (2 * m).divisors with ¬4 ∣ d, d) = 3 * ∑ d ∈ m.divisors with Odd d, d := by
  classical
  let S := m.divisors.filter Odd
  have hs : (2 * m).divisors.filter (fun d ↦ ¬4 ∣ d) = S ∪ S.image (2 * ·) := by
    ext d
    simp only [S, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hd, -⟩, h4⟩
      rcases Nat.even_or_odd d with he | ho
      · obtain ⟨k, hk⟩ := he
        obtain rfl : d = 2 * k := by omega
        exact Or.inr ⟨k, ⟨⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd, hm.ne'⟩,
          Nat.odd_iff.mpr (by omega)⟩, rfl⟩
      · exact Or.inl ⟨⟨ho.coprime_two_right.dvd_mul_left.mp hd, hm.ne'⟩, ho⟩
    · rintro (⟨⟨hd, -⟩, ho⟩ | ⟨k, ⟨⟨hk, -⟩, ho⟩, rfl⟩)
      · have := Nat.odd_iff.mp ho
        exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, by omega⟩
      · have := Nat.odd_iff.mp ho
        exact ⟨⟨mul_dvd_mul_left _ hk, by omega⟩, by omega⟩
  have hdis : Disjoint S (S.image (2 * ·)) := by
    apply Finset.disjoint_left.mpr
    rintro d hd hd'
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hd'
    exact (Nat.not_odd_iff_even.mpr (by exact ⟨k, by omega⟩)) (Finset.mem_filter.mp hd).2
  rw [hs, Finset.sum_union hdis, Finset.sum_image (by
    intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h), ← Finset.mul_sum]
  change (∑ i ∈ S, i) + 2 * (∑ i ∈ S, i) = 3 * (∑ i ∈ S, i)
  omega

/-- **Jacobi's four-square formula.** For every positive integer $n$, the number of ordered signed
integer quadruples with sum of squares $n$ is $8\sum_{d\mid n,\,4\nmid d} d$.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, [*Glaisher's Divisors and Infinite Products*](https://cs.uwaterloo.ca/journals/JIS/VOL27/Bhatnagar/bhat4.pdf),
Journal of Integer Sequences 27 (2024), article 24.1.6, p. 11, equation (32), in the equivalent
form $8(\sigma(n)-4\sigma(n/4))$. -/
public theorem representationNumber_four (n : ℕ) (hn : 0 < n) :
    representationNumber 4 n = 8 * ∑ d ∈ n.divisors with ¬4 ∣ d, d := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ho
  · obtain rfl : n = 2 * m := by omega
    have hm' : 0 < m := by omega
    rw [representationNumber_four_double m hm', sum_divisors_not_four_double m hm']; omega
  · obtain ⟨m, rfl⟩ := ho
    have h := half_count_eq_twice (2 * m + 1) (by exact ⟨m, rfl⟩)
    rw [halfFiber_count] at h
    have hf : (2 * m + 1).divisors.filter (fun d ↦ ¬4 ∣ d) = (2 * m + 1).divisors := by
      apply Finset.filter_eq_self.mpr
      intro d hd h4
      have hd' := (Nat.mem_divisors.mp hd).1
      have := h4.trans hd'
      omega
    rw [hf, ← intFiber_ncard]; omega

end SumSquares
