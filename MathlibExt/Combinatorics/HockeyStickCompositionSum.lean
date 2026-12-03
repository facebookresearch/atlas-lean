/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Combinatorics.HockeyStick
public import MathlibExt.Combinatorics.HockeyStickLatticeSequences
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The generalized hockey stick identity as a signed composition sum

We compare two finite truncations of a formal power series over `ℤ`. Splitting a composition
at its first part gives one expansion; the binomial theorem and a geometric sum give the other.
Multiplying by a power of `1 + X` and taking a coefficient recovers the two binomial sums.

## References

* Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of Integer
  Sequences 28 (2025), Article 25.7.7, Corollary 13, Eq. (5), p. 12
  (<https://cs.uwaterloo.ca/journals/JIS/VOL28/Weselcouch/wesel8.pdf#page=12>).
  The statement is theirs; the coefficient proof below is independent of their
  sign-reversing involution.
-/

namespace MetaMathlibExt

open Finset PowerSeries

private lemma composition_length_le_sum {r : ℕ} {α : List ℕ}
    (hParts : ∀ a ∈ α, 2 ≤ a ∧ a ≤ r + 1) : α.length ≤ α.sum :=
  α.length_le_sum_of_one_le fun a ha => (by omega : 1 ≤ 2).trans (hParts a ha).1

private lemma mem_hockeyCompositions_iff {k r : ℕ} {α : List ℕ} :
    α ∈ hockeyCompositions k r ↔ α.sum ≤ k ∧ ∀ a ∈ α, 2 ≤ a ∧ a ≤ r + 1 := by
  unfold hockeyCompositions
  constructor
  · intro h
    obtain ⟨j, hj, h⟩ := mem_biUnion.mp h
    obtain ⟨l, _, h⟩ := mem_biUnion.mp h
    obtain ⟨f, hf, rfl⟩ := mem_image.mp h
    obtain ⟨hSum, hParts⟩ := mem_filter.mp hf
    refine ⟨?_, ?_⟩
    · rw [List.sum_ofFn, Finset.Nat.mem_antidiagonalTuple.mp hSum]
      exact Nat.lt_succ_iff.mp (mem_range.mp hj)
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact hParts i
  · rintro ⟨hSum, hParts⟩
    have hLen := composition_length_le_sum hParts
    refine mem_biUnion.mpr ⟨α.sum, mem_range.mpr (Nat.lt_succ_of_le hSum), ?_⟩
    refine mem_biUnion.mpr ⟨α.length, mem_range.mpr (Nat.lt_succ_of_le hLen), ?_⟩
    let f (i : Fin α.length) := α[i]
    have hf : List.ofFn f = α := List.ofFn_getElem
    refine mem_image.mpr ⟨f, mem_filter.mpr ⟨?_, ?_⟩, hf⟩
    · apply Finset.Nat.mem_antidiagonalTuple.mpr
      rw [← List.sum_ofFn, hf]
    · intro i
      exact hParts (f i) (by rw [← hf]; exact List.mem_ofFn.mpr ⟨i, rfl⟩)

private noncomputable abbrev zX : PowerSeries ℤ := X
private noncomputable abbrev Y : PowerSeries ℤ := 1 + zX

private noncomputable def invY : PowerSeries ℤ := invOfUnit Y 1

private lemma Y_mul_invY : Y * invY = 1 := by
  apply mul_invOfUnit
  simp [Y, zX]

-- Index a part of size `j + 1` by its lower binomial index `j`.
private noncomputable def partTerm (r j : ℕ) : PowerSeries ℤ :=
  C ((-1) ^ j * (r.choose j : ℤ)) * zX ^ (j + 1) * invY ^ j

private noncomputable def compositionTerm (r : ℕ) (α : List ℕ) : PowerSeries ℤ :=
  C (hockeyCompositionSign α * ((α.map fun a => r.choose (a - 1)).prod : ℤ)) *
    zX ^ α.sum * invY ^ (α.sum - α.length)

private lemma compositionTerm_cons (r j : ℕ) (α : List ℕ) (hLen : α.length ≤ α.sum) :
    compositionTerm r ((j + 1) :: α) = partTerm r j * compositionTerm r α := by
  have hExp : j + 1 + α.sum - (α.length + 1) = j + (α.sum - α.length) := by omega
  simp only [compositionTerm, partTerm, hockeyCompositionSign, List.sum_cons, List.length_cons,
    List.map_cons, List.prod_cons, Nat.add_sub_cancel, hExp, pow_add, Nat.cast_mul, map_mul]
  ring

private noncomputable def compositionSum (k r : ℕ) : PowerSeries ℤ :=
  ∑ α ∈ hockeyCompositions k r, compositionTerm r α

private noncomputable def partSum (r : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ range r, partTerm r (j + 1)

private lemma partSum_eq (r : ℕ) : partSum r = zX * (invY ^ r - 1) := by
  have hBin : ∑ j ∈ range (r + 1), partTerm r j = zX * invY ^ r := by
    have hBase : 1 + (-zX * invY) = invY := by
      have h := Y_mul_invY
      change (1 + zX) * invY = 1 at h
      rw [add_mul, one_mul] at h
      linear_combination -h
    calc
      _ = zX * (1 + (-zX * invY)) ^ r := by
        rw [add_comm 1, add_pow, mul_sum]
        apply sum_congr rfl
        intro j _
        rw [show -zX * invY = -1 * zX * invY by ring]
        simp only [one_pow, partTerm, mul_pow, pow_succ zX,
          map_mul, map_pow, map_neg, map_one, map_natCast]
        ring
      _ = _ := by rw [hBase]
  rw [sum_range_succ' (partTerm r)] at hBin
  change partSum r + partTerm r 0 = zX * invY ^ r at hBin
  have hZero : partTerm r 0 = zX := by simp [partTerm]
  rw [hZero] at hBin
  rw [mul_sub, mul_one, ← hBin, add_sub_cancel_right]

-- Nonempty compositions correspond to first-part/tail pairs whose total size fits `k`.
private lemma compositionSum_eq (k r : ℕ) :
    compositionSum k r = 1 +
      ∑ p ∈ ((range r ×ˢ hockeyCompositions k r).filter fun p => p.1 + 2 + p.2.sum ≤ k),
        partTerm r (p.1 + 1) * compositionTerm r p.2 := by
  let pairs := (range r ×ˢ hockeyCompositions k r).filter fun p => p.1 + 2 + p.2.sum ≤ k
  let consPart (p : ℕ × List ℕ) := (p.1 + 2) :: p.2
  have hInjective : Function.Injective consPart := by
    rintro ⟨j, α⟩ ⟨l, β⟩ h
    have h' : j + 2 = l + 2 ∧ α = β := List.cons.inj h
    exact Prod.ext (by omega) h'.2
  have hSet : hockeyCompositions k r = insert [] (pairs.image consPart) := by
    ext α
    cases α with
    | nil => simp [mem_hockeyCompositions_iff]
    | cons a α =>
      simp only [mem_hockeyCompositions_iff, List.sum_cons, List.forall_mem_cons, mem_insert,
        List.cons_ne_nil, false_or, mem_image]
      constructor
      · rintro ⟨hSize, ha, ht⟩
        refine ⟨(a - 2, α), ?_, ?_⟩
        · simp only [pairs, mem_filter, mem_product, mem_range, mem_hockeyCompositions_iff]
          exact ⟨⟨by omega, ⟨by omega, ht⟩⟩, by omega⟩
        · simp only [consPart, List.cons.injEq, and_true]
          omega
      · rintro ⟨⟨j, β⟩, hp, h⟩
        change (j + 2) :: β = a :: α at h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        simp only [pairs, mem_filter, mem_product, mem_range, mem_hockeyCompositions_iff] at hp
        exact ⟨hp.2, ⟨by omega, by have := hp.1.1; omega⟩, hp.1.2.2⟩
  change compositionSum k r = 1 + ∑ p ∈ pairs, partTerm r (p.1 + 1) * compositionTerm r p.2
  rw [compositionSum, hSet, sum_insert, sum_image (fun _ _ _ _ h => hInjective h)]
  · rw [show compositionTerm r [] = 1 by simp [compositionTerm, hockeyCompositionSign]]
    congr 1
    apply sum_congr rfl
    intro p hp
    have ht := (mem_product.mp (mem_filter.mp hp).1).2
    exact compositionTerm_cons r (p.1 + 1) p.2
      (composition_length_le_sum (mem_hockeyCompositions_iff.mp ht).2)
  · simp [consPart]

private lemma composition_remainder (k r : ℕ) :
    zX ^ (k + 1) ∣ (1 - partSum r) * compositionSum k r - 1 := by
  let s := range r ×ˢ hockeyCompositions k r
  let good (p : ℕ × List ℕ) := p.1 + 2 + p.2.sum ≤ k
  let f (p : ℕ × List ℕ) := partTerm r (p.1 + 1) * compositionTerm r p.2
  have hProduct : partSum r * compositionSum k r = ∑ p ∈ s, f p := by
    rw [partSum, compositionSum, sum_mul, sum_product]
    simp only [mul_sum, f]
  have hGood : compositionSum k r = 1 + ∑ p ∈ s.filter good, f p := compositionSum_eq k r
  have hBad : zX ^ (k + 1) ∣ ∑ p ∈ s.filter (fun p => ¬ good p), f p := by
    apply X_pow_dvd_iff.mpr
    intro m hm
    rw [map_sum]
    apply sum_eq_zero
    intro p hp
    have hSize : k + 1 ≤ p.1 + 2 + p.2.sum := by
      have := (mem_filter.mp hp).2
      dsimp [good] at this
      omega
    have hFactor : zX ^ (p.1 + 2 + p.2.sum) ∣ f p := by
      change _ ∣ partTerm r (p.1 + 1) * compositionTerm r p.2
      rw [pow_add]
      apply mul_dvd_mul
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact X_pow_dvd_iff.mp ((pow_dvd_pow zX hSize).trans hFactor) m hm
  convert dvd_neg.mpr hBad using 1
  rw [sub_mul, one_mul, hProduct, ← sum_filter_add_sum_filter_not s good f, hGood]
  ring

private noncomputable def geomTerm (r j : ℕ) : PowerSeries ℤ :=
  zX ^ j * invY ^ ((r + 1) * j + 1)

private noncomputable def geomTrunc (k r : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ range (k + 1), geomTerm r j

private lemma geom_remainder (k r : ℕ) :
    zX ^ (k + 1) ∣ (1 - partSum r) * geomTrunc k r - 1 := by
  let g := zX * invY ^ (r + 1)
  have hStep : (1 - partSum r) * invY = 1 - g := by
    rw [partSum_eq]
    have hY : invY + zX * invY = 1 := by simpa only [Y, add_mul, one_mul] using Y_mul_invY
    dsimp [g]
    rw [pow_succ invY r]
    linear_combination hY
  have hGeom : geomTrunc k r = invY * ∑ j ∈ range (k + 1), g ^ j := by
    rw [geomTrunc, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [geomTerm, g, mul_pow, pow_add, pow_mul, pow_one]
    ring
  rw [hGeom, ← mul_assoc, hStep, mul_neg_geom_sum, sub_sub_cancel_left]
  exact dvd_neg.mpr ⟨(invY ^ (r + 1)) ^ (k + 1), by simp only [g, mul_pow]⟩

private lemma truncations_agree (k r : ℕ) :
    zX ^ (k + 1) ∣ geomTrunc k r - compositionSum k r := by
  have hUnit : IsUnit (1 - partSum r) := by
    rw [isUnit_iff_constantCoeff, partSum_eq]
    simp [zX]
  apply hUnit.dvd_mul_left.mp
  convert dvd_sub (geom_remainder k r) (composition_remainder k r) using 1
  ring

private lemma Y_pow_mul_invY_pow {a b : ℕ} (hb : b ≤ a) :
    Y ^ a * invY ^ b = Y ^ (a - b) := by
  conv_lhs => rw [← Nat.sub_add_cancel hb, pow_add]
  rw [mul_assoc, ← mul_pow, Y_mul_invY, one_pow, mul_one]

private lemma coeff_Y_pow (a i : ℕ) : coeff i (Y ^ a) = (a.choose i : ℤ) := by
  have h := Polynomial.coeff_one_add_X_pow ℤ a i
  rw [← Polynomial.coeff_coe] at h
  simpa only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X] using h

/-- The generalized hockey stick identity
`∑_{i=0}^k C((r + 1)i + n, i) = ∑_{α ∈ 𝒞(k, r)} sgn(α) (∏_j C(r, α_j - 1))
C((r + 1)k + n + 1 - |α| + ℓ(α), k - |α|)`.

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Corollary 13 (`jis-2025-25.7.7-cor-13`). -/
public theorem sum_choose_succ_mul_add (k n r : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (((r + 1) * i + n).choose i : ℤ) =
      ∑ α ∈ hockeyCompositions k r, hockeyCompositionSign α *
        ((α.map fun a => r.choose (a - 1)).prod *
          ((r + 1) * k + n + 1 - α.sum + α.length).choose (k - α.sum) : ℕ) := by
  let N := (r + 1) * k + n + 1
  have hCoeff : coeff k (Y ^ N * geomTrunc k r) = coeff k (Y ^ N * compositionSum k r) := by
    have h := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (truncations_agree k r) (Y ^ N)) k
      (Nat.lt_succ_self k)
    rwa [mul_sub, map_sub, sub_eq_zero] at h
  have hLeft : coeff k (Y ^ N * geomTrunc k r) =
      ∑ i ∈ range (k + 1), (((r + 1) * i + n).choose i : ℤ) := by
    rw [geomTrunc, mul_sum, map_sum,
      ← sum_range_reflect (fun i => (((r + 1) * i + n).choose i : ℤ)) (k + 1)]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hmul := Nat.mul_le_mul_left (r + 1) hj'
    have hExp : N - ((r + 1) * j + 1) = (r + 1) * (k - j) + n := by
      rw [Nat.mul_sub_left_distrib]
      dsimp [N]
      omega
    simp only [geomTerm, Nat.add_sub_cancel]
    rw [mul_left_comm, Y_pow_mul_invY_pow (by dsimp [N]; omega), coeff_X_pow_mul',
      ite_eq_left hj', coeff_Y_pow, hExp]
  have hRight : coeff k (Y ^ N * compositionSum k r) =
      ∑ α ∈ hockeyCompositions k r, hockeyCompositionSign α *
        ((α.map fun a => r.choose (a - 1)).prod *
          (N - α.sum + α.length).choose (k - α.sum) : ℕ) := by
    rw [compositionSum, mul_sum, map_sum]
    apply sum_congr rfl
    intro α hα
    have hSize := (mem_hockeyCompositions_iff.mp hα).1
    have hLen := composition_length_le_sum (mem_hockeyCompositions_iff.mp hα).2
    have hNk : k ≤ N := by
      dsimp [N]
      rw [Nat.add_mul, one_mul]
      omega
    have hExp : N - (α.sum - α.length) = N - α.sum + α.length := by omega
    have hTerm : Y ^ N * compositionTerm r α =
        C (hockeyCompositionSign α * ((α.map fun a => r.choose (a - 1)).prod : ℤ)) *
          (zX ^ α.sum * (Y ^ N * invY ^ (α.sum - α.length))) := by
      unfold compositionTerm
      ring
    rw [hTerm, Y_pow_mul_invY_pow (by omega), coeff_C_mul, coeff_X_pow_mul',
      ite_eq_left hSize, coeff_Y_pow, hExp, Nat.cast_mul, mul_assoc]
  rw [← hLeft, hCoeff, hRight]

end MetaMathlibExt
