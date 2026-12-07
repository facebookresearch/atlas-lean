/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SierpinskiRieselRepdigits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination


/-!
# Sierpiński and Riesel repstring coverings correspond

For `k ≥ 1`, `𝔱 ≥ 1`, `w ≥ 1` and `z : ℕ`, a fixed finite covering for positive binary
repstring repetition counts congruent to `𝔱` modulo `w` corresponds to a fixed finite
covering of the other sign in the negative class. Geometric sums give the transfer by a
fixed translation of exponent residues.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong,
*On Sierpiński and Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12,
Theorem 4.6.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem binary_block_ge {k : ℕ} (hk : 1 ≤ k) (z : ℕ) :
    2 ≤ 2 ^ (z + (Nat.digits 2 k).length) := by
  have hd := Nat.lt_base_pow_length_digits (m := k) (by decide : 1 < 2)
  have he : 2 ^ (Nat.digits 2 k).length ≤ 2 ^ (z + (Nat.digits 2 k).length) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem binary_repstring_pos {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (z : ℕ) :
    1 ≤ repstring 2 k z t := by
  rw [repstring_eq_mul_geomSum (binary_block_ge hk z)]
  have hs : 1 ≤ ∑ i ∈ Finset.range t, (2 ^ (z + (Nat.digits 2 k).length)) ^ i := by
    simpa using Finset.single_le_sum (fun i (_ : i ∈ Finset.range t) =>
      Nat.zero_le ((2 ^ (z + (Nat.digits 2 k).length)) ^ i))
      (Finset.mem_range.mpr (by omega : 0 < t))
  simpa using Nat.mul_le_mul hk hs

private theorem factor_add_iff (K r p : ℕ) :
    p ∣ K * 2 ^ r + 1 ↔ (K : ZMod p) * 2 ^ r = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact add_eq_zero_iff_eq_neg

private theorem factor_sub_iff {K : ℕ} (hK : 1 ≤ K) (r p : ℕ) :
    p ∣ K * 2 ^ r - 1 ↔ (K : ZMod p) * 2 ^ r = 1 := by
  rw [← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub (by have := Nat.one_le_two_pow (n := r); nlinarith)]
  push_cast
  exact sub_eq_zero

private theorem geom_add {F : Type*} [Semiring F] (B : F) (u t : ℕ) :
    (∑ i ∈ Finset.range (u + t), B ^ i) =
      (∑ i ∈ Finset.range u, B ^ i) + B ^ u * ∑ i ∈ Finset.range t, B ^ i := by
  rw [Finset.sum_range_add]
  simp only [pow_add, Finset.mul_sum]

private theorem geom_flip {F : Type*} [Field F] {B c d e : F} {u w t : ℕ}
    (hB : B ≠ 0) (he : e ≠ 0)
    (hu : c * (∑ i ∈ Finset.range u, B ^ i) * d = e)
    (huw : c * (∑ i ∈ Finset.range (u + w), B ^ i) * d = e)
    (ht : (t : ℤ) ≡ -(u : ℤ) [ZMOD w]) :
    c * (∑ i ∈ Finset.range t, B ^ i) * d * B ^ u = -e := by
  have hc : c ≠ 0 := by
    intro h
    apply he
    simpa [h] using hu.symm
  have hd : d ≠ 0 := by
    intro h
    apply he
    simpa [h] using hu.symm
  have hz : c * (B ^ u * ∑ i ∈ Finset.range w, B ^ i) * d = 0 := by
    rw [geom_add] at huw
    linear_combination huw - hu
  have hwzero : (∑ i ∈ Finset.range w, B ^ i) = 0 := by
    simpa only [mul_assoc, mul_eq_zero, hc, hd, pow_ne_zero _ hB, false_or, or_false] using hz
  have hmultiple : ∀ q : ℕ, (∑ i ∈ Finset.range (w * q), B ^ i) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, geom_add, ih, hwzero, mul_zero, add_zero]
  have hdiv : w ∣ u + t := by
    apply Int.natCast_dvd_natCast.mp
    apply Int.modEq_zero_iff_dvd.mp
    simpa only [Nat.cast_add, add_neg_cancel] using ht.add_left (u : ℤ)
  obtain ⟨q, hq⟩ := hdiv
  have hsum : (∑ i ∈ Finset.range (u + t), B ^ i) = 0 := hq ▸ hmultiple q
  rw [geom_add] at hsum
  linear_combination c * d * hsum - hu

private theorem repstring_cast {k : ℕ} (hk : 1 ≤ k) (z t p : ℕ) :
    (repstring 2 k z t : ZMod p) =
      (k : ZMod p) * ∑ i ∈ Finset.range t, ((2 : ZMod p) ^
        (z + (Nat.digits 2 k).length)) ^ i := by
  rw [repstring_eq_mul_geomSum (binary_block_ge hk z)]
  push_cast
  rfl

private theorem repstring_flip {k u w t m r p : ℕ} (hk : 1 ≤ k) (z : ℕ)
    (hp : p.Prime) (hm : 1 ≤ m) (hperiod : p ∣ 2 ^ m - 1) (e : ZMod p)
    (he : e ≠ 0) (hu : (repstring 2 k z u : ZMod p) * 2 ^ r = e)
    (huw : (repstring 2 k z (u + w) : ZMod p) * 2 ^ r = e)
    (ht : (t : ℤ) ≡ -(u : ℤ) [ZMOD w]) :
    (repstring 2 k z t : ZMod p) * 2 ^ (r + (z + (Nat.digits 2 k).length) * u) = -e := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    have hpow : (2 : ZMod p) ^ m = 1 := by
      simpa only [Nat.cast_one, one_mul] using
        (factor_sub_iff (K := 1) (by decide) m p).mp (by simpa using hperiod)
    intro hz
    rw [hz, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  rw [repstring_cast hk] at hu huw ⊢
  have h := geom_flip (pow_ne_zero _ htwo) he hu huw ht
  rw [pow_add _ r, pow_mul]
  convert h using 1; ring

private theorem shift_cover (S : Finset (ℕ × ℕ × ℕ)) (c : ℕ)
    (hcover : Int.IsCoveringSystem (S.image fun s => ((s.1 : ℤ), s.2.1))) :
    Int.IsCoveringSystem
      ((S.image fun s => (s.1 + c, s.2)).image fun s => ((s.1 : ℤ), s.2.1)) := by
  intro x
  obtain ⟨a, ha, hmod⟩ := hcover (x - c)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
  refine ⟨(((s.1 + c : ℕ) : ℤ), s.2.1),
    Finset.mem_image.mpr ⟨(s.1 + c, s.2), Finset.mem_image_of_mem _ hs, rfl⟩, ?_⟩
  simpa only [Nat.cast_add, sub_add_cancel] using hmod.add_right (c : ℤ)

private theorem shift_inj (S : Finset (ℕ × ℕ × ℕ)) (c : ℕ)
    (hinj : Set.InjOn (fun s : ℕ × ℕ × ℕ => s.2.2) (S : Set (ℕ × ℕ × ℕ))) :
    Set.InjOn (fun s : ℕ × ℕ × ℕ => s.2.2)
      ((S.image fun s => (s.1 + c, s.2)) : Set (ℕ × ℕ × ℕ)) := by
  intro a ha b hb hab
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
  exact congrArg (fun s : ℕ × ℕ × ℕ => (s.1 + c, s.2)) (hinj hs ht hab)

/-- **Theorem 4.6 (Sierpiński and Riesel repstring coverings correspond).** Let $k \ge 1$,
$\mathfrak{t} \ge 1$, $w \ge 1$ and $z \ge 0$ be natural numbers. There is a single finite set
of triples that is Sierpiński covering data for the $2$-repstring $k_2^{(z;t)}$ for every
$t \ge 1$ with $t \equiv \mathfrak{t} \pmod{w}$ if and only if there is a single finite set
of triples that is Riesel covering data for $k_2^{(z;t')}$ for every $t' \ge 1$ with
$t' \equiv -\mathfrak{t} \pmod{w}$.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Theorem 4.6
(`integers-2026-A12-thm-4-6`). -/
public theorem sierpinskiCoveringData_repstring_iff_riesel {k 𝔱 w : ℕ} (hk : 1 ≤ k)
    (h𝔱 : 1 ≤ 𝔱) (hw : 1 ≤ w) (z : ℕ) :
    (∃ S : Finset (ℕ × ℕ × ℕ), ∀ t : ℕ, 1 ≤ t → t ≡ 𝔱 [MOD w] →
        IsSierpinskiCoveringData (repstring 2 k z t) S) ↔
      ∃ S' : Finset (ℕ × ℕ × ℕ), ∀ t' : ℕ, 1 ≤ t' → (t' : ℤ) ≡ -(𝔱 : ℤ) [ZMOD w] →
        IsRieselCoveringData (repstring 2 k z t') S'
    := by
  classical
  let a := z + (Nat.digits 2 k).length
  constructor
  · rintro ⟨S, hS⟩
    have hseed := hS 𝔱 h𝔱 (Nat.ModEq.refl 𝔱)
    have hnext := hS (𝔱 + w) (by omega)
      (by simp [Nat.ModEq])
    refine ⟨S.image (fun s => (s.1 + a * 𝔱, s.2)), ?_⟩
    intro t ht hmod
    refine ⟨shift_cover S (a * 𝔱) hseed.1, shift_inj S (a * 𝔱) hseed.2.1, ?_⟩
    intro s' hs'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨hm, hp, hperiod, hfactor⟩ := hseed.2.2 s hs
    let : Fact s.2.2.Prime := ⟨hp⟩
    refine ⟨hm, hp, hperiod, (factor_sub_iff (binary_repstring_pos hk ht z)
      (s.1 + a * 𝔱) s.2.2).mpr ?_⟩
    simpa only [neg_neg] using repstring_flip hk z hp hm hperiod (-1)
      (by simp) ((factor_add_iff _ _ _).mp hfactor)
      ((factor_add_iff _ _ _).mp (hnext.2.2 s hs).2.2.2) hmod
  · rintro ⟨S, hS⟩
    let u := w * (𝔱 + 1) - 𝔱
    have hbound : 𝔱 ≤ w * (𝔱 + 1) := by nlinarith
    have hu : 1 ≤ u := by
      have hstrict : 𝔱 + 1 ≤ w * (𝔱 + 1) := by nlinarith
      dsimp [u]
      omega
    have hsum : (u : ℤ) + (𝔱 : ℤ) = (w : ℤ) * ((𝔱 : ℤ) + 1) := by
      exact_mod_cast Nat.sub_add_cancel hbound
    have hclass : (u : ℤ) ≡ -(𝔱 : ℤ) [ZMOD w] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-((𝔱 : ℤ) + 1), ?_⟩
      linear_combination -hsum
    have hseed := hS u hu hclass
    have hnext := hS (u + w) (by omega) (by
      simpa only [Nat.cast_add, add_zero] using
        hclass.add (Int.modEq_zero_iff_dvd.mpr dvd_rfl : (w : ℤ) ≡ 0 [ZMOD w]))
    refine ⟨S.image (fun s => (s.1 + a * u, s.2)), ?_⟩
    intro t ht hmod
    refine ⟨shift_cover S (a * u) hseed.1, shift_inj S (a * u) hseed.2.1, ?_⟩
    intro s' hs'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨hm, hp, hperiod, hfactor⟩ := hseed.2.2 s hs
    let : Fact s.2.2.Prime := ⟨hp⟩
    refine ⟨hm, hp, hperiod, (factor_add_iff _ _ _).mpr ?_⟩
    have htarget : (t : ℤ) ≡ -(u : ℤ) [ZMOD w] :=
      (Int.natCast_modEq_iff.mpr hmod).trans (by simpa using hclass.neg.symm)
    exact repstring_flip hk z hp hm hperiod 1 one_ne_zero
      ((factor_sub_iff (binary_repstring_pos hk hu z) _ _).mp hfactor)
      ((factor_sub_iff (binary_repstring_pos hk (by omega : 1 ≤ u + w) z) _ _).mp
        (hnext.2.2 s hs).2.2.2) htarget

end

end MetaMathlibExt
