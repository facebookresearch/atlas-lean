/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualWordMultiplicity
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Fin

/-!
# The two-generator truncated polynomial ring at the prime count boundary

Adjoining two independent roots of `X^p` gives an augmentation ideal whose top
nonzero degree is `2(p-1)`. Frobenius kills the ideal. At that degree the
shortened word coefficients vanish, although the top monomial does not.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Polynomial
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

local notation "Q[" B "," p "]" => AdjoinRoot ((X : B[X]) ^ p)
local notation "root[" B "," p "]" => AdjoinRoot.root ((X : B[X]) ^ p)
local notation "of[" B "," p "]" => AdjoinRoot.of ((X : B[X]) ^ p)

private def eraseRoot (B : Type) [CommRing B] (p : ℕ) (hp : p ≠ 0) : Q[B,p] →+* B :=
  AdjoinRoot.lift (RingHom.id B) 0 (by rw [eval₂_pow, eval₂_X, zero_pow hp])

private theorem erase_mk (B : Type) [CommRing B] (p : ℕ) (hp : p ≠ 0) (f : B[X]) :
    eraseRoot B p hp (AdjoinRoot.mk ((X : B[X]) ^ p) f) = f.coeff 0 := by
  rw [eraseRoot, AdjoinRoot.lift_mk, eval₂_at_zero, RingHom.id_apply]

private theorem erase_of (B : Type) [CommRing B] (p : ℕ) (hp : p ≠ 0) (b : B) :
    eraseRoot B p hp (of[B,p] b) = b := by
  rw [← AdjoinRoot.mk_C, erase_mk, coeff_C_zero]

private theorem erase_root (B : Type) [CommRing B] (p : ℕ) (hp : p ≠ 0) :
    eraseRoot B p hp root[B,p] = 0 := AdjoinRoot.lift_root _

private theorem root_pow (B : Type) [CommRing B] (p : ℕ) : root[B,p] ^ p = 0 := by
  change (AdjoinRoot.mk ((X : B[X]) ^ p) X) ^ p = 0
  rw [← map_pow, AdjoinRoot.mk_self]

private theorem root_pow_ne (B : Type) [CommRing B] [Nontrivial B] (p d : ℕ) (hd : d < p) :
    root[B,p] ^ d ≠ 0 := by
  change (AdjoinRoot.mk ((X : B[X]) ^ p) X) ^ d ≠ 0
  rw [← map_pow, Ne, AdjoinRoot.mk_eq_zero]
  intro h
  exact one_ne_zero ((coeff_X_pow_self d).symm.trans ((X_pow_dvd_iff.mp h) d hd))

private theorem erase_dvd (B : Type) [CommRing B] (p : ℕ) (hp : p ≠ 0) (z : Q[B,p])
    (hz : eraseRoot B p hp z = 0) : root[B,p] ∣ z := by
  induction z using AdjoinRoot.induction_on with
  | ih f =>
    rw [erase_mk] at hz
    obtain ⟨g, hg⟩ := X_dvd_iff.mpr hz
    exact ⟨AdjoinRoot.mk _ g, by rw [hg, map_mul]; rfl⟩

private theorem erase_twice_ker (B : Type) [CommRing B] (p : ℕ) (hp : p ≠ 0) :
    RingHom.ker ((eraseRoot B p hp).comp (eraseRoot Q[B,p] p hp)) =
      Ideal.span {of[Q[B,p],p] root[B,p], root[Q[B,p],p]} := by
  let r := eraseRoot B p hp
  let s := eraseRoot Q[B,p] p hp
  let x := of[Q[B,p],p] root[B,p]
  let y := root[Q[B,p],p]
  let J := Ideal.span {x, y}
  have hx : x ∈ J := Ideal.subset_span (by simp)
  have hy : y ∈ J := Ideal.subset_span (by simp)
  change RingHom.ker (r.comp s) = J
  apply le_antisymm
  · intro z hz
    change r (s z) = 0 at hz
    obtain ⟨d, hd⟩ := erase_dvd B p hp (s z) hz
    have hz' : s (z - of[Q[B,p],p] (s z)) = 0 := by
      rw [map_sub, erase_of, sub_self]
    obtain ⟨e, he⟩ := erase_dvd Q[B,p] p hp _ hz'
    have h₁ : z - of[Q[B,p],p] (s z) ∈ J := by
      rw [he]
      exact J.mul_mem_right e hy
    have h₂ : of[Q[B,p],p] (s z) ∈ J := by
      rw [hd, map_mul]
      exact J.mul_mem_right _ hx
    simpa using J.add_mem h₁ h₂
  · apply Ideal.span_le.mpr
    intro z hz
    change r (s z) = 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact (congrArg r (erase_of Q[B,p] p hp root[B,p])).trans (erase_root B p hp)
    · exact (congrArg r (erase_root Q[B,p] p hp)).trans (map_zero r)

private theorem top_ne (B : Type) [CommRing B] [Nontrivial B] (p : ℕ) (hp : 0 < p) :
    (of[Q[B,p],p] root[B,p]) ^ (p - 1) * root[Q[B,p],p] ^ (p - 1) ≠ 0 := by
  let d := p - 1
  change (of[Q[B,p],p] root[B,p]) ^ d * root[Q[B,p],p] ^ d ≠ 0
  rw [← map_pow, ← AdjoinRoot.mk_C]
  change AdjoinRoot.mk ((X : Q[B,p][X]) ^ p) (C (root[B,p] ^ d)) *
    (AdjoinRoot.mk ((X : Q[B,p][X]) ^ p) X) ^ d ≠ 0
  rw [← map_pow, ← map_mul, Ne, AdjoinRoot.mk_eq_zero]
  intro h
  have hc := X_pow_dvd_iff.mp h d (by dsimp [d]; omega)
  rw [C_mul_X_pow_eq_monomial, coeff_monomial_same] at hc
  exact root_pow_ne B p d (by dsimp [d]; omega) hc

private theorem span_powers {S : Type*} [CommRing S] (x y : S) (p : ℕ) (hp : 0 < p)
    (hx : x ^ p = 0) (hy : y ^ p = 0) (top : x ^ (p - 1) * y ^ (p - 1) ≠ 0) :
    let J : Ideal S := Ideal.span {x, y}
    J ^ (2 * (p - 1) + 1) = ⊥ ∧ J ^ (2 * (p - 1)) ≠ ⊥ := by
  let J : Ideal S := Ideal.span {x, y}
  have hpair : J = Ideal.span {x} ⊔ Ideal.span {y} := by
    rw [← Ideal.span_union]
    rfl
  change J ^ (2 * (p - 1) + 1) = ⊥ ∧ J ^ (2 * (p - 1)) ≠ ⊥
  constructor
  · have hsum : p + (p - 1) = 2 * (p - 1) + 1 := by omega
    have xbot : (Ideal.span {x}) ^ p = ⊥ := by rw [Ideal.span_singleton_pow, hx]; simp
    have ybot : (Ideal.span {y}) ^ p = ⊥ := by rw [Ideal.span_singleton_pow, hy]; simp
    -- Each product in degree `p + (p - 1)` has exponent at least `p` at one generator.
    rw [hpair, ← hsum, ← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup, eq_bot_iff]
    apply Finset.sup_le
    intro i hi
    by_cases hg : p ≤ i
    · have hz : (Ideal.span {x}) ^ i = ⊥ :=
        le_bot_iff.mp ((Ideal.pow_le_pow_right hg).trans_eq xbot)
      simp [hz]
    · have hg' : p ≤ p + (p - 1) - i := by simp at hi; omega
      have hz : (Ideal.span {y}) ^ (p + (p - 1) - i) = ⊥ :=
        le_bot_iff.mp ((Ideal.pow_le_pow_right hg').trans_eq ybot)
      simp [hz]
  · intro hz
    have hxJ : x ∈ J := Ideal.subset_span (by simp)
    have hyJ : y ∈ J := Ideal.subset_span (by simp)
    have hm : x ^ (p - 1) * y ^ (p - 1) ∈ J ^ (2 * (p - 1)) := by
      rw [two_mul, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hxJ _) (Ideal.pow_mem_pow hyJ _)
    exact top (by simpa [hz] using hm)

local notation "P" => 𝟙_ Type
local notation "D[" A "]" => dualNumberObj A
local notation "aug[" A "]" =>
  (CommRingObjCat.Hom.mk (dualNumberObj.fstHom A) :
    CommRingObjCat.mk D[A] ⟶ CommRingObjCat.mk A)
local notation "inc[" A "," k "]" =>
  (polynomialLocus.ι A (Int.castRingHom (P ⟶ A)) (higherInfinitesimalEquations k 2) :
    higherInfinitesimalsTuple A k 2 ⟶ ∏ᶜ fun _ : Fin 2 ↦ A)
local notation "occ[" w "," i "]" => Finset.card (Finset.filter (fun j ↦ w j = i) Finset.univ)

/-- At arity two and order `2(p-1)`, for prime `p`, let the ring of global elements
of a `Type` ring object be the successive quotients by `X^p` over `ZMod p`. The
original dual augmentation square is a pullback, but the kernel of the augmentation
sending both roots to zero is generated by those two roots, has zero next power,
and has nonzero power in degree `2(p-1)`. -/
theorem dualAugmentation_prime_boundary_two_generators (R : CommRingObjCat Type)
    (p : ℕ) (prime : p.Prime) (e : (P ⟶ R.X) ≃+* Q[Q[ZMod p,p],p]) :
    let k := 2 * (p - 1)
    IsPullback (map k 2 aug[R.X]) (inc[D[R.X],k]) (inc[R.X,k])
      (Limits.Pi.map fun _ : Fin 2 ↦ dualNumberObj.fstHom R.X) ∧
    ∃ (r : (P ⟶ R.X) →+* ZMod p),
      RingHom.ker r = Ideal.span {e.symm (of[Q[ZMod p,p],p] root[ZMod p,p]),
        e.symm root[Q[ZMod p,p],p]} ∧
        (RingHom.ker r) ^ (k + 1) = ⊥ ∧ (RingHom.ker r) ^ k ≠ ⊥ := by
  let k := 2 * (p - 1)
  have hp := prime.pos
  let : Fact p.Prime := ⟨prime⟩
  let B := Q[ZMod p,p]
  let A := Q[B,p]
  let S := P ⟶ R.X
  let q : A →+* ZMod p := (eraseRoot (ZMod p) p hp.ne').comp (eraseRoot B p hp.ne')
  let x : A := of[B,p] root[ZMod p,p]
  let y : A := root[B,p]
  have hx : x ^ p = 0 := by rw [← map_pow, root_pow, map_zero]
  have hy : y ^ p = 0 := root_pow B p
  have hker : RingHom.ker q = Ideal.span {x, y} := erase_twice_ker _ _ hp.ne'
  have hpA : (p : A) = 0 := by
    let f := (of[B,p]).comp of[ZMod p,p]
    rw [← map_natCast f, CharP.cast_eq_zero (ZMod p), map_zero]
  have oneA : (1 : A) ≠ 0 := fun h ↦ (one_ne_zero : (1 : ZMod p) ≠ 0)
    (by simpa only [map_one, map_zero] using congrArg q h)
  let : Nontrivial A := ⟨⟨1, 0, oneA⟩⟩
  let : CharP A p := (CharP.charP_iff_prime_eq_zero prime).mpr hpA
  let : ExpChar A p := ExpChar.prime prime
  have hpS : (p : S) = 0 := e.injective (by rw [map_natCast, hpA, map_zero])
  have nil (z : S) (h : IsNilpotent z) : z ^ p = 0 := by
    have hq : q (e z) = 0 := isNilpotent_iff_eq_zero.mp ((h.map e.toRingHom).map q)
    have hle : Ideal.span {x, y} ≤ RingHom.ker (frobenius A p) := by
      apply Ideal.span_le.mpr
      intro a ha
      change a ^ p = 0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact hx
      · exact hy
    apply e.injective
    rw [map_pow, map_zero]
    exact hle (hker ▸ (show e z ∈ RingHom.ker q from hq))
  constructor
  · have hk : 2 ≤ k := by have := prime.two_le; dsimp [k]; omega
    apply (isPullback_dualAugmentation_iff_word_multiplicities R k 2 le_rfl hk).mpr
    intro a h w i
    have ap (j : Fin 2) : a j ^ p = 0 := nil _ ⟨k + 1, by simpa using h (fun _ ↦ j)⟩
    have er0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have er1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have total : occ[w,0] + occ[w,1] = k + 1 := by
      have hs := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := w) (fun _ _ ↦ Finset.mem_univ _)
      simpa only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two] using hs.symm
    have coef (a b : S) (ha : a ^ p = 0) (hb : b ^ p = 0) (m n : ℕ)
        (hmn : m + n = k + 1) : (m : S) * a ^ (m - 1) * b ^ n = 0 := by
      by_cases hm : m = 0
      · simp [hm]
      by_cases h₁ : p ≤ m - 1
      · rw [pow_eq_zero_of_le h₁ ha, mul_zero, zero_mul]
      by_cases h₂ : p ≤ n
      · rw [pow_eq_zero_of_le h₂ hb, mul_zero]
      have eq : m = p := by dsimp [k] at hmn; omega
      rw [eq, hpS, zero_mul, zero_mul]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · simpa only [er0, Finset.prod_singleton] using
        coef (a 0) (a 1) (ap 0) (ap 1) (occ[w,0]) (occ[w,1]) total
    · simpa only [er1, Finset.prod_singleton] using
        coef (a 1) (a 0) (ap 1) (ap 0) (occ[w,1]) (occ[w,0]) ((Nat.add_comm _ _).trans total)
  · let r := q.comp e.toRingHom
    have hk : RingHom.ker r = Ideal.span {e.symm x, e.symm y} := by
      change (RingHom.ker q).comap e.symm.symm = _
      rw [hker, Ideal.comap_symm, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    have hx' : (e.symm x) ^ p = 0 := by rw [← map_pow, hx, map_zero]
    have hy' : (e.symm y) ^ p = 0 := by rw [← map_pow, hy, map_zero]
    have htop : (e.symm x) ^ (p - 1) * (e.symm y) ^ (p - 1) ≠ 0 := by
      rw [← map_pow e.symm x, ← map_pow e.symm y, ← map_mul]
      apply e.symm.map_ne_zero_iff.mpr
      have : Nontrivial B := ⟨⟨1, 0, fun h ↦ (one_ne_zero : (1 : ZMod p) ≠ 0)
        (by simpa only [map_one, map_zero] using congrArg (eraseRoot (ZMod p) p hp.ne') h)⟩⟩
      exact top_ne (ZMod p) p hp
    refine ⟨r, hk, ?_⟩
    rw [hk]
    exact span_powers _ _ p hp hx' hy' htop

end CategoryTheory.higherInfinitesimalsTuple
