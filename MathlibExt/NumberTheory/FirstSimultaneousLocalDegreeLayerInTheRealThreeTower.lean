/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

/-!
# The first simultaneous residue-degree layer in the real cyclotomic three-tower
-/

namespace RealCyclotomicTower
private def ell : Fin 4 → ℕ :=
  ![2, 17, 53, 163]

private def rep : Fin 4 → ℤ :=
  ![-2, -17, -53, 163]

private abbrev N (n : ℕ) :=
  3 ^ (n + 1)

private abbrev U (n : ℕ) :=
  (ZMod (N n))ˣ

private abbrev deg (n : ℕ) (i : Fin 4) : ℕ :=
  3 ^ (n - i.val)

private lemma valuations (i : Fin 4) :
    emultiplicity (3 : ℤ) (rep i - 1) = ((i.val + 1 : ℕ) : ℕ∞) ∧
      emultiplicity (3 : ℤ) ((ell i : ℤ) ^ 2 - 1) = ((i.val + 1 : ℕ) : ℕ∞) :=
  by constructor <;> apply emultiplicity_eq_coe.mpr <;> fin_cases i <;> decide +kernel

private lemma tier (n m : ℕ) (i : Fin 4) : (N n : ℤ) ∣ (rep i) ^ m - 1 ↔ deg n i ∣ m := by
  have B : (3 : ℤ) ∣ rep i - 1 := by fin_cases i <;> decide
  have T : ¬(3 : ℤ) ∣ rep i := by fin_cases i <;> decide
  have h := Int.emultiplicity_pow_sub_pow Nat.prime_three (by decide) (y := 1) B T m
  norm_num only [Nat.cast_ofNat, one_pow] at h; rw [(valuations i).1] at h; push_cast
  change (3 : ℤ) ^ (n + 1) ∣ (rep i) ^ m - 1 ↔ (3 : ℕ) ^ (n - i.val) ∣ m
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, h]
  rw [show n - i.val = (n + 1) - (i.val + 1) by omega, ENat.natCast_sub,
    tsub_le_iff_right, add_comm (emultiplicity 3 m)]

private lemma returns (n m : ℕ) (i : Fin 4) :
    ((ell i : ZMod (N n)) ^ m = 1 ∨ (ell i : ZMod (N n)) ^ m = -1) ↔ deg n i ∣ m := by
  let S := ZMod (N n)
  have neg (x : S) : (((-x) ^ m = 1 ∨ (-x) ^ m = -1) ↔ (x ^ m = 1 ∨ x ^ m = -1)) := by
    rcases Nat.even_or_odd m with e | e
    · rw [e.neg_pow]
    · rw [e.neg_pow, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]
  have eq :
    ((ell i : S) ^ m = 1 ∨ (ell i : S) ^ m = -1) ↔
      ((rep i : S) ^ m = 1 ∨ (rep i : S) ^ m = -1) := by
    have h : ((rep i : S) = (ell i : S)) ∨ ((rep i : S) = -(ell i : S)) := by
      fin_cases i <;> norm_num [rep, ell]
    rcases h with h | h <;> rw [h]; exact (neg _).symm
  have falseNeg : (rep i : S) ^ m ≠ -1 := by
    intro h; let f := ZMod.castHom (dvd_pow_self 3 (show n + 1 ≠ 0 by omega)) (ZMod 3)
    have c := congrArg f h; rw [map_pow, map_intCast, map_neg, map_one] at c
    have red : (rep i : ZMod 3) = 1 := by fin_cases i <;> decide
    rw [red, one_pow] at c; exact (by decide : (1 : ZMod 3) ≠ -1) c
  rw [eq, or_iff_left falseNeg, ← tier, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
    Int.cast_pow, Int.cast_one, sub_eq_zero]

private noncomputable def frob (n : ℕ) (i : Fin 4) : U n :=
  ZMod.unitOfCoprime (ell i)
    (show (ell i).Coprime (N n) from
      (show (ell i).Coprime 3 by fin_cases i <;> decide).pow_right _)

private abbrev sign (n : ℕ) : Subgroup (U n) :=
  Subgroup.zpowers (-1)

private lemma order (n : ℕ) (i : Fin 4) :
    orderOf (QuotientGroup.mk' (sign n) (frob n i)) = deg n i := by
  have test (m : ℕ) : orderOf (QuotientGroup.mk' (sign n) (frob n i)) ∣ m ↔ deg n i ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    rw [← returns]; change (frob n i) ^ m ∈ Subgroup.zpowers (-1 : U n) ↔ _; constructor
    · rintro ⟨j, e⟩; change (-1 : U n) ^ j = (frob n i) ^ m at e
      rcases Int.even_or_odd j with ev | od
      · left; have h := ev.neg_one_zpow (α := U n); rw [h] at e
        exact congrArg Units.val e.symm
      · right; have h := od.neg_one_zpow (α := U n); rw [h] at e
        exact congrArg Units.val e.symm
    · rintro (h | h)
      · exact
          ⟨0, by change (-1 : U n) ^ (0 : ℤ) = _; rw [zpow_zero]; exact Units.ext h.symm⟩
      · exact
          ⟨1, by change (-1 : U n) ^ (1 : ℤ) = _; rw [zpow_one]; exact Units.ext h.symm⟩
  exact Nat.dvd_antisymm ((test _).mpr (dvd_refl _)) ((test _).mp (dvd_refl _))

private lemma size (n : ℕ) : Nat.card (U n ⧸ sign n) = 3 ^ n := by
  have cn : Nat.card (U n) = 3 ^ n * (3 - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ Nat.prime_three]
  have diff : (-1 : U n) ≠ 1 := by
    intro h; have e := congrArg Units.val h
    change (-1 : ZMod (N n)) = 1 at e
    let f := ZMod.castHom (dvd_pow_self 3 (show n + 1 ≠ 0 by omega)) (ZMod 3)
    have j := congrArg f e; rw [map_neg, map_one] at j
    exact (by decide : (-1 : ZMod 3) ≠ 1) j
  have cs := Nat.card_zpowers (-1 : U n)
  rw [orderOf_eq_prime (by norm_num : (-1 : U n) ^ 2 = 1) diff] at cs
  have e := Subgroup.card_eq_card_quotient_mul_card_subgroup (sign n); rw [cn, cs] at e
  omega

private lemma threshold (n k : ℕ) (hk : 0 < k) :
    (∀ i : Fin 4, 3 ^ k ∣ deg n i) ↔ k + 3 ≤ n := by
  have test (i : Fin 4) : 3 ^ k ∣ deg n i ↔ k ≤ n - i.val :=
    Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)
  constructor
  · intro h; have t : k ≤ n - (3 : Fin 4).val := (test _).mp (h 3); change k ≤ n - 3 at t
    omega
  · intro h i; apply (test i).mpr; have hi := i.isLt; omega

private abbrev circ :=
  AddCircle (1 : ℚ)

private abbrev inv (i : Fin 4) : circ :=
  if i.val % 2 = 0 then ((1 / 9 : ℚ) : circ) else -((1 / 9 : ℚ) : circ)

private lemma invOrder (i : Fin 4) : addOrderOf (inv i) = 9 := by
  have h : addOrderOf ((1 / 9 : ℚ) : circ) = 9 :=
    AddCircle.addOrderOf_period_div (p := 1) (by decide : 0 < 9)
  unfold inv; split_ifs <;> simpa only [addOrderOf_neg] using h

/-- **The first simultaneous local-degree layer of the real cyclotomic three-tower.**
Index the maximal real subfield of the cyclotomic field of conductor $3^{n+1}$
by $n$, starting with the rational field at zero. In order, take the primes two,
seventeen, fifty-three and one hundred sixty-three. Their squares minus one have
three-adic valuations one, two, three and four. The four local degrees at layer
$n$ are the powers of three with exponents $n$, $\max(0,n-1)$, $\max(0,n-2)$
and $\max(0,n-3)$. For every positive $k$, the first layer where all four degrees
are divisible by $3^k$ is $k+3$. For nine this is layer five, of degree 243,
with local degrees 243, 81, 27 and 9.

Use the cyclotomic Galois identification by reduction modulo sign and the fact
that the order of arithmetic Frobenius is the unramified local degree. For a
Brauer class with successive invariants one ninth, minus one ninth, one ninth
and minus one ninth, and zero elsewhere, assume that restriction multiplies
local invariants by the local degree and that vanishing at every place detects
the zero class. It first splits at layer five. Both minimality assertions are
within this fixed tower, not among arbitrary cyclic number fields.

Source: Kiran S. Kedlaya, [*Notes on class field theory*](https://kskedlaya.org/cft/sec_brauer.html#exer-large-cyclotomic-degree),
§7.6, Exercise 1. The exercise asks for large simultaneous divisibility; the first-layer calculation
and the four-invariant application specialize it. -/
public theorem first_simultaneous_local_degree_layer_in_the_real_three_tower :
    let primes : Fin 4 → ℕ := ![2, 17, 53, 163]
    let M (n : ℕ) := 3 ^ (n + 1)
    let G (n : ℕ) := (ZMod (M n))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (M n))ˣ)
    let f (n : ℕ) (i : Fin 4) := 3 ^ (n - i.val)
    let I (i : Fin 4) : AddCircle (1 : ℚ) :=
      if i.val % 2 = 0 then ((1 / 9 : ℚ) : AddCircle (1 : ℚ))
      else -((1 / 9 : ℚ) : AddCircle (1 : ℚ))
    (∀ i : Fin 4,
        emultiplicity (3 : ℤ) ((primes i : ℤ) ^ 2 - 1) = ((i.val + 1 : ℕ) : ℕ∞)) ∧
      (∀ n, Nat.card (G n) = 3 ^ n) ∧
        (∀ n (i : Fin 4),
            ∃ u : (ZMod (M n))ˣ,
              (u : ZMod (M n)) = primes i ∧
                orderOf (QuotientGroup.mk' (Subgroup.zpowers (-1 : (ZMod (M n))ˣ)) u) =
                  f n i) ∧
          (∀ n m (i : Fin 4),
              ((primes i : ZMod (M n)) ^ m = 1 ∨ (primes i : ZMod (M n)) ^ m = -1) ↔
                f n i ∣ m) ∧
            (∀ k : ℕ, 0 < k → IsLeast {n : ℕ | ∀ i : Fin 4, 3 ^ k ∣ f n i} (k + 3)) ∧
              Nat.card (G 5) = 243 ∧
                f 5 = ![243, 81, 27, 9] ∧
                  (∀ n : ℕ, (∀ i : Fin 4, f n i • I i = 0) ↔ 5 ≤ n) ∧
                    ∀ (B : ℕ → Type) [∀ n, AddCommGroup (B n)] (c : ∀ n, B n)
                      (res : ∀ n, B n →+ (Fin 4 → AddCircle (1 : ℚ))),
                      (∀ n, Function.Injective (res n)) →
                        (∀ n i, res n (c n) i = f n i • I i) →
                          IsLeast {n : ℕ | c n = 0} 5 := by
  intro primes M G f I
  have van (n : ℕ) : (∀ i : Fin 4, f n i • I i = 0) ↔ 5 ≤ n := by
    have test (i : Fin 4) : f n i • I i = 0 ↔ 3 ^ 2 ∣ deg n i := by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero, show addOrderOf (I i) = 9 from invOrder i]
      rfl
    exact (forall_congr' test).trans (threshold n 2 (by decide))
  refine
    ⟨fun i => (valuations i).2, size, fun n i => ⟨frob n i, rfl, order n i⟩, returns, ?_,
      (size 5).trans (by decide), by decide +kernel, van, ?_⟩
  · intro k h; exact ⟨(threshold _ _ h).mpr le_rfl, fun n t => (threshold n _ h).mp t⟩
  · intro B _ c res inj rest
    have eq (n : ℕ) : c n = 0 ↔ 5 ≤ n := by
      rw [← van, ← (inj n).eq_iff, map_zero]
      exact funext_iff.trans (forall_congr' fun i => by rw [rest]; rfl)
    exact ⟨(eq 5).mpr le_rfl, fun n h => (eq n).mp h⟩


end RealCyclotomicTower
