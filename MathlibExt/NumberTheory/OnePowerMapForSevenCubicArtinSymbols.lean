/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# Simultaneous powering in seven cubic residue fields
-/

namespace CubicArtinPowers
open Polynomial AdjoinRoot
private abbrev ps : Fin 7 → ℕ :=
  ![2, 3, 5, 11, 17, 19, 23]

private abbrev ex : Fin 7 → ℕ :=
  ![2, 9, 5, 121, 289, 19, 23]

private noncomputable abbrev g (i : Fin 7) : (ZMod (ps i))[X] :=
  X ^ 3 + X ^ 2 - 2 * X - 1

private abbrev K (i : Fin 7) :=
  AdjoinRoot (g i)

private noncomputable abbrev a (i : Fin 7) :=
  root (g i)

private instance instPrimeCubicArtin (i : Fin 7) : Fact (ps i).Prime :=
  ⟨(by decide : ∀ i, (ps i).Prime) i⟩

private lemma dg (i : Fin 7) : (g i).natDegree = 3 := by unfold g; compute_degree!

private lemma irr (i : Fin 7) : Irreducible (g i) := by
  apply irreducible_of_degree_le_three_of_not_isRoot; · rw [dg]; decide
  intro x; change ¬(g i).eval x = 0
  simp only [g, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat, eval_one]
  exact (by decide +kernel : ∀ i (x : ZMod (ps i)), x ^ 3 + x ^ 2 - 2 * x - 1 ≠ 0) i x

private instance instIrreducibleCubicArtin (i : Fin 7) : Fact (Irreducible (g i)) :=
  ⟨irr i⟩

private lemma cardK (i : Fin 7) : Nat.card (K i) = (ps i) ^ 3 := by
  let p := powerBasis' (show (g i).Monic by unfold g; monicity!)
  rw [Nat.card_congr p.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_fin,
    powerBasis'_dim, dg, Nat.card_zmod]

private lemma rel (i : Fin 7) : a i ^ 3 + a i ^ 2 - 2 * a i - 1 = 0 := by
  have e := eval₂_root (g i)
  simpa [g, eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul] using e

private abbrev h {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 2 - 2

private lemma comp3 {R : Type*} [CommRing R] {x : R} (v : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) :
    h (h (h x)) = x := by
  dsimp [h]
  linear_combination (-2 + 5 * x + 4 * x ^ 2 + -5 * x ^ 3 + -1 * x ^ 4 + 1 * x ^ 5) * v

private lemma frh {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p] (x : R) :
    (h x) ^ p = h (x ^ p) := by
  change frobenius R p (x ^ 2 - 2) = _
  rw [map_sub, map_pow, map_ofNat]; rfl

private lemma twice {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p] (x : R)
    (v : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) (e : x ^ p = h (h x)) : x ^ (p ^ 2) = h x := by
  rw [pow_two, pow_mul, e, frh, frh, e, comp3 v]

private lemma imageAux (i : Fin 7) {R : Type*} [CommRing R] [CharP R (ps i)] (x : R)
    (v : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) : x ^ (ex i) = h x := by
  let instCubicPowerExp : ExpChar R (ps i) := .prime (Fact.out : (ps i).Prime)
  have aux := @twice R _ (ps i) instCubicPowerExp x v
  have z := CharP.cast_eq_zero R (ps i)
  fin_cases i
  · change x ^ 2 = _; change (2 : R) = 0 at z; dsimp [h]
    linear_combination (0) * v + (1) * z
  · change x ^ (3 ^ 2) = _; apply aux; change (3 : R) = 0 at z; dsimp [h]
    linear_combination (2 + -1 * x) * v + (1 * x) * z
  · change x ^ 5 = _; change (5 : R) = 0 at z; dsimp [h]
    linear_combination (3 + -1 * x + 1 * x ^ 2) * v + (1 + 1 * x + -1 * x ^ 2) * z
  · change x ^ (11 ^ 2) = _; apply aux; change (11 : R) = 0 at z; dsimp [h]
    linear_combination
      (90 + -48 * x + 28 * x ^ 2 + -14 * x ^ 3 + 9 * x ^ 4 + -4 * x ^ 5 + 3 * x ^ 6 +
              -1 * x ^ 7 +
            1 * x ^ 8) *
          v +
        (8 + 12 * x + -14 * x ^ 2) * z
  · change x ^ (17 ^ 2) = _; apply aux; change (17 : R) = 0 at z; dsimp [h]
    linear_combination
      (2994 + -1653 * x + 924 * x ^ 2 + -507 * x ^ 3 + 286 * x ^ 4 + -155 * x ^ 5 +
                            89 * x ^ 6 +
                          -47 * x ^ 7 +
                        28 * x ^ 8 +
                      -14 * x ^ 9 +
                    9 * x ^ 10 +
                  -4 * x ^ 11 +
                3 * x ^ 12 +
              -1 * x ^ 13 +
            1 * x ^ 14) *
          v +
        (176 + 255 * x + -316 * x ^ 2) * z
  · change x ^ 19 = _; change (19 : R) = 0 at z; dsimp [h]
    linear_combination
      (9707 + -5373 * x + 2993 * x ^ 2 + -1652 * x ^ 3 + 924 * x ^ 4 + -507 * x ^ 5 +
                                286 * x ^ 6 +
                              -155 * x ^ 7 +
                            89 * x ^ 8 +
                          -47 * x ^ 9 +
                        28 * x ^ 10 +
                      -14 * x ^ 11 +
                    9 * x ^ 12 +
                  -4 * x ^ 13 +
                3 * x ^ 14 +
              -1 * x ^ 15 +
            1 * x ^ 16) *
          v +
        (511 + 739 * x + -919 * x ^ 2) * z
  · change x ^ 23 = _; change (23 : R) = 0 at z; dsimp [h]
    linear_combination
      (102256 + -56714 * x + 31501 * x ^ 2 + -17460 * x ^ 3 + 9707 * x ^ 4 +
                                          -5373 * x ^ 5 +
                                        2993 * x ^ 6 +
                                      -1652 * x ^ 7 +
                                    924 * x ^ 8 +
                                  -507 * x ^ 9 +
                                286 * x ^ 10 +
                              -155 * x ^ 11 +
                            89 * x ^ 12 +
                          -47 * x ^ 13 +
                        28 * x ^ 14 +
                      -14 * x ^ 15 +
                    9 * x ^ 16 +
                  -4 * x ^ 17 +
                3 * x ^ 18 +
              -1 * x ^ 19 +
            1 * x ^ 20) *
          v +
        (4446 + 6426 * x + -8008 * x ^ 2) * z

private instance instCharCubicArtin (i : Fin 7) : CharP (K i) (ps i) :=
  charP_of_injective_algebraMap (algebraMap (ZMod (ps i)) (K i)).injective _

private noncomputable def phi (i : Fin 7) : K i →+* K i :=
  if ex i = ps i then frobenius (K i) (ps i)
  else (frobenius (K i) (ps i)).comp (frobenius (K i) (ps i))

private lemma phi_pow (i : Fin 7) (x : K i) : phi i x = x ^ (ex i) := by
  have z := (by decide : ∀ i, ex i = ps i ∨ ex i = (ps i) ^ 2) i; unfold phi
  split_ifs with e
  · rw [e]; rfl
  · rw [z.resolve_left e, pow_two, pow_mul]; rfl

private lemma powers {F : Type*} [Field F] [Finite F] (e b : ℕ) (he : 0 < e)
    (hb : 0 < b) : (∀ x : F, x ^ e = x ^ b) ↔ e ≡ b [MOD Nat.card F - 1] := by
  classical
  let instFinitePowerElements : Fintype F := Fintype.ofFinite _
  constructor
  · intro u; obtain ⟨x, h⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    have eq : x ^ e = x ^ b := Units.ext (by simpa using u x.val)
    rw [← Nat.card_units, ← h]; exact pow_eq_pow_iff_modEq.mp eq
  · intro u x; by_cases n : x = 0
    · simp [n, zero_pow he.ne', zero_pow hb.ne']
    · let z := Units.mk0 x n; have d := orderOf_dvd_natCard z; rw [Nat.card_units] at d
      have w : z ^ e = z ^ b := pow_eq_pow_iff_modEq.mpr (u.of_dvd d)
      exact congrArg Units.val w

private abbrev least : ℕ :=
  3538785546156961

private abbrev period : ℕ :=
  3922584529303440

private lemma allmod (e : ℕ) :
    (∀ i : Fin 7, e ≡ ex i [MOD (ps i) ^ 3 - 1]) ↔ e ≡ least [MOD period] := by
  have c := (by decide +kernel : ∀ i : Fin 7, least ≡ ex i [MOD (ps i) ^ 3 - 1])
  have d := (by decide +kernel : ∀ i : Fin 7, (ps i) ^ 3 - 1 ∣ period)
  constructor
  · intro H; have v (i : Fin 7) : e ≡ least [MOD (ps i) ^ 3 - 1] := (H i).trans (c i).symm
    change
      e ≡ least [MOD
        ((((((Nat.lcm 7 26).lcm 124).lcm 1330).lcm 4912).lcm 6858).lcm 12166)]
    simp only [← Nat.modEq_and_modEq_iff_modEq_lcm]
    exact ⟨⟨⟨⟨⟨⟨v 0, v 1⟩, v 2⟩, v 3⟩, v 4⟩, v 5⟩, v 6⟩
  · intro H i; exact (H.of_dvd (d i)).trans (c i)

private lemma criterion (e : ℕ) (he : 0 < e) :
    (∀ (z : ∀ i, K i) i, (z i) ^ e = phi i (z i)) ↔ e ≡ least [MOD period] := by
  classical
  have component (i : Fin 7) :
    (∀ x : K i, x ^ e = phi i x) ↔ e ≡ ex i [MOD (ps i) ^ 3 - 1] := by
    let instFiniteCubicArtin : Finite (K i) :=
      Finite.of_equiv _
        (powerBasis'
            (show (g i).Monic by unfold g; monicity!)).basis.equivFun.symm.toEquiv
    simp only [phi_pow]; rw [powers e _ he ((by decide : ∀ i, 0 < ex i) i), cardK]
  rw [← allmod]; constructor
  · intro h i; apply (component i).mp; intro x
    let z : ∀ j, K j := Function.update (fun _ => 0) i x; simpa [z] using h z i
  · intro h z i; exact (component i).mpr (h i) (z i)

/-- **One exponent for seven cubic Artin actions.**
Let the primes $p$ be $2,3,5,11,17,19,23$. For each, the residue field is
$K_p=\mathbf F_p[X]/(X^3+X^2-2X-1)$, of size $p^3$. Write $a$ for the
class of $X$. The automorphism sending $a$ to $a^2-2$ acts on each field
by raising to the powers $2,9,5,121,289,19,23$, respectively. On the full
product, raising every component to the same positive exponent $e$ gives
these actions exactly when $e=3538785546156961\pmod{3922584529303440}$.
The modulus is the least common multiple of the seven numbers $p^3-1$.
The least positive exponent is $3538785546156961$, of order three modulo
$3922584529303440$.

Source: H. W. Lenstra, Jr. and P. Stevenhagen, [Artin reciprocity and Mersenne primes](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/2000a/art.pdf#page=4),
p. 47. The cubic and its individual Frobenius actions are given there. The
simultaneous exponent and its least positive representative are derived. -/
public theorem one_power_map_for_seven_cubic_artin_symbols :
    let p : Fin 7 → ℕ := ![2, 3, 5, 11, 17, 19, 23]
    let b : Fin 7 → ℕ := ![2, 9, 5, 121, 289, 19, 23]
    let P (i : Fin 7) : (ZMod (p i))[X] := X ^ 3 + X ^ 2 - 2 * X - 1
    let L (i : Fin 7) := AdjoinRoot (P i)
    let E := 3538785546156961
    let M := 3922584529303440
    (∀ i, Irreducible (P i) ∧ Nat.card (L i) = p i ^ 3) ∧
      (∃ u : ∀ i, L i →+* L i,
          (∀ i, u i (root (P i)) = (root (P i)) ^ 2 - 2 ∧ ∀ x, u i x = x ^ (b i)) ∧
            (∀ e : ℕ,
                0 < e → ((∀ (z : ∀ i, L i) i, (z i) ^ e = u i (z i)) ↔ e ≡ E [MOD M])) ∧
              IsLeast {e : ℕ | 0 < e ∧ ∀ (z : ∀ i, L i) i, (z i) ^ e = u i (z i)} E) ∧
        E ^ 3 % M = 1 ∧ E % M ≠ 1 := by
  intro _ _ _ _ _ _
  refine
    ⟨fun i => ⟨irr i, cardK i⟩,
      ⟨phi, fun i => ⟨(phi_pow ..).trans (imageAux i _ (rel i)), phi_pow i⟩, criterion,
        ?_⟩,
      by decide, by decide⟩
  refine ⟨⟨by decide, (criterion least (by decide)).mpr .rfl⟩, ?_⟩; intro e ⟨he, h⟩
  have eq : e % period = least := (criterion e he).mp h; exact eq.ge.trans (Nat.mod_le ..)


end CubicArtinPowers
