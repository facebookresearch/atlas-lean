/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# Pentagon resolvents of the alternating quintic

The two rational irreducibility certificates use the possible factor degrees modulo 3 and 7.
For the pentagon calculation, the first four roots have successive power bounds 5, 4, 3 and 2;
the fifth is minus their sum. Multiplying by a root reduces the highest power by its divided
difference relation. The thirteen integer coordinate arrays below represent powers zero through
twelve of the sum of adjacent products. Each consecutive pair is checked under that multiplication,
and their final linear relation is the product of the two sextic equations.
-/

namespace MetaMathlibExt
open Polynomial
private abbrev resolvent {R : Type*} [Ring R] (x : R) :=
  40000 + 32000 * x + 6000 * x ^ 2 - 100 * x ^ 4 + x ^ 6

private abbrev factor3Row0 {R : Type*} [Ring R] (x : R) :=
  2 + x

private lemma factor3Row0Irr : Irreducible (factor3Row0 (X : (ZMod 3)[X])) := by
  apply irreducible_of_degree_eq_one; dsimp [factor3Row0]; compute_degree!

private abbrev factor3Row1 {R : Type*} [Ring R] (x : R) :=
  2 + x ^ 4 + x ^ 5

private lemma factor3Row1Power2 :
    factor3Row1 (X : (ZMod 3)[X]) ∣ X ^ 9 - (1 + 2 * X + X ^ 2 + 2 * X ^ 3) := by
  let f := factor3Row1 (X : (ZMod 3)[X]); let z := AdjoinRoot.root f
  have rel : 2 + z ^ 4 + z ^ 5 = 0 := by
    have H := AdjoinRoot.mk_self (f := f);
    simp only [f, factor3Row1, map_pow, map_add, map_ofNat, AdjoinRoot.mk_X] at H;
    linear_combination H
  have ch : (3 : AdjoinRoot f) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (AdjoinRoot.mk f) (CharP.cast_eq_zero ((ZMod 3)[X]) 3)
  have h2 : z ^ 2 = z ^ 2 := by
    calc
      _ = (z ^ 1) ^ 2 := by ring
      _ = _ := by rw [pow_one]
  have h4 : z ^ 4 = z ^ 4 := by
    calc
      _ = (z ^ 2) ^ 2 := by ring
      _ = _ := by
        rw [h2]
        ring
  have h9 : z ^ 9 = 1 + 2 * z + z ^ 2 + 2 * z ^ 3 := by
    calc
      _ = (z ^ 4) ^ 2 * z := by ring
      _ = _ := by
        rw [h4]
        linear_combination
          (1 + 2 * z + z ^ 2 + 2 * z ^ 3 + z ^ 4) * rel +
            (-1 - 2 * z - z ^ 2 - 2 * z ^ 3 - z ^ 4 - z ^ 5 - z ^ 6 - z ^ 7 - z ^ 8) * ch
  apply AdjoinRoot.mk_eq_zero.mp;
  change (AdjoinRoot.mk f) (X ^ 9 - (1 + 2 * X + X ^ 2 + 2 * X ^ 3)) = 0
  simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, map_one, AdjoinRoot.mk_X];
  exact sub_eq_zero.mpr h9

private lemma factor3Row1Coprime2 : IsCoprime (factor3Row1 (X : (ZMod 3)[X])) (X ^ 9 - X) := by
  let g := factor3Row1 (X : (ZMod 3)[X]); let t : (ZMod 3)[X] := 1 + 2 * X + X ^ 2 + 2 * X ^ 3
  obtain ⟨b, H⟩ := factor3Row1Power2; change X ^ 9 - t = g * b at H
  have A : IsCoprime g (t - X) := by
    dsimp [g, t, factor3Row1]; have ch : (3 : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero _ 3
    use 1 + X + X ^ 2, 2 + 2 * X + X ^ 4
    linear_combination
      (1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7) * ch
  obtain ⟨a, c, C⟩ := A; use a - c * b, c; linear_combination C + c * H

private lemma factor3Row1Irr : Irreducible (factor3Row1 (X : (ZMod 3)[X])) := by
  let primeModulus : Fact (Nat.Prime 3) := ⟨by decide⟩
  let g := factor3Row1 (X : (ZMod 3)[X]);
  have D : g.natDegree = 5 := by dsimp [g, factor3Row1]; compute_degree!
  have M : g.Monic := by dsimp [g, factor3Row1]; monicity!
  apply (M.irreducible_iff_lt_natDegree_lt (fun e ↦ by simp [e] at D)).mpr
  intro h mon deg dv; rw [Finset.mem_Ioc, D] at deg
  obtain ⟨a, I, div⟩ :=
    WfDvdMonoid.exists_irreducible_factor (h.not_isUnit_of_natDegree_pos deg.1) mon.ne_zero
  have le := natDegree_le_of_dvd div mon.ne_zero; have pos := I.natDegree_pos
  have stop (k : ℕ) (d : a.natDegree ∣ k) (c : IsCoprime g (X ^ 3 ^ k - X)) : False := by
    have V := (I.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := k)).mp d
    exact
      I.not_isUnit
        (c.isUnit_of_dvd' (div.trans dv) (by simpa [Nat.card_eq_fintype_card] using V))
  have v : a.natDegree = 1 ∨ a.natDegree = 2 := by omega
  rcases v with h | h
  · exact stop 2 (by rw [h]; decide) factor3Row1Coprime2
  · exact stop 2 (by rw [h]) factor3Row1Coprime2

private lemma profile3 : resolvent (X : (ZMod 3)[X]) = factor3Row0 X * factor3Row1 X := by
  dsimp [resolvent, factor3Row0, factor3Row1];
  have ch : (3 : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero _ 3
  linear_combination (13332 + 10666 * X + 2000 * X ^ 2 - 34 * X ^ 4 - X ^ 5) * ch

private lemma factors3 :
    ∃ l : List ((ZMod 3)[X]),
      l.prod = resolvent X ∧
        l.map Polynomial.natDegree = [1, 5] ∧ (∀ g ∈ l, Irreducible g) ∧ l.Pairwise (· ≠ ·) := by
  let primeModulus : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨[factor3Row0 X, factor3Row1 X], ?_, ?_, ?_, ?_⟩
  · rw [profile3]; simp only [List.prod_cons, List.prod_nil, mul_one]
  · have D0 : (factor3Row0 (X : (ZMod 3)[X])).natDegree = 1 := by
      dsimp [factor3Row0];
      compute_degree!
    have D1 : (factor3Row1 (X : (ZMod 3)[X])).natDegree = 5 := by
      dsimp [factor3Row1];
      compute_degree!
    simp only [List.map_cons, List.map_nil, D0, D1]
  · intro g H; simp only [List.mem_cons, List.not_mem_nil, or_false] at H;
    rcases H with rfl | rfl; exacts [factor3Row0Irr, factor3Row1Irr]
  · simp only [ne_eq, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    · intro H; have v := congrArg (Polynomial.eval (1 : ZMod 3)) H;
      simp [factor3Row0, factor3Row1] at v

private abbrev factor7Row0 {R : Type*} [Ring R] (x : R) :=
  5 + 3 * x + 3 * x ^ 2 + x ^ 3

private lemma factor7Row0Irr : Irreducible (factor7Row0 (X : (ZMod 7)[X])) := by
  let primeModulus : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (factor7Row0 (X : (ZMod 7)[X])).natDegree = 3 by
        dsimp [factor7Row0];
        compute_degree!];
    decide
  · intro t; change ¬eval t _ = 0;
    simp only [factor7Row0, eval_pow, eval_X, eval_add, eval_mul, eval_ofNat]; revert t;
    decide +kernel

private abbrev factor7Row1 {R : Type*} [Ring R] (x : R) :=
  6 + 4 * x + 4 * x ^ 2 + x ^ 3

private lemma factor7Row1Irr : Irreducible (factor7Row1 (X : (ZMod 7)[X])) := by
  let primeModulus : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (factor7Row1 (X : (ZMod 7)[X])).natDegree = 3 by
        dsimp [factor7Row1];
        compute_degree!];
    decide
  · intro t; change ¬eval t _ = 0;
    simp only [factor7Row1, eval_pow, eval_X, eval_add, eval_mul, eval_ofNat]; revert t;
    decide +kernel

private lemma profile7 : resolvent (X : (ZMod 7)[X]) = factor7Row0 X * factor7Row1 X := by
  dsimp [resolvent, factor7Row0, factor7Row1];
  have ch : (7 : (ZMod 7)[X]) = 0 := CharP.cast_eq_zero _ 7
  linear_combination (5710 + 4566 * X + 850 * X ^ 2 - 5 * X ^ 3 - 17 * X ^ 4 - X ^ 5) * ch

private lemma factors7 :
    ∃ l : List ((ZMod 7)[X]),
      l.prod = resolvent X ∧
        l.map Polynomial.natDegree = [3, 3] ∧ (∀ g ∈ l, Irreducible g) ∧ l.Pairwise (· ≠ ·) := by
  let primeModulus : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨[factor7Row0 X, factor7Row1 X], ?_, ?_, ?_, ?_⟩
  · rw [profile7]; simp only [List.prod_cons, List.prod_nil, mul_one]
  · have D0 : (factor7Row0 (X : (ZMod 7)[X])).natDegree = 3 := by
      dsimp [factor7Row0];
      compute_degree!
    have D1 : (factor7Row1 (X : (ZMod 7)[X])).natDegree = 3 := by
      dsimp [factor7Row1];
      compute_degree!
    simp only [List.map_cons, List.map_nil, D0, D1]
  · intro g H; simp only [List.mem_cons, List.not_mem_nil, or_false] at H;
    rcases H with rfl | rfl; exacts [factor7Row0Irr, factor7Row1Irr]
  · simp only [ne_eq, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, add_left_inj, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self,
      and_true]
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 7)) H;
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, mul_zero,
        add_zero] at v;
      revert v; decide +kernel

private def possible : List ℕ → Finset ℕ
  | [] => {0}
  | k :: l => possible l ∪ (possible l).image (k + ·)

private lemma degrees {K : Type*} [Field K] (l : List K[X]) (I : ∀ z ∈ l, Irreducible z)
    (g h : K[X]) (H : l.prod = g * h) : g.natDegree ∈ possible (l.map natDegree) := by
  induction l generalizing g h with
  | nil =>
    have U := isUnit_of_mul_isUnit_left (show IsUnit (g * h) by rw [← H]; simp)
    simp [possible, natDegree_eq_zero_of_isUnit U]
  | cons z l ih =>
    have J := I z (by simp); have T (y) (Y : y ∈ l) := I y (List.mem_cons_of_mem _ Y)
    rw [List.prod_cons] at H; have d : z ∣ g * h := H ▸ dvd_mul_right ..
    have nz : l.prod ≠ 0 := List.prod_ne_zero (fun ht ↦ (T 0 ht).ne_zero rfl)
    rw [List.map_cons, possible]; rcases J.prime.dvd_mul.mp d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have E : l.prod = k * h := mul_left_cancel₀ J.ne_zero (by rw [H]; ring)
      have N : k ≠ 0 := fun Z ↦ nz (by rw [E, Z, zero_mul]); apply Finset.mem_union_right
      rw [natDegree_mul J.ne_zero N]; exact Finset.mem_image.mpr ⟨_, ih T k h E, rfl⟩
    · have E : l.prod = g * k := mul_left_cancel₀ J.ne_zero (by rw [H]; ring)
      exact Finset.mem_union_left _ (ih T g k E)

private lemma irr : Irreducible (resolvent (X : ℚ[X])) := by
  let F := resolvent (X : ℤ[X]); have mon : F.Monic := by dsimp [F, resolvent]; monicity!
  have deg : F.natDegree = 6 := by dsimp [F, resolvent]; compute_degree!
  suffices I : Irreducible F by
    simpa [F, resolvent] using
      (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp I
  apply (mon.irreducible_iff_lt_natDegree_lt (fun e ↦ by simp [e] at deg)).mpr
  intro g m D ⟨h, H⟩; rw [Finset.mem_Ioc, deg] at D
  let ternaryPrime : Fact (Nat.Prime 3) := ⟨by decide⟩
  let sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨l, L, d, I, _⟩ := factors3; let φ := Int.castRingHom (ZMod 3)
  have Y : l.prod = (g.map φ) * (h.map φ) := by
    rw [← Polynomial.map_mul, ← H, L];
    simp [F, resolvent, φ]
  have Z3 := degrees l I _ _ Y; rw [d, m.natDegree_map] at Z3
  obtain ⟨l, L, d, I, _⟩ := factors7; let φ := Int.castRingHom (ZMod 7)
  have Y : l.prod = (g.map φ) * (h.map φ) := by
    rw [← Polynomial.map_mul, ← H, L];
    simp [F, resolvent, φ]
  have Z7 := degrees l I _ _ Y; rw [d, m.natDegree_map] at Z7
  let j : Fin 7 := ⟨g.natDegree, by omega⟩
  exact
    (by decide +kernel :
        ∀ j : Fin 7,
          0 < j.val → j.val ≤ 3 → j.val ∈ possible [1, 5] → j.val ∈ possible [3, 3] → False)
      j D.1 D.2 Z3 Z7

private abbrev quintic {K : Type*} [Ring K] (x : K) :=
  x ^ 5 + 20 * x + 16

private abbrev C1 :=
  Fin 5 → ℤ

private def ev1 {K : Type*} [Field K] [CharZero K] (a : K) (p : C1) : K :=
  ((p 0 : ℤ) : K) + ((p 1 : ℤ) : K) * a + ((p 2 : ℤ) : K) * a ^ 2 + ((p 3 : ℤ) : K) * a ^ 3 +
    ((p 4 : ℤ) : K) * a ^ 4

private lemma ev1Add {K : Type*} [Field K] [CharZero K] (a : K) (p q : C1) :
    ev1 a (p + q) = ev1 a (p) + ev1 a (q) := by
  dsimp only [ev1];
  simp only [Pi.add_apply, Int.cast_add]; ring

private lemma ev1Sub {K : Type*} [Field K] [CharZero K] (a : K) (p q : C1) :
    ev1 a (p - q) = ev1 a (p) - ev1 a (q) := by
  dsimp only [ev1];
  simp only [Pi.sub_apply, Int.cast_sub]; ring

private lemma ev1Neg {K : Type*} [Field K] [CharZero K] (a : K) (p : C1) :
    ev1 a (-p) = -ev1 a (p) := by
  dsimp only [ev1]; simp only [Pi.neg_apply, Int.cast_neg];
  ring

private lemma ev1Scale {K : Type*} [Field K] [CharZero K] (a : K) (n : ℤ) (p : C1) :
    ev1 a (n • p) = (n : K) * ev1 a (p) := by
  dsimp only [ev1];
  simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_id]; ring

private def m1a (p : C1) : C1 :=
  ![0 - ((16 : ℤ) • (p 4)), p 0 - ((20 : ℤ) • (p 4)), p 1, p 2, p 3]

private lemma ev1Ma {K : Type*} [Field K] [CharZero K] (a : K) (h1 : a ^ 5 + 20 * a + 16 = 0)
    (p : C1) : ev1 a (m1a p) = a * ev1 a p := by
  change
    ((0 - ((16 : ℤ) • (p 4)) : ℤ) : K) + ((p 0 - ((20 : ℤ) • (p 4)) : ℤ) : K) * a +
            ((p 1 : ℤ) : K) * a ^ 2 +
          ((p 2 : ℤ) : K) * a ^ 3 +
        ((p 3 : ℤ) : K) * a ^ 4 =
      a *
        (((p 0 : ℤ) : K) + ((p 1 : ℤ) : K) * a + ((p 2 : ℤ) : K) * a ^ 2 +
            ((p 3 : ℤ) : K) * a ^ 3 +
          ((p 4 : ℤ) : K) * a ^ 4);
  simp only [Int.cast_sub, Int.cast_mul, zsmul_eq_mul, Int.cast_ofNat, zero_sub,
    Int.cast_neg];
  linear_combination -(((p 4 : ℤ) : K)) * h1

private lemma ev1Zero {K : Type*} [Field K] [CharZero K] (a : K) : ev1 a 0 = 0 := by
  simp [ev1]

private abbrev C2 :=
  Fin 4 → C1

private def ev2 {K : Type*} [Field K] [CharZero K] (a b : K) (p : C2) : K :=
  ev1 a (p 0) + ev1 a (p 1) * b + ev1 a (p 2) * b ^ 2 + ev1 a (p 3) * b ^ 3

private lemma ev2Add {K : Type*} [Field K] [CharZero K] (a b : K) (p q : C2) :
    ev2 a b (p + q) = ev2 a b (p) + ev2 a b (q) := by
  dsimp only [ev2];
  simp only [Pi.add_apply, ev1Add]; ring

private lemma ev2Sub {K : Type*} [Field K] [CharZero K] (a b : K) (p q : C2) :
    ev2 a b (p - q) = ev2 a b (p) - ev2 a b (q) := by
  dsimp only [ev2];
  simp only [Pi.sub_apply, ev1Sub]; ring

private lemma ev2Neg {K : Type*} [Field K] [CharZero K] (a b : K) (p : C2) :
    ev2 a b (-p) = -ev2 a b (p) := by dsimp only [ev2]; simp only [Pi.neg_apply, ev1Neg]; ring

private lemma ev2Scale {K : Type*} [Field K] [CharZero K] (a b : K) (n : ℤ) (p : C2) :
    ev2 a b (n • p) = (n : K) * ev2 a b (p) := by
  dsimp only [ev2];
  simp only [Pi.smul_apply, ev1Scale]; ring

private def m2a (p : C2) : C2 := fun j ↦ m1a (p j)

private lemma ev2Ma {K : Type*} [Field K] [CharZero K] (a b : K)
    (h1 : a ^ 5 + 20 * a + 16 = 0) (p : C2) :
    ev2 a b (m2a p) = a * ev2 a b p := by dsimp only [ev2, m2a]; simp only [ev1Ma, h1]; ring

private def m2b (p : C2) : C2 :=
  ![0 - (m1a (m1a (m1a (m1a (p 3))))) - ((20 : ℤ) • (p 3)), p 0 - (m1a (m1a (m1a (p 3)))),
    p 1 - (m1a (m1a (p 3))), p 2 - (m1a (p 3))]

private lemma ev2Mb {K : Type*} [Field K] [CharZero K] (a b : K)
    (h1 : a ^ 5 + 20 * a + 16 = 0)
    (h2 : a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 + 20 = 0) (p : C2) :
    ev2 a b (m2b p) = b * ev2 a b p := by
  change
    ev1 a (0 - (m1a (m1a (m1a (m1a (p 3))))) - ((20 : ℤ) • (p 3))) +
            ev1 a (p 0 - (m1a (m1a (m1a (p 3))))) * b +
          ev1 a (p 1 - (m1a (m1a (p 3)))) * b ^ 2 +
        ev1 a (p 2 - (m1a (p 3))) * b ^ 3 =
      b * (ev1 a (p 0) + ev1 a (p 1) * b + ev1 a (p 2) * b ^ 2 + ev1 a (p 3) * b ^ 3);
  simp only [ev1Sub, ev1Scale, ev1Ma, h1, zero_sub, ev1Neg];
  linear_combination -(ev1 a (p 3)) * h2

private lemma ev2Zero {K : Type*} [Field K] [CharZero K] (a b : K) : ev2 a b 0 = 0 := by
  simp [ev2, ev1Zero]

private abbrev C3 :=
  Fin 3 → C2

private def ev3 {K : Type*} [Field K] [CharZero K] (a b c : K) (p : C3) : K :=
  ev2 a b (p 0) + ev2 a b (p 1) * c + ev2 a b (p 2) * c ^ 2

private lemma ev3Add {K : Type*} [Field K] [CharZero K] (a b c : K) (p q : C3) :
    ev3 a b c (p + q) = ev3 a b c (p) + ev3 a b c (q) := by
  dsimp only [ev3];
  simp only [Pi.add_apply, ev2Add]; ring

private lemma ev3Sub {K : Type*} [Field K] [CharZero K] (a b c : K) (p q : C3) :
    ev3 a b c (p - q) = ev3 a b c (p) - ev3 a b c (q) := by
  dsimp only [ev3];
  simp only [Pi.sub_apply, ev2Sub]; ring

private lemma ev3Neg {K : Type*} [Field K] [CharZero K] (a b c : K) (p : C3) :
    ev3 a b c (-p) = -ev3 a b c (p) := by
  dsimp only [ev3]; simp only [Pi.neg_apply, ev2Neg];
  ring

private lemma ev3Scale {K : Type*} [Field K] [CharZero K] (a b c : K) (n : ℤ) (p : C3) :
    ev3 a b c (n • p) = (n : K) * ev3 a b c (p) := by
  dsimp only [ev3];
  simp only [Pi.smul_apply, ev2Scale]; ring

private def m3a (p : C3) : C3 := fun j ↦ m2a (p j)

private lemma ev3Ma {K : Type*} [Field K] [CharZero K] (a b c : K)
    (h1 : a ^ 5 + 20 * a + 16 = 0) (p : C3) : ev3 a b c (m3a p) = a * ev3 a b c p := by
  dsimp only [ev3, m3a];
  simp only [ev2Ma, h1]; ring

private def m3b (p : C3) : C3 := fun j ↦ m2b (p j)

private lemma ev3Mb {K : Type*} [Field K] [CharZero K] (a b c : K)
    (h1 : a ^ 5 + 20 * a + 16 = 0)
    (h2 : a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 + 20 = 0)
   (p : C3) : ev3 a b c (m3b p) = b * ev3 a b c p := by
  dsimp only [ev3, m3b];
  simp only [ev2Mb, h1, h2]; ring

private def m3c (p : C3) : C3 :=
  ![0 - (m2a (m2a (m2a (p 2)))) - (m2b (m2a (m2a (p 2)))) - (m2b (m2b (m2a (p 2)))) -
      (m2b (m2b (m2b (p 2)))),
    p 0 - (m2a (m2a (p 2))) - (m2b (m2a (p 2))) - (m2b (m2b (p 2))),
    p 1 - (m2a (p 2)) - (m2b (p 2))]

private lemma ev3Mc {K : Type*} [Field K] [CharZero K] (a b c : K)
    (h1 : a ^ 5 + 20 * a + 16 = 0)
    (h2 : a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 + 20 = 0)
    (h3 :
      a ^ 3 + a ^ 2 * b + a ^ 2 * c + a * b ^ 2 + a * b * c + a * c ^ 2 + b ^ 3 + b ^ 2 * c +
            b * c ^ 2 +
          c ^ 3 =
        0)
    (p : C3) : ev3 a b c (m3c p) = c * ev3 a b c p := by
  change
    ev2 a b
            (0 - (m2a (m2a (m2a (p 2)))) - (m2b (m2a (m2a (p 2)))) - (m2b (m2b (m2a (p 2)))) -
              (m2b (m2b (m2b (p 2))))) +
          ev2 a b (p 0 - (m2a (m2a (p 2))) - (m2b (m2a (p 2))) - (m2b (m2b (p 2)))) * c +
        ev2 a b (p 1 - (m2a (p 2)) - (m2b (p 2))) * c ^ 2 =
      c * (ev2 a b (p 0) + ev2 a b (p 1) * c + ev2 a b (p 2) * c ^ 2);
  simp only [ev2Sub, ev2Ma, ev2Mb, h1, h2, zero_sub, ev2Neg];
  linear_combination -(ev2 a b (p 2)) * h3

private lemma ev3Zero {K : Type*} [Field K] [CharZero K] (a b c : K) : ev3 a b c 0 = 0 := by
  simp [ev3, ev2Zero]

private abbrev C4 :=
  Fin 2 → C3

private def ev4 {K : Type*} [Field K] [CharZero K] (a b c d : K) (p : C4) : K :=
  ev3 a b c (p 0) + ev3 a b c (p 1) * d

private lemma ev4Add {K : Type*} [Field K] [CharZero K] (a b c d : K) (p q : C4) :
    ev4 a b c d (p + q) = ev4 a b c d (p) + ev4 a b c d (q) := by
  dsimp only [ev4];
  simp only [Pi.add_apply, ev3Add]; ring

private lemma ev4Sub {K : Type*} [Field K] [CharZero K] (a b c d : K) (p q : C4) :
    ev4 a b c d (p - q) = ev4 a b c d (p) - ev4 a b c d (q) := by
  dsimp only [ev4];
  simp only [Pi.sub_apply, ev3Sub]; ring

private lemma ev4Neg {K : Type*} [Field K] [CharZero K] (a b c d : K) (p : C4) :
    ev4 a b c d (-p) = -ev4 a b c d (p) := by
  dsimp only [ev4];
  simp only [Pi.neg_apply, ev3Neg]; ring

private lemma ev4Scale {K : Type*} [Field K] [CharZero K] (a b c d : K) (n : ℤ) (p : C4) :
    ev4 a b c d (n • p) = (n : K) * ev4 a b c d (p) := by
  dsimp only [ev4];
  simp only [Pi.smul_apply, ev3Scale]; ring

private def m4a (p : C4) : C4 := fun j ↦ m3a (p j)

private lemma ev4Ma {K : Type*} [Field K] [CharZero K] (a b c d : K)
    (h1 : a ^ 5 + 20 * a + 16 = 0) (p : C4) : ev4 a b c d (m4a p) = a * ev4 a b c d p := by
  dsimp only [ev4, m4a];
  simp only [ev3Ma, h1]; ring

private def m4b (p : C4) : C4 := fun j ↦ m3b (p j)

private lemma ev4Mb {K : Type*} [Field K] [CharZero K] (a b c d : K)
    (h1 : a ^ 5 + 20 * a + 16 = 0)
    (h2 : a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 + 20 = 0)
   (p : C4) : ev4 a b c d (m4b p) = b * ev4 a b c d p := by
  dsimp only [ev4, m4b];
  simp only [ev3Mb, h1, h2]; ring

private def m4c (p : C4) : C4 := fun j ↦ m3c (p j)

private lemma ev4Mc {K : Type*} [Field K] [CharZero K] (a b c d : K)
    (h1 : a ^ 5 + 20 * a + 16 = 0)
    (h2 : a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 + 20 = 0)
    (h3 :
      a ^ 3 + a ^ 2 * b + a ^ 2 * c + a * b ^ 2 + a * b * c + a * c ^ 2 + b ^ 3 + b ^ 2 * c +
            b * c ^ 2 +
          c ^ 3 =
        0) (p : C4) : ev4 a b c d (m4c p) = c * ev4 a b c d p := by
  dsimp only [ev4, m4c];
  simp only [ev3Mc, h1, h2, h3]; ring

private def m4d (p : C4) : C4 :=
  ![0 - (m3a (m3a (p 1))) - (m3b (m3a (p 1))) - (m3c (m3a (p 1))) - (m3b (m3b (p 1))) -
        (m3c (m3b (p 1))) -
      (m3c (m3c (p 1))),
    p 0 - (m3a (p 1)) - (m3b (p 1)) - (m3c (p 1))]

private lemma ev4Md {K : Type*} [Field K] [CharZero K] (a b c d : K)
    (h1 : a ^ 5 + 20 * a + 16 = 0)
    (h2 : a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 + 20 = 0)
    (h3 :
      a ^ 3 + a ^ 2 * b + a ^ 2 * c + a * b ^ 2 + a * b * c + a * c ^ 2 + b ^ 3 + b ^ 2 * c +
            b * c ^ 2 +
          c ^ 3 =
        0)
    (h4 : a ^ 2 + a * b + a * c + a * d + b ^ 2 + b * c + b * d + c ^ 2 + c * d + d ^ 2 = 0)
    (p : C4) : ev4 a b c d (m4d p) = d * ev4 a b c d p := by
  change
    ev3 a b c
          (0 - (m3a (m3a (p 1))) - (m3b (m3a (p 1))) - (m3c (m3a (p 1))) - (m3b (m3b (p 1))) -
              (m3c (m3b (p 1))) -
            (m3c (m3c (p 1)))) +
        ev3 a b c (p 0 - (m3a (p 1)) - (m3b (p 1)) - (m3c (p 1))) * d =
      d * (ev3 a b c (p 0) + ev3 a b c (p 1) * d);
  simp only [ev3Sub, ev3Ma, ev3Mb, ev3Mc, h1, h2, h3, zero_sub, ev3Neg];
  linear_combination -(ev3 a b c (p 1)) * h4

private lemma ev4Zero {K : Type*} [Field K] [CharZero K] (a b c d : K) : ev4 a b c d 0 = 0 :=
  by simp [ev4, ev3Zero]

private def move (p : C4) : C4 :=
  m4a (m4b p) + m4b (m4c p) + m4c (m4d p) - m4d (m4a p + m4b p + m4c p + m4d p) -
    m4a (m4a p + m4b p + m4c p + m4d p)

private lemma correctMove {K : Type*} [Field K] [CharZero K] (a b c d : K)
    (h1 : a ^ 5 + 20 * a + 16 = 0)
    (h2 : a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 + 20 = 0)
    (h3 :
      a ^ 3 + a ^ 2 * b + a ^ 2 * c + a * b ^ 2 + a * b * c + a * c ^ 2 + b ^ 3 + b ^ 2 * c +
            b * c ^ 2 +
          c ^ 3 =
        0)
    (h4 : a ^ 2 + a * b + a * c + a * d + b ^ 2 + b * c + b * d + c ^ 2 + c * d + d ^ 2 = 0)
    (p : C4) :
    ev4 a b c d (move p) =
      (a * b - a * (a + b + c + d) + b * c + c * d - d * (a + b + c + d)) * ev4 a b c d p :=
  by simp only [move, ev4Add, ev4Sub, ev4Ma, ev4Mb, ev4Mc, ev4Md, h1, h2, h3, h4]; ring

-- The coefficients are ordered by decreasing tower level, with constant term first at each level.
private def row0 : C4 :=
  ![![![![1, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]],
    ![![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]]]

private def row1 : C4 :=
  ![![![![0, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![2, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![1, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]],
    ![![![0, -1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![1, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]]]

private def row2 : C4 :=
  ![![![![40, 0, 0, 0, 0], ![0, 0, 0, -3, 0], ![0, 0, -2, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![0, 0, -3, 0, 0], ![0, 2, 0, 0, 0], ![1, 0, 0, 0, 0]],
      ![![0, 0, -1, 0, 0], ![0, -1, 0, 0, 0], ![2, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]],
    ![![![0, 0, 0, -2, 0], ![0, 0, -4, 0, 0], ![0, -3, 0, 0, 0], ![-1, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, -2, 0, 0, 0], ![2, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]]]

private def row3 : C4 :=
  ![![![![0, 0, 100, 0, 0], ![0, 120, 0, 0, 0], ![120, 0, 0, 0, -5], ![0, 0, 0, -10, 0]],
      ![![0, 0, 0, 0, 0], ![140, 0, 0, 0, 0], ![0, 0, 0, -10, 0], ![0, 0, -5, 0, 0]],
      ![![20, 0, 0, 0, -5], ![0, 0, 0, -5, 0], ![0, 0, -10, 0, 0], ![0, 0, 0, 0, 0]]],
    ![![![0, -20, 0, 0, 0], ![100, 0, 0, 0, 5], ![0, 0, 0, -5, 0], ![0, 0, -5, 0, 0]],
      ![![120, 0, 0, 0, 5], ![0, 0, 0, 5, 0], ![0, 0, -5, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]]]

private def row4 : C4 :=
  ![![![![-1200, 0, 0, 0, 0], ![0, 0, -240, -160, 0], ![0, -80, -240, 0, 0],
        ![-80, 0, 0, 0, 0]],
      ![![0, 0, -400, 0, 0], ![0, -400, -560, 0, 0], ![-480, -160, 0, 0, 0],
        ![320, 0, 0, 0, 20]],
      ![![0, 80, 80, 0, 0], ![0, 80, 0, 0, 0], ![240, 0, 0, 0, 0], ![0, 0, 0, -20, 0]]],
    ![![![0, 0, -160, -240, 0], ![0, -240, -480, 0, 0], ![-480, -560, 0, 0, 0],
        ![80, 0, 0, 0, 20]],
      ![![0, -160, 0, 0, 0], ![-400, -320, 0, 0, 0], ![320, 0, 0, 0, 40], ![0, 0, 0, 0, 0]],
      ![![-160, -240, 0, 0, 0], ![240, 0, 0, 0, 20], ![0, 0, 0, 20, 0], ![0, 0, 0, 0, 0]]]]

private def row5 : C4 :=
  ![![![![-6400, -6400, 8000, 0, 0], ![-4800, 400, 0, 0, 400], ![8400, 0, 0, 0, 0],
        ![0, 0, 400, -800, 0]],
      ![![4800, 0, 0, 0, 800], ![800, 0, 0, 400, 400], ![0, 0, 0, -800, 0],
        ![0, 0, -400, 0, 0]],
      ![![-7600, 0, 0, 400, -800], ![0, 0, 0, -400, 0], ![0, -400, -1200, 0, 0],
        ![-400, -400, 0, 0, 0]]],
    ![![![6400, 7600, 0, 0, 400], ![8000, 0, 0, 400, 400], ![0, 0, 0, -400, 0],
        ![0, -400, -800, 0, 0]],
      ![![400, 0, 0, 800, 0], ![0, 0, 0, 800, 0], ![0, -400, -800, 0, 0],
        ![-800, -800, 0, 0, 0]],
      ![![0, 0, -400, -400, 0], ![0, -800, -800, 0, 0], ![-1200, -1200, 0, 0, 0],
        ![400, 0, 0, 0, 100]]]]

private def row6 : C4 :=
  ![![![![-464000, 0, 0, 16000, 0], ![0, -6400, -17600, 14800, 0],
        ![-6400, -11200, -8800, 0, 0], ![-11200, 0, 0, 0, -800]],
      ![![0, 0, -40000, 0, 0], ![-12800, -56000, -41200, 0, 0], ![-67200, -47200, 0, 0, 0],
        ![32400, 0, 0, -800, 2800]],
      ![![-6400, 11200, 23600, 0, 0], ![16000, 23600, 0, 0, 1600], ![8800, 0, 0, 800, 0],
        ![0, 0, -800, -2800, 0]]],
    ![![![0, 6400, -6400, -8800, 0], ![0, -17600, -17600, 0, 0], ![-51200, -41200, 0, 0, 0],
        ![23600, 0, 0, -1600, 2800]],
      ![![-6400, -22400, 0, 0, 0], ![-40000, -32400, 0, 0, 1600], ![32400, 0, 0, 0, 5600],
        ![0, 0, 0, 0, 0]],
      ![![-6400, -8800, 0, 0, 1600], ![8800, 0, 0, 1600, 2800], ![0, 0, 800, 2800, 0],
        ![0, 0, 0, 0, 0]]]]

private def row7 : C4 :=
  ![![![![-896000, -1216000, -120000, 0, 0], ![-672000, -1232000, 0, -32000, 88000],
        ![-112000, 0, -64000, 16000, 62000], ![0, 0, 72000, 12000, 0]],
      ![![992000, 0, 0, -64000, 144000], ![-1224000, 0, -96000, 56000, 56000],
        ![0, -64000, -32000, 12000, 0], ![-32000, -16000, 6000, 0, 0]],
      ![![-1112000, 0, -32000, 56000, -50000], ![0, -32000, -16000, 6000, 0],
        ![-64000, -88000, -44000, 0, 0], ![-56000, -56000, 0, 0, 0]]],
    ![![![1216000, 1112000, 0, -64000, 72000], ![-120000, 0, -64000, 40000, -6000],
        ![0, -32000, -16000, 6000, 0], ![-32000, -72000, -50000, 0, 0]],
      ![![-1232000, 0, -64000, 112000, -62000], ![0, -32000, -32000, 50000, 0],
        ![-32000, -72000, -50000, 0, 0], ![-112000, -112000, 0, 0, 0]],
      ![![0, 0, -56000, -56000, 0], ![0, -112000, -112000, 0, 0],
        ![-168000, -168000, 0, 0, 0], ![56000, 0, 0, 0, 14000]]]]

private def row8 : C4 :=
  ![![![![-42080000, 0, 640000, 2560000, 0], ![0, -384000, 832000, 3456000, 0],
        ![-1664000, -576000, 1344000, 0, -96000], ![-576000, 0, 0, -64000, -128000]],
      ![![0, 1280000, -320000, 0, 0], ![-2688000, -2880000, 576000, 0, -128000],
        ![-3456000, -4224000, 0, -192000, 0], ![768000, 0, -160000, -128000, 144000]],
      ![![-1024000, 576000, 2112000, 0, -32000], ![2560000, 2112000, 0, -96000, 256000],
        ![-1344000, 0, -128000, 128000, 0], ![0, -64000, -128000, -144000, 0]]],
    ![![![0, 1024000, 1408000, 1344000, 0], ![-640000, 832000, 2688000, 0, -96000],
        ![-896000, 576000, 0, -32000, 0], ![2112000, 0, -32000, -256000, 144000]],
      ![![-384000, -1152000, 0, 0, 32000], ![-320000, -768000, 0, -96000, 256000],
        ![768000, 0, -96000, 0, 288000], ![0, 0, 0, 0, 0]],
      ![![1408000, 1344000, 0, 0, 256000], ![-1344000, 0, -64000, 256000, 144000],
        ![0, 64000, 128000, 144000, 0], ![0, 0, 0, 0, 0]]]]

private def row9 : C4 :=
  ![![![![-33280000, -97280000, -96000000, 0, 0],
        ![-34560000, -153440000, 2560000, -5760000, 8000000],
        ![-95840000, 2560000, -11520000, 2560000, 7680000],
        ![2560000, 0, 5440000, 9600000, 0]],
      ![![85760000, 0, -2560000, -11520000, 10880000],
        ![-153280000, -2560000, -17280000, 2880000, 2880000],
        ![0, -11520000, -5120000, 9600000, 0], ![-5760000, -2560000, 4800000, 0, 0]],
      ![![-57440000, -2560000, -5760000, 2880000, 1920000],
        ![0, -5760000, -2560000, 4800000, 0], ![-11520000, -8000000, 6720000, 0, 0],
        ![-2880000, -2880000, 0, 0, 0]]],
    ![![![97280000, 57440000, 0, -11520000, 5440000],
        ![-96000000, 2560000, -11520000, 320000, -4800000],
        ![0, -5760000, -2560000, 4800000, 0], ![-5760000, -5440000, 1920000, 0, 0]],
      ![![-153440000, 0, -11520000, 5760000, -7680000],
        ![-2560000, -5760000, -5120000, -1920000, 0], ![-5760000, -5440000, 1920000, 0, 0],
        ![-5760000, -5760000, 0, 0, 0]],
      ![![0, 0, -2880000, -2880000, 0], ![0, -5760000, -5760000, 0, 0],
        ![-8640000, -8640000, 0, 0, 0], ![2880000, 0, 0, 0, 720000]]]]

private def row10 : C4 :=
  ![![![![-172800000, 0, 115200000, 166400000, 0],
        ![-51200000, 48640000, 293120000, 268320000, -2560000],
        ![-181760000, 42240000, 249280000, 0, -17280000],
        ![42240000, 0, 2560000, -11520000, -8320000]],
      ![![-51200000, 230400000, 377600000, 0, 0],
        ![-248320000, 211200000, 479520000, 2560000, -23040000],
        ![253440000, -38080000, 5120000, -34560000, 0],
        ![-230240000, 5120000, -28800000, -8320000, -10560000]],
      ![![-66560000, -42240000, 19040000, 2560000, -5760000],
        ![166400000, 19040000, 5120000, -17280000, 16640000],
        ![-249280000, 2560000, -23040000, 8320000, 0],
        ![2560000, -11520000, -8320000, 10560000, 0]]],
    ![![![0, 66560000, 250880000, 249280000, 2560000],
        ![-115200000, 293120000, 498560000, 2560000, -17280000],
        ![419840000, 479520000, 5120000, -5760000, 0],
        ![19040000, 2560000, -5760000, -16640000, -10560000]],
      ![![48640000, 84480000, 0, 5120000, 5760000],
        ![377600000, 230240000, 5120000, -17280000, 16640000],
        ![-230240000, 2560000, -17280000, 0, -21120000], ![0, 0, 0, 0, 0]],
      ![![250880000, 249280000, 2560000, 0, 16640000],
        ![-249280000, 0, -11520000, 16640000, -10560000],
        ![-2560000, 11520000, 8320000, -10560000, 0], ![0, 0, 0, 0, 0]]]]

private def row11 : C4 :=
  ![![![![5683200000, 51200000, -10352000000, 0, 0],
        ![2534400000, -5920000000, 512000000, -448000000, 121600000],
        ![-10144000000, 512000000, -896000000, 166400000, 306400000],
        ![512000000, 0, -44800000, 1035200000, 0]],
      ![![793600000, 0, -512000000, -896000000, -89600000],
        ![-5712000000, -512000000, -1344000000, -211200000, -211200000],
        ![0, -896000000, -332800000, 1035200000, 0],
        ![-448000000, -166400000, 517600000, 0, 0]],
      ![![4432000000, -512000000, -448000000, -211200000, 728800000],
        ![0, -448000000, -166400000, 517600000, 0],
        ![-896000000, -121600000, 1246400000, 0, 0], ![211200000, 211200000, 0, 0, 0]]],
    ![![![-51200000, -4432000000, 0, -896000000, -44800000],
        ![-10352000000, 512000000, -896000000, -377600000, -517600000],
        ![0, -448000000, -166400000, 517600000, 0], ![-448000000, 44800000, 728800000, 0, 0]],
      ![![-5920000000, 0, -896000000, -422400000, -306400000],
        ![-512000000, -448000000, -332800000, -728800000, 0],
        ![-448000000, 44800000, 728800000, 0, 0], ![422400000, 422400000, 0, 0, 0]],
      ![![0, 0, 211200000, 211200000, 0], ![0, 422400000, 422400000, 0, 0],
        ![633600000, 633600000, 0, 0, 0], ![-211200000, 0, 0, 0, -52800000]]]]

private def row12 : C4 :=
  ![![![![425280000000, 0, 8960000000, -5120000000, 0],
        ![-10240000000, 11008000000, 27328000000, -2944000000, -512000000],
        ![-6912000000, 10816000000, 16064000000, 0, -1344000000],
        ![10816000000, 0, 512000000, -896000000, 256000000]],
      ![![-10240000000, 17920000000, 48960000000, 0, 0],
        ![-4864000000, 54080000000, 51136000000, 512000000, -1792000000],
        ![64896000000, 38016000000, 1024000000, -2688000000, 0],
        ![-35072000000, 1024000000, -2240000000, 256000000, -2704000000]],
      ![![2048000000, -10816000000, -19008000000, 512000000, -448000000],
        ![-5120000000, -19008000000, 1024000000, -1344000000, -512000000],
        ![-16064000000, 512000000, -1792000000, -256000000, 0],
        ![512000000, -896000000, 256000000, 2704000000, 0]]],
    ![![![0, -2048000000, 16512000000, 16064000000, 512000000],
        ![-8960000000, 27328000000, 32128000000, 512000000, -1344000000],
        ![59776000000, 51136000000, 1024000000, -448000000, 0],
        ![-19008000000, 512000000, -448000000, 512000000, -2704000000]],
      ![![11008000000, 21632000000, 0, 1024000000, 448000000],
        ![48960000000, 35072000000, 1024000000, -1344000000, -512000000],
        ![-35072000000, 512000000, -1344000000, 0, -5408000000], ![0, 0, 0, 0, 0]],
      ![![16512000000, 16064000000, 512000000, 0, -512000000],
        ![-16064000000, 0, -896000000, -512000000, -2704000000],
        ![-512000000, 896000000, -256000000, -2704000000, 0], ![0, 0, 0, 0, 0]]]]

private def orbitVector (j : Fin 13) : C4 :=
  ![row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12] j

set_option maxHeartbeats 4000000 in
-- Check the twelve steps on all 120 integral basis coordinates.
private lemma checkedMove (j : Fin 12) : move (orbitVector j.castSucc) = orbitVector j.succ :=
  by
  funext w z y x;
  exact
    (by decide +kernel :
        ∀ (j : Fin 12) (w : Fin 2) (z : Fin 3) (y : Fin 4) (x : Fin 5),
          move (orbitVector j.castSucc) w z y x = orbitVector j.succ w z y x)
      j w z y x

private lemma checkedCombination :
    (1 : ℤ) • orbitVector 12 + (-200 : ℤ) • orbitVector 10 + (22000 : ℤ) • orbitVector 8 +
              (-1120000 : ℤ) • orbitVector 6 +
            (28000000 : ℤ) • orbitVector 4 +
          (-544000000 : ℤ) • orbitVector 2 +
        (1600000000 : ℤ) • orbitVector 0 =
      0 :=
  by
  funext w z y x;
  exact
    (by decide +kernel :
        ∀ (w : Fin 2) (z : Fin 3) (y : Fin 4) (x : Fin 5),
          ((1 : ℤ) • orbitVector 12 + (-200 : ℤ) • orbitVector 10 +
                        (22000 : ℤ) • orbitVector 8 +
                      (-1120000 : ℤ) • orbitVector 6 +
                    (28000000 : ℤ) • orbitVector 4 +
                  (-544000000 : ℤ) • orbitVector 2 +
                (1600000000 : ℤ) • orbitVector 0)
              w z y x =
            0)
      w z y x

private lemma scalarTest {K : Type*} [Field K] [CharZero K] (a b c d S : K) (v : Fin 13 → C4)
    (step : ∀ j : Fin 12, move (v j.castSucc) = v j.succ)
    (Z :
      (1 : ℤ) • v 12 + (-200 : ℤ) • v 10 + (22000 : ℤ) • v 8 + (-1120000 : ℤ) • v 6 +
              (28000000 : ℤ) • v 4 +
            (-544000000 : ℤ) • v 2 +
          (1600000000 : ℤ) • v 0 =
        0)
    (init : ev4 a b c d (v 0) = 1) (lin : ∀ t, ev4 a b c d (move t) = S * ev4 a b c d t) :
    resolvent S = 0 ∨ resolvent (-S) = 0 := by
  have po (j : Fin 13) : ev4 a b c d (v j) = S ^ j.val := by
    induction j using Fin.induction with
    | zero => simpa only [Fin.val_zero, pow_zero] using init
    | succ i ih => rw [← step, lin, ih, Fin.val_succ, pow_succ]; exact mul_comm ..
  have zero := congrArg (ev4 a b c d) Z
  simp only [ev4Add, ev4Scale, po, ev4Zero, Fin.val_zero, pow_zero, Int.cast_ofNat,
    Int.cast_neg, Int.cast_one] at zero
  change
    1 * S ^ 12 + (-200) * S ^ 10 + 22000 * S ^ 8 + (-1120000) * S ^ 6 + 28000000 * S ^ 4 +
          (-544000000) * S ^ 2 +
        1600000000 * 1 =
      0 at zero
  apply mul_eq_zero.mp; dsimp only [resolvent]; linear_combination zero

set_option maxHeartbeats 2500000 in
-- Reduce the five ordered roots and evaluate the pentagon recurrence in that basis.
private lemma criterion {K : Type*} [Field K] [CharZero K] (a b c d e : K)
    (R : ∀ x ∈ [a, b, c, d, e], quintic x = 0) (D : [a, b, c, d, e].Nodup) :
    let S := a * b + b * c + c * d + d * e + e * a
    (resolvent S = 0 ∨ resolvent (-S) = 0) ∧ a * c + c * e + e * b + b * d + d * a = -S :=
  by
  intro S;
  classical
  have h1 (a : K) (H : ∀ x ∈ [a], quintic x = 0) (N : [a].Nodup) : a ^ 5 + 20 * a + 16 = 0 :=
    by exact H a (by simp)
  have h2 (a b : K) (H : ∀ x ∈ [a, b], quintic x = 0) (N : [a, b].Nodup) :
    a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 + 20 = 0 := by
    have A :=
      h1 a
        (fun x hx ↦
          H x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_nil, and_true] at N ⊢;
          tauto)
    have B :=
      h1 b
        (fun x hx ↦
          H x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_nil, and_true] at N ⊢;
          tauto)
    have ne : a - b ≠ 0 :=
      sub_ne_zero.mpr
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_nil, and_true] at N ⊢;
          tauto)
    exact
      (mul_eq_zero.mp
            (show (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 + 20) = 0
              by linear_combination A - B)).resolve_left
        ne
  have h3 (a b c : K) (H : ∀ x ∈ [a, b, c], quintic x = 0) (N : [a, b, c].Nodup) :
    a ^ 3 + a ^ 2 * b + a ^ 2 * c + a * b ^ 2 + a * b * c + a * c ^ 2 + b ^ 3 + b ^ 2 * c +
          b * c ^ 2 +
        c ^ 3 =
      0 := by
    have A :=
      h2 a b
        (fun x hx ↦
          H x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at N ⊢;
          tauto)
    have B :=
      h2 a c
        (fun x hx ↦
          H x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at N ⊢;
          tauto)
    have ne : b - c ≠ 0 :=
      sub_ne_zero.mpr
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at N ⊢;
          tauto)
    exact
      (mul_eq_zero.mp
            (show
              (b - c) *
                  (a ^ 3 + a ^ 2 * b + a ^ 2 * c + a * b ^ 2 + a * b * c + a * c ^ 2 + b ^ 3 +
                        b ^ 2 * c +
                      b * c ^ 2 +
                    c ^ 3) =
                0
              by linear_combination A - B)).resolve_left
        ne
  have h4 (a b c d : K) (H : ∀ x ∈ [a, b, c, d], quintic x = 0) (N : [a, b, c, d].Nodup) :
    a ^ 2 + a * b + a * c + a * d + b ^ 2 + b * c + b * d + c ^ 2 + c * d + d ^ 2 = 0 := by
    have A :=
      h3 a b c
        (fun x hx ↦
          H x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at N ⊢;
          tauto)
    have B :=
      h3 a b d
        (fun x hx ↦
          H x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at N ⊢;
          tauto)
    have ne : c - d ≠ 0 :=
      sub_ne_zero.mpr
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at N ⊢;
          tauto)
    exact
      (mul_eq_zero.mp
            (show
              (c - d) *
                  (a ^ 2 + a * b + a * c + a * d + b ^ 2 + b * c + b * d + c ^ 2 + c * d +
                    d ^ 2) =
                0
              by linear_combination A - B)).resolve_left
        ne
  have h5 (a b c d e : K) (H : ∀ x ∈ [a, b, c, d, e], quintic x = 0)
    (N : [a, b, c, d, e].Nodup) : a + b + c + d + e = 0 := by
    have A :=
      h4 a b c d
        (fun x hx ↦
          H x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at N ⊢;
          tauto)
    have B :=
      h4 a b c e
        (fun x hx ↦
          H x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at N ⊢;
          tauto)
    have ne : d - e ≠ 0 :=
      sub_ne_zero.mpr
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at N ⊢;
          tauto)
    exact
      (mul_eq_zero.mp
            (show (d - e) * (a + b + c + d + e) = 0 by linear_combination A - B)).resolve_left
        ne
  have R1 :=
    h1 a
      (fun x hx ↦
        R x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at D ⊢;
        tauto)
  have R2 :=
    h2 a b
      (fun x hx ↦
        R x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at D ⊢;
        tauto)
  have R3 :=
    h3 a b c
      (fun x hx ↦
        R x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at D ⊢;
        tauto)
  have R4 :=
    h4 a b c d
      (fun x hx ↦
        R x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at D ⊢;
        tauto)
  have E := h5 a b c d e R D; have eq : e = -(a + b + c + d) := by linear_combination E
  constructor
  swap
  · dsimp only [S]; rw [eq]; linear_combination -R4
  have es : a * b + b * c + c * d - d * (a + b + c + d) - a * (a + b + c + d) = S := by
    dsimp only [S]; rw [eq]; ring
  apply scalarTest a b c d S orbitVector checkedMove checkedCombination
  · norm_num [orbitVector, row0, ev4, ev3, ev2, ev1]
  · intro t; rw [correctMove _ _ _ _ R1 R2 R3 R4]; congr 1; dsimp only [S]; rw [eq]; ring

open Equiv Module IntermediateField
-- Representatives up to cyclic rotation and reversal; all begin with vertex zero.
private abbrev tour (j : Fin 12) : Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![0, 1, 2, 4, 3], ![0, 1, 3, 2, 4], ![0, 1, 3, 4, 2], ![0, 1, 4, 2, 3],
      ![0, 1, 4, 3, 2], ![0, 2, 1, 3, 4], ![0, 2, 1, 4, 3], ![0, 2, 3, 1, 4],
      ![0, 2, 4, 1, 3], ![0, 3, 1, 2, 4], ![0, 3, 2, 1, 4]]
    j

private abbrev same (p q : Fin 5 → Fin 5) :=
  ∃ k : Fin 5, (∀ n, p n = q (n + k)) ∨ (∀ n, p n = q (k - n))

private lemma relabel (π : Perm (Fin 5)) (j : Fin 12) : ∃ k, same (π ∘ tour j) (tour k) :=
  (by decide +kernel : ∀ (π : Perm (Fin 5)) (j : Fin 12), ∃ k, same (π ∘ tour j) (tour k)) π j

private lemma tourInj (j : Fin 12) : Function.Injective (tour j) :=
  (by decide +kernel : ∀ j : Fin 12, ∀ a b, tour j a = tour j b → a = b) j

private abbrev star (j : Fin 12) : Fin 12 :=
  ![9, 8, 7, 11, 6, 10, 4, 2, 1, 0, 5, 3] j

private lemma complementary (j : Fin 12) : same (fun n ↦ tour j (2 * n)) (tour (star j)) :=
  (by decide +kernel : ∀ j, same (fun n ↦ tour j (2 * n)) (tour (star j))) j

private lemma detect {π : Perm (Fin 5)} (H : ∀ j, same (π ∘ tour j) (tour j)) : π = 1 :=
  (by decide +kernel : ∀ π : Perm (Fin 5), (∀ j, same (π ∘ tour j) (tour j)) → π = 1) π H

private def value {K : Type*} [CommRing K] (v : Fin 5 → K) (p : Fin 5 → Fin 5) :=
  ∑ j, v (p j) * v (p (j + 1))

private lemma sameValue {K : Type*} [CommRing K] (v : Fin 5 → K) {p q} (H : same p q) :
    value v p = value v q := by
  obtain ⟨k, H | H⟩ := H
  · dsimp only [value];
    rw [← Equiv.sum_comp (Equiv.addRight k) (fun j ↦ v (q j) * v (q (j + 1)))];
    apply Finset.sum_congr rfl; intro j _; rw [H, H];
    change v (q (j + k)) * v (q (j + 1 + k)) = v (q (j + k)) * v (q (j + k + 1));
    rw [(by decide : ∀ j k : Fin 5, j + 1 + k = j + k + 1) j k]
  · let e : Fin 5 ≃ Fin 5 := (Equiv.neg (Fin 5)).trans (Equiv.addRight (k - 1))
    have E : ∀ j, e j = k - (j + 1) := by
      intro j;
      exact (by decide : ∀ j k : Fin 5, -j + (k - 1) = k - (j + 1)) j k
    dsimp only [value]; rw [← Equiv.sum_comp e (fun j ↦ v (q j) * v (q (j + 1)))];
    apply Finset.sum_congr rfl; intro j _;
    rw [H, H, E, (by decide : ∀ j k : Fin 5, k - (j + 1) + 1 = k - j) j k, mul_comm]

private lemma action {K : Type*} [Field K] [CharZero K] (f : ℚ[X]) (r : Fin 5 ≃ f.rootSet K)
    (σ : K ≃ₐ[ℚ] K) : ∃ π : Perm (Fin 5), ∀ n, (r (π n)).val = σ (r n).val := by
  let h : f.rootSet K ≃ f.rootSet K :=
    { toFun := fun x ↦ ⟨σ x, rootSet_mapsTo σ.toAlgHom x.property⟩,
      invFun := fun x ↦ ⟨σ.symm x, rootSet_mapsTo σ.symm.toAlgHom x.property⟩,
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply _),
      right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply _) }
  exact
    ⟨r.trans (h.trans r.symm), fun n ↦ by
      change (r (r.symm (h (r n)))).val = _;
      rw [r.apply_symm_apply]; rfl⟩

private lemma mapValue {K : Type*} [Field K] [CharZero K] (r : Fin 5 → K) (σ : K ≃ₐ[ℚ] K)
    (π : Perm (Fin 5)) (H : ∀ n, r (π n) = σ (r n)) (j) :
    σ (value r (tour j)) = value r (π ∘ tour j) := by
  simp only [value, map_sum, map_mul, ← H, Function.comp_apply]

private lemma splitMin {K : Type*} [Field K] [CharZero K] [Normal ℚ K] (x : K) (g : ℚ[X])
    (H : minpoly ℚ x = g) : (g.map (algebraMap ℚ K)).Splits :=
  H ▸ (inferInstance : Normal ℚ K).splits x

private lemma negIrr : Irreducible (resolvent (-(X : ℚ[X]))) := by
  have ir := (MulEquiv.irreducible_iff (algEquivAevalNegX (R := ℚ))).mpr irr
  simpa only [algEquivAevalNegX_apply, resolvent, map_add, map_sub, map_pow, map_mul,
    map_ofNat, aeval_X] using ir

private lemma twoOrbits {K : Type*} [Field K] [CharZero K] [Normal ℚ K]
    (criterion :
      ∀ (a b c d e : K) (_ : ∀ x ∈ [a, b, c, d, e], quintic x = 0)
        (_ : [a, b, c, d, e].Nodup),
        let S := a * b + b * c + c * d + d * e + e * a
        (resolvent S = 0 ∨ resolvent (-S) = 0) ∧ a * c + c * e + e * b + b * d + d * a = -S)
    (f : ℚ[X]) (r : Fin 5 ≃ f.rootSet K) (H : ∀ j, quintic (r j).val = 0) :
    let v := fun j ↦ (r j).val;
    let s := fun j ↦ value v (tour j);
    let p := resolvent (X : ℚ[X]);
    let q := resolvent (-(X : ℚ[X]))
    Function.Injective s ∧
      (∀ j, minpoly ℚ (s j) = p ∨ minpoly ℚ (s j) = q) ∧
        (∀ j, s (star j) = -s j) ∧
          Set.range s = p.rootSet K ∪ q.rootSet K ∧
            (p.rootSet K).ncard = 6 ∧ (q.rootSet K).ncard = 6 := by
  classical
  intro v s p q; have vi : Function.Injective v := fun u v hin ↦ r.injective (Subtype.ext hin)
  have mono : p.Monic := by dsimp [p, resolvent]; monicity!
  have qeq : q = X ^ 6 - 100 * X ^ 4 + 6000 * X ^ 2 - 32000 * X + 40000 := by
    dsimp [q, resolvent]; ring
  have qm : q.Monic := by rw [qeq]; monicity!
  have pd : p.natDegree = 6 := by dsimp [p, resolvent]; compute_degree!
  have qd : q.natDegree = 6 := by rw [qeq]; compute_degree!
  have diff : p ≠ q := by
    intro E; have T := congrArg (Polynomial.eval 1) E;
    norm_num [p, q, resolvent] at T
  have data (j : Fin 12) : (minpoly ℚ (s j) = p ∨ minpoly ℚ (s j) = q) ∧ s (star j) = -s j := by
    let a := v ∘ tour j; let F := a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4 + a 4 * a 0
    have eq : s j = F := by dsimp [s, value, F, a]; rw [Fin.sum_univ_five]; rfl
    have ai : Function.Injective a := vi.comp (tourInj j)
    have nod : [a 0, a 1, a 2, a 3, a 4].Nodup := by simp [List.nodup_cons, ai.eq_iff]
    have hh (x : K) (m : x ∈ [a 0, a 1, a 2, a 3, a 4]) : quintic x = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m;
      rcases m with rfl | rfl | rfl | rfl | rfl <;> exact H _
    obtain ⟨P, C⟩ := criterion (a 0) (a 1) (a 2) (a 3) (a 4) hh nod
    constructor
    · rcases P with u | u
      · left; symm; apply minpoly.eq_of_irreducible_of_monic irr _ mono; rw [eq];
        simpa only [p, resolvent, map_add, map_pow, map_sub, map_mul, map_ofNat,
          aeval_X] using u
      · right; symm; apply minpoly.eq_of_irreducible_of_monic negIrr _ qm; rw [eq];
        simpa only [q, resolvent, map_add, map_pow, map_sub, map_neg, map_mul, map_ofNat,
          aeval_X] using u
    · change value v (tour (star j)) = -s j; rw [← sameValue v (complementary j), eq];
      simp only [value, Fin.sum_univ_five]; exact C
  have cover (j : Fin 12) : (minpoly ℚ (s j)).rootSet K ⊆ Set.range s := by
    intro x hx; let m := minpoly ℚ (s j);
    have mint : IsIntegral ℚ (s j) := by
      rcases (data j).1 with h | h;
      · exact ⟨_, mono, h ▸ minpoly.aeval ℚ (s j)⟩
      · exact ⟨_, qm, h ▸ minpoly.aeval ℚ (s j)⟩
    have minx :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible mint)
        (aeval_eq_zero_of_mem_rootSet hx) (minpoly.monic mint)
    have conj : IsConjRoot ℚ x (s j) := minx.symm
    obtain ⟨σ, T⟩ := conj.exists_algEquiv; obtain ⟨π, B⟩ := action f r σ;
    obtain ⟨k, J⟩ := relabel π j
    exact ⟨k, (sameValue v J).symm.trans ((mapValue v σ π B j).symm.trans T)⟩
  have switch (j) : minpoly ℚ (s j) = p ↔ minpoly ℚ (s (star j)) = q := by
    rw [(data j).2, minpoly.neg]; rcases (data j).1 with u | u
    · rw [u, pd]; constructor <;> intro _;
      · simp [p, q, resolvent, add_comp, sub_comp, mul_comp, pow_comp, ofNat_comp]; ring
      rfl
    · rw [u, qd]; constructor; · exact fun e ↦ (diff e.symm).elim
      intro eq; apply False.elim; apply diff;
      calc
        p = (-1) ^ 6 * q.comp (-X) := by
          simp [p, q, resolvent, add_comp, sub_comp, mul_comp, pow_comp, ofNat_comp]; ring
        _ = q := eq
  have full : Set.range s = p.rootSet K ∪ q.rootSet K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩; rcases (data j).1 with h | h
      · left; rw [← h, mem_rootSet]; exact ⟨h ▸ mono.ne_zero, minpoly.aeval ..⟩
      · right; rw [← h, mem_rootSet]; exact ⟨h ▸ qm.ne_zero, minpoly.aeval ..⟩
    · have A := cover 0; have B := cover (star 0); rcases (data 0).1 with u | u
      · rw [u] at A; rw [(switch 0).mp u] at B; exact Set.union_subset A B
      · rw [u] at A; rcases (data (star 0)).1 with h | h
        · rw [h] at B; exact Set.union_subset B A
        · exact (diff (((switch 0).mpr h).symm.trans u)).elim
  have split (m : ℚ[X]) (I : Irreducible m) (M : m.Monic) (D : m.natDegree = 6)
    (U : ∃ j, minpoly ℚ (s j) = m) : (m.rootSet K).ncard = 6 := by
    obtain ⟨j, h⟩ := U;
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      card_rootSet_eq_natDegree I.separable (splitMin _ _ h), D]
  have both : (∃ j, minpoly ℚ (s j) = p) ∧ ∃ j, minpoly ℚ (s j) = q := by
    rcases (data 0).1 with h | h
    · exact ⟨⟨0, h⟩, ⟨_, (switch 0).mp h⟩⟩
    · refine
        ⟨⟨star 0,
            ((data _).1).resolve_right (fun e ↦ diff (((switch _).mpr e).symm.trans h))⟩,
          ⟨0, h⟩⟩
  have P := split p irr mono pd both.1; have Q := split q negIrr qm qd both.2
  have dis : Disjoint (p.rootSet K) (q.rootSet K) :=
    Set.disjoint_left.mpr
      (fun x A B ↦
        diff
          ((minpoly.eq_of_irreducible_of_monic irr (aeval_eq_zero_of_mem_rootSet A)
                mono).trans
            (minpoly.eq_of_irreducible_of_monic negIrr (aeval_eq_zero_of_mem_rootSet B)
                qm).symm))
  have C : Fintype.card (Set.range s) = 12 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, full, Set.ncard_union_eq dis, P, Q]
  have inject :=
    ((Fintype.bijective_iff_surjective_and_card (Set.rangeFactorization s)).mpr
        ⟨Set.rangeFactorization_surjective, by rw [C]; rfl⟩).injective
  exact
    ⟨fun a b h ↦ inject (Subtype.ext h), fun j ↦ (data j).1, fun j ↦ (data j).2, full, P, Q⟩

private lemma fiveThree (π : Perm (Fin 5)) (cube : π ^ 3 = 1) (N : π ≠ 1) : π.IsThreeCycle :=
  card_support_eq_three_iff.mp
    ((by decide +kernel : ∀ π : Perm (Fin 5), π ^ 3 = 1 → π ≠ 1 → π.support.card = 3) π cube
      N)

private lemma big {f : ℚ[X]} (I : Irreducible f) (r : Fin 5 ≃ f.rootSet f.SplittingField)
    (three : 3 ∣ Module.finrank ℚ f.SplittingField) :
    ∀ π ∈ alternatingGroup (Fin 5), ∃ σ : f.Gal, ∀ n, (r (π n)).val = σ (r n).val := by
  classical
  let K := f.SplittingField
  let h := r.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom f.Gal (f.rootSet K))
  have act (σ : f.Gal) (n : Fin 5) : (r (h σ n)).val = σ (r n).val := by
    change (r (r.symm (σ • r n))).val = _; rw [r.apply_symm_apply]; rfl
  have inj : Function.Injective h := by
    intro σ τ H; apply Gal.ext; intro z Z;
    obtain ⟨n, N⟩ := r.surjective (⟨z, Z⟩ : f.rootSet K); have V := congrArg Subtype.val N;
    change (r n).val = z at V; rw [← V]; exact (act σ n).symm.trans (H ▸ act τ n)
  let G := h.range;
  have factor : 3 ∣ Nat.card G :=
    (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv) ▸
      ((Gal.card_of_separable I.separable).symm ▸ three)
  let p3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨σ, S⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 factor
  have power : σ ^ 3 = 1 := S ▸ pow_orderOf_eq_one σ
  have cy : σ.val.IsThreeCycle :=
    fiveThree _ (congrArg Subtype.val power)
      (fun h ↦ by have E : σ = 1 := Subtype.ext h; rw [E, orderOf_one] at S; contradiction)
  let trans : MulAction.IsPretransitive G (Fin 5) := by
    constructor; intro a b;
    have ha := minpoly.eq_of_irreducible I (aeval_eq_zero_of_mem_rootSet (r a).property);
    have hb := minpoly.eq_of_irreducible I (aeval_eq_zero_of_mem_rootSet (r b).property)
    obtain ⟨g, H⟩ :=
      (show IsConjRoot ℚ (r b).val (r a).val from hb.symm.trans ha).exists_algEquiv
    refine ⟨⟨h g, ⟨g, rfl⟩⟩, r.injective (Subtype.ext ((act g a).trans H))⟩
  let prim :=
    MulAction.IsPreprimitive.of_prime_card (G := G) (X := Fin 5)
      (by rw [Nat.card_fin]; decide)
  have le := Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem prim cy σ.property
  intro π H; obtain ⟨g, G⟩ := le H; exact ⟨g, G ▸ act g⟩

private lemma stableIff (f : ℚ[X]) (r : Fin 5 ≃ f.rootSet f.SplittingField)
    (I : Irreducible f) (three : 3 ∣ Module.finrank ℚ f.SplittingField)
    (inj : Function.Injective (fun j ↦ value (fun i ↦ (r i).val) (tour j))) :
    let v := fun i ↦ (r i).val;
    let S := fun j ↦ value v (tour j)
    (∀ j (π : Perm (Fin 5)),
        (∃ σ : f.Gal, (∀ n, v (π n) = σ (v n)) ∧ σ (S j) = S j) ↔
          same (π ∘ tour j) (tour j)) ∧
      ∀ (σ : f.Gal), (∀ j, σ (S j) = S j) → σ = 1 := by
  classical
  intro v s
  have iff (j) (π : Perm (Fin 5)) : value v (π ∘ tour j) = s j ↔ same (π ∘ tour j) (tour j) := by
    constructor
    · intro E; obtain ⟨l, L⟩ := relabel π j;
      have C : s l = s j := (sameValue v L).symm.trans E; exact (inj C) ▸ L
    · exact sameValue v
  refine ⟨?_, ?_⟩
  · intro j π; constructor
    · rintro ⟨σ, H, E⟩; exact (iff _ _).mp ((mapValue v σ π H j).symm.trans E)
    · intro E;
      have even :=
        (by decide +kernel :
            ∀ (π : Perm (Fin 5)) j, same (π ∘ tour j) (tour j) → Perm.sign π = 1)
          π j E
      obtain ⟨σ, h⟩ := big I r three π (Perm.mem_alternatingGroup.mpr even);
      exact ⟨σ, h, (mapValue v σ π h j).trans ((iff _ _).mpr E)⟩
  · intro σ H; obtain ⟨π, P⟩ := action f r σ;
    have e := detect (π := π) (fun j ↦ (iff _ _).mp ((mapValue v σ π P j).symm.trans (H j)))
    apply Gal.ext; intro z Z;
    obtain ⟨n, N⟩ := r.surjective (⟨z, Z⟩ : f.rootSet f.SplittingField); have T := P n;
    rw [e] at T; change _ = z; have V : (r n).val = z := congrArg Subtype.val N; rw [← V];
    exact T.symm

private lemma quintIrr : Irreducible (quintic (X : ℚ[X])) := by
  let threePrime : Fact (Nat.Prime 3) := ⟨by decide⟩
  let h := quintic (X : (ZMod 3)[X]);
  have D : h.natDegree = 5 := by dsimp [h, quintic]; compute_degree!
  have M : h.Monic := by dsimp [h, quintic]; monicity!
  have cop : IsCoprime h (X ^ 9 - X) := by
    dsimp [h, quintic]; have ch : (3 : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero _ 3
    use 1 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8,
      1 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 4
    linear_combination
      (5 + 17 * X + 18 * X ^ 2 + 17 * X ^ 3 + 18 * X ^ 4 + 12 * X ^ 5 + 18 * X ^ 6 +
                      19 * X ^ 7 +
                    18 * X ^ 8 +
                  14 * X ^ 9 +
                X ^ 10 +
              X ^ 11 +
            X ^ 12 +
          X ^ 13) *
        ch
  have I : Irreducible h := by
    apply (M.irreducible_iff_lt_natDegree_lt (fun e ↦ by simp [e] at D)).mpr; intro g m d dv;
    rw [Finset.mem_Ioc, D] at d
    obtain ⟨p, ip, P⟩ :=
      WfDvdMonoid.exists_irreducible_factor (g.not_isUnit_of_natDegree_pos d.1) m.ne_zero
    have u := natDegree_le_of_dvd P m.ne_zero; have v := ip.natDegree_pos
    have n : p.natDegree = 1 ∨ p.natDegree = 2 := by omega
    have dd :=
      (ip.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := 2)).mp
        (by rcases n with e | e <;> rw [e]; decide)
    exact
      ip.not_isUnit
        (cop.isUnit_of_dvd' (P.trans dv) (by simpa [Nat.card_eq_fintype_card] using dd))
  have mon : (quintic (X : ℤ[X])).Monic := by dsimp [quintic]; monicity!
  simpa [quintic, map_ofNat] using
    (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
      (Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ mon
        (by simpa [h, quintic, map_ofNat] using I))

open Classical in
/-- **The two pentagon resolvents of the alternating quintic.**
Draw an unoriented pentagon on the five roots of $X⁵+20X+16$, and add the five products of
adjacent roots. The twelve distinct sums form two conjugacy classes of size six, with
minimal polynomials $T⁶-100T⁴+6000T²±32000T+40000$. Complementary pentagons have opposite
sums. The stabilizer of a sum acts on the roots by precisely the five rotations and five
reflections of its pentagon. Both sextics have the same splitting field as the quintic.

Source: K. Conrad, [*Galois groups as permutation groups*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisaspermgp.pdf),
Example 4.25, p. 10. The pentagon resolvents and their field identifications are derived here. -/
public theorem the_two_pentagon_resolvents_of_the_alternating_quintic :
    let f := (X ^ 5 + 20 * X + 16 : ℚ[X]);
    let L := f.SplittingField
    let p := (X ^ 6 - 100 * X ^ 4 + 6000 * X ^ 2 + 32000 * X + 40000 : ℚ[X]);
    let q := (X ^ 6 - 100 * X ^ 4 + 6000 * X ^ 2 - 32000 * X + 40000 : ℚ[X])
    Irreducible f ∧
      Nonempty (Fin 5 ≃ f.rootSet L) ∧
        Irreducible p ∧
          Irreducible q ∧
            IsSplittingField ℚ L p ∧
              IsSplittingField ℚ L q ∧
                ∀ r : Fin 5 ≃ f.rootSet L,
                  let c : Fin 12 → Fin 5 → Fin 5 :=
                    ![![0, 1, 2, 3, 4], ![0, 1, 2, 4, 3], ![0, 1, 3, 2, 4], ![0, 1, 3, 4, 2],
                      ![0, 1, 4, 2, 3], ![0, 1, 4, 3, 2], ![0, 2, 1, 3, 4], ![0, 2, 1, 4, 3],
                      ![0, 2, 3, 1, 4], ![0, 2, 4, 1, 3], ![0, 3, 1, 2, 4], ![0, 3, 2, 1, 4]]
                  let s (j : Fin 12) := ∑ k, (r (c j k)).val * (r (c j (k + 1))).val
                  Function.Injective s ∧
                    Set.range s = p.rootSet L ∪ q.rootSet L ∧
                      (p.rootSet L).ncard = 6 ∧
                        (q.rootSet L).ncard = 6 ∧
                          (∀ j, minpoly ℚ (s j) = p ∨ minpoly ℚ (s j) = q) ∧
                            (∀ j,
                                (∑ k, (r (c j (2 * k))).val * (r (c j (2 * (k + 1)))).val) =
                                  -s j) ∧
                              ∀ j (π : Perm (Fin 5)),
                                (∃ σ : f.Gal,
                                    (∀ n, (r (π n)).val = σ (r n).val) ∧ σ (s j) = s j) ↔
                                  ∃ k : Fin 5,
                                    (∀ n, π (c j n) = c j (n + k)) ∨
                                      (∀ n, π (c j n) = c j (k - n)) := by
  classical
  intro f L p q;
  let gal : IsGalois ℚ L := IsGalois.of_separable_splitting_field quintIrr.separable
  have n : Fintype.card (f.rootSet L) = 5 := by
    rw [card_rootSet_eq_natDegree quintIrr.separable (SplittingField.splits f)];
    change (quintic (X : ℚ[X])).natDegree = 5; dsimp [quintic]; compute_degree!
  let r₀ := (Fintype.equivFinOfCardEq n).symm
  have ne : p ≠ q := by
    intro T; have E := congrArg (Polynomial.eval 1) T;
    norm_num [p, q] at E
  have pp : resolvent (X : ℚ[X]) = p := by dsimp [p, resolvent]; ring
  have ip : Irreducible p := pp ▸ irr
  have pq : resolvent (-(X : ℚ[X])) = q := by dsimp [resolvent, q]; ring
  have iq : Irreducible q := pq ▸ negIrr
  have root (r : Fin 5 ≃ f.rootSet L) (i) : quintic (r i).val = 0 := by
    have E := aeval_eq_zero_of_mem_rootSet (r i).property;
    simpa only [f, quintic, map_add, map_mul, map_pow, map_ofNat, aeval_X] using E
  have orbit (r : Fin 5 ≃ f.rootSet L) := twoOrbits (K := L) criterion f r (root r)
  let s := fun j ↦ value (fun n ↦ (r₀ n).val) (tour j)
  obtain ⟨inject, mins, stars, all, pc, qc⟩ := orbit r₀
  change ∀ j, minpoly ℚ (s j) = resolvent X ∨ minpoly ℚ (s j) = resolvent (-X) at mins
  change ∀ j, s (star j) = -s j at stars
  rw [pp, pq] at mins; rw [pp] at pc; rw [pq] at qc
  have three : 3 ∣ finrank ℚ L := by
    rcases mins 0 with h | h
    · have M := ip.natDegree_dvd_finrank (splitMin _ _ h);
      rw [show p.natDegree = 6 by dsimp [p]; compute_degree!] at M;
      exact dvd_trans (by decide : 3 ∣ 6) M
    · have M := iq.natDegree_dvd_finrank (splitMin _ _ h);
      rw [show q.natDegree = 6 by dsimp [q]; compute_degree!] at M;
      exact dvd_trans (by decide : 3 ∣ 6) M
  have detect := (stableIff f r₀ quintIrr three inject).2
  have split (m : ℚ[X]) (Q : m = p ∨ m = q) : IsSplittingField ℚ L m := by
    let H := adjoin ℚ (m.rootSet L)
    have mem (j) : s j ∈ H := by
      have P (k) (e : minpoly ℚ (s k) = m) : s k ∈ H :=
        subset_adjoin ℚ _
          ((mem_rootSet_of_ne (e ▸ minpoly.ne_zero (IsIntegral.of_finite ℚ (s k)))).mpr
            (e ▸ minpoly.aeval ℚ _))
      rcases Q with rfl | rfl <;> rcases mins j with u | u
      · exact P _ u
      · have h : minpoly ℚ (s (star j)) = p := by
          rw [stars, minpoly.neg, u, show q.natDegree = 6 by dsimp [q]; compute_degree!];
          simp [p, q, add_comp, sub_comp, mul_comp, pow_comp, ofNat_comp]; ring
        have E := H.neg_mem (P _ h); simpa only [stars, neg_neg] using E
      · have h : minpoly ℚ (s (star j)) = q := by
          rw [stars, minpoly.neg, u, show p.natDegree = 6 by dsimp [p]; compute_degree!];
          simp [p, q, add_comp, sub_comp, mul_comp, pow_comp, ofNat_comp]; ring
        have E := H.neg_mem (P _ h); simpa only [stars, neg_neg] using E
      · exact P _ u
    have top : H = ⊤ := by
      rw [← IsGalois.fixedField_fixingSubgroup H];
      suffices G : H.fixingSubgroup = ⊥ by rw [G, fixedField_bot]
      apply eq_bot_iff.mpr; intro σ hσ;
      exact detect σ (fun j ↦ (IntermediateField.mem_fixingSubgroup_iff ..).mp hσ _ (mem j))
    have nr : (m.rootSet L).Nonempty :=
      (Set.ncard_pos (s := m.rootSet L)).mp
        (by
          rcases Q with rfl | rfl;
          exacts [pc ▸ (by decide : 0 < 6), qc ▸ (by decide : 0 < 6)])
    obtain ⟨a, A⟩ := nr;
    have M : m.Monic := by rcases Q with rfl | rfl <;> dsimp [p, q] <;> monicity!
    have I : Irreducible m := Q.elim (fun e ↦ e ▸ ip) (fun e ↦ e ▸ iq)
    refine
      ⟨splitMin a m
          (minpoly.eq_of_irreducible_of_monic I (aeval_eq_zero_of_mem_rootSet A) M).symm,
        ?_⟩
    rw [←
      adjoin_toSubalgebra_of_isAlgebraic (fun x _ ↦ (IsIntegral.of_finite ℚ x).isAlgebraic)];
    change H.toSubalgebra = ⊤; rw [top]; rfl
  refine ⟨quintIrr, ⟨r₀⟩, ip, iq, split p (Or.inl rfl), split q (Or.inr rfl), ?_⟩
  intro r c v; obtain ⟨inj, M, S, E, P, Q⟩ := orbit r; rw [pp, pq] at M E; rw [pp] at P;
  rw [pq] at Q
  refine
    ⟨inj, E, P, Q, M, fun j ↦ (sameValue (fun n ↦ (r n).val) (complementary j)).trans (S j),
      (stableIff f r quintIrr three inj).1⟩

end MetaMathlibExt
