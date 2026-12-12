/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-! # Pair sums of the alternating septic -/

namespace MetaMathlibExt
open Polynomial
private abbrev resolvent {R : Type*} [Ring R] (x : R) :=
  110592 + 1161216 * x + 4064256 * x ^ 2 + 4741632 * x ^ 3 - 665856 * x ^ 7 + 80640 * x ^ 8 -
          166208 * x ^ 9 -
        2736 * x ^ 14 +
      1400 * x ^ 15 +
    x ^ 21

private abbrev factor5Row0 {R : Type*} [Ring R] (x : R) :=
  3 + 3 * x ^ 2 + 2 * x ^ 3 + x ^ 4 + 2 * x ^ 5 + x ^ 7

private lemma factor5Row0Power2 :
    factor5Row0 (X : (ZMod 5)[X]) ∣ X ^ 25 - (2 + 4 * X + 3 * X ^ 3 + 3 * X ^ 4) := by
  let f := factor5Row0 (X : (ZMod 5)[X]); let z := AdjoinRoot.root f
  have rel : 3 + 3 * z ^ 2 + 2 * z ^ 3 + z ^ 4 + 2 * z ^ 5 + z ^ 7 = 0 := by
    have H := AdjoinRoot.mk_self (f := f);
    simp only [f, factor5Row0, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X] at H;
    linear_combination H
  have ch : (5 : AdjoinRoot f) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (AdjoinRoot.mk f) (CharP.cast_eq_zero ((ZMod 5)[X]) 5)
  have h3 : z ^ 3 = z ^ 3 := by
    calc
      _ = (z ^ 1) ^ 2 * z := by ring
      _ = _ := by
        rw [pow_one]
        ring
  have h6 : z ^ 6 = z ^ 6 := by
    calc
      _ = (z ^ 3) ^ 2 := by ring
      _ = _ := by
        rw [h3]
        ring
  have h12 : z ^ 12 = 2 + 4 * z + 3 * z ^ 3 + 3 * z ^ 4 + z ^ 5 + z ^ 6 := by
    calc
      _ = (z ^ 6) ^ 2 := by ring
      _ = _ := by
        rw [h6]
        linear_combination
          (1 + 2 * z + 4 * z ^ 2 + 3 * z ^ 3 + z ^ 5) * rel +
            (-1 - 2 * z - 3 * z ^ 2 - 4 * z ^ 3 - 4 * z ^ 4 - 5 * z ^ 5 - 3 * z ^ 6 -
                      3 * z ^ 7 -
                    2 * z ^ 8 -
                  z ^ 9 -
                z ^ 10) *
              ch
  have h25 : z ^ 25 = 2 + 4 * z + 3 * z ^ 3 + 3 * z ^ 4 := by
    calc
      _ = (z ^ 12) ^ 2 * z := by ring
      _ = _ := by
        rw [h12]
        linear_combination
          (1 + z ^ 2 + 2 * z ^ 3 + 2 * z ^ 5 + z ^ 6) * rel +
            (-1 + 2 * z ^ 2 + z ^ 3 + z ^ 4 + 4 * z ^ 5 + 4 * z ^ 6 + 2 * z ^ 7 + 3 * z ^ 8 +
                    2 * z ^ 9 +
                  z ^ 10 +
                z ^ 11) *
              ch
  apply AdjoinRoot.mk_eq_zero.mp;
  change (AdjoinRoot.mk f) (X ^ 25 - (2 + 4 * X + 3 * X ^ 3 + 3 * X ^ 4)) = 0
  simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X];
  exact sub_eq_zero.mpr h25

private lemma factor5Row0Coprime2 : IsCoprime (factor5Row0 (X : (ZMod 5)[X])) (X ^ 25 - X) := by
  let g := factor5Row0 (X : (ZMod 5)[X]);
  let t : (ZMod 5)[X] := 2 + 4 * X + 3 * X ^ 3 + 3 * X ^ 4
  obtain ⟨b, H⟩ := factor5Row0Power2; change X ^ 25 - t = g * b at H
  have A : IsCoprime g (t - X) := by
    dsimp [g, t, factor5Row0]; have ch : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
    use 4 * X + 2 * X ^ 2 + X ^ 3, 3 + 2 * X + 4 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 5 + 3 * X ^ 6
    linear_combination
      (1 + 5 * X + 4 * X ^ 2 + 8 * X ^ 3 + 7 * X ^ 4 + 7 * X ^ 5 + 9 * X ^ 6 + 4 * X ^ 7 +
              3 * X ^ 8 +
            4 * X ^ 9 +
          2 * X ^ 10) *
        ch
  obtain ⟨a, c, C⟩ := A; use a - c * b, c; linear_combination C + c * H

private lemma factor5Row0Power3 :
    factor5Row0 (X : (ZMod 5)[X]) ∣ X ^ 125 - (1 + 3 * X + 3 * X ^ 2 + X ^ 4 + 3 * X ^ 5) := by
  let f := factor5Row0 (X : (ZMod 5)[X]); let z := AdjoinRoot.root f
  have rel : 3 + 3 * z ^ 2 + 2 * z ^ 3 + z ^ 4 + 2 * z ^ 5 + z ^ 7 = 0 := by
    have H := AdjoinRoot.mk_self (f := f);
    simp only [f, factor5Row0, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X] at H;
    linear_combination H
  have ch : (5 : AdjoinRoot f) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (AdjoinRoot.mk f) (CharP.cast_eq_zero ((ZMod 5)[X]) 5)
  have h3 : z ^ 3 = z ^ 3 := by
    calc
      _ = (z ^ 1) ^ 2 * z := by ring
      _ = _ := by
        rw [pow_one]
        ring
  have h7 : z ^ 7 = 2 + 2 * z ^ 2 + 3 * z ^ 3 + 4 * z ^ 4 + 3 * z ^ 5 := by
    calc
      _ = (z ^ 3) ^ 2 * z := by ring
      _ = _ := by
        rw [h3]
        linear_combination (1) * rel + (-1 - z ^ 2 - z ^ 3 - z ^ 4 - z ^ 5) * ch
  have h15 : z ^ 15 = 2 + 2 * z + 4 * z ^ 2 + 2 * z ^ 3 + 3 * z ^ 4 := by
    calc
      _ = (z ^ 7) ^ 2 * z := by ring
      _ = _ := by
        rw [h7]
        linear_combination
          (1 + 4 * z + z ^ 2 + 4 * z ^ 3 + 4 * z ^ 4) * rel +
            (-1 - 2 * z - 2 * z ^ 2 - 4 * z ^ 3 - 3 * z ^ 4 - z ^ 6 + 2 * z ^ 7 + 4 * z ^ 8 +
                    5 * z ^ 9 +
                  4 * z ^ 10 +
                z ^ 11) *
              ch
  have h31 : z ^ 31 = 3 * z + z ^ 2 + 4 * z ^ 3 + 3 * z ^ 4 + z ^ 5 := by
    calc
      _ = (z ^ 15) ^ 2 * z := by ring
      _ = _ := by
        rw [h15]
        linear_combination
          (2 * z + 4 * z ^ 2) * rel +
            (-z - z ^ 2 + 2 * z ^ 3 + z ^ 4 + 5 * z ^ 5 + 4 * z ^ 6 + 4 * z ^ 7 + 2 * z ^ 8 +
                z ^ 9) *
              ch
  have h62 : z ^ 62 = 1 + 2 * z ^ 2 + 2 * z ^ 3 + 4 * z ^ 4 := by
    calc
      _ = (z ^ 31) ^ 2 := by ring
      _ = _ := by
        rw [h31]
        linear_combination
          (3 + z ^ 2 + z ^ 3) * rel +
            (-2 - z ^ 2 - z ^ 3 + 3 * z ^ 4 + 3 * z ^ 5 + 5 * z ^ 6 + 4 * z ^ 7 + 3 * z ^ 8 +
                z ^ 9) *
              ch
  have h125 : z ^ 125 = 1 + 3 * z + 3 * z ^ 2 + z ^ 4 + 3 * z ^ 5 := by
    calc
      _ = (z ^ 62) ^ 2 * z := by ring
      _ = _ := by
        rw [h62]
        linear_combination
          (3 + z + z ^ 2) * rel +
            (-2 - z - 3 * z ^ 2 - z ^ 3 - z ^ 4 + z ^ 6 + 3 * z ^ 7 + 3 * z ^ 8 + 3 * z ^ 9) *
              ch
  apply AdjoinRoot.mk_eq_zero.mp;
  change (AdjoinRoot.mk f) (X ^ 125 - (1 + 3 * X + 3 * X ^ 2 + X ^ 4 + 3 * X ^ 5)) = 0
  simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, map_one, AdjoinRoot.mk_X];
  exact sub_eq_zero.mpr h125

private lemma factor5Row0Coprime3 : IsCoprime (factor5Row0 (X : (ZMod 5)[X])) (X ^ 125 - X) := by
  let g := factor5Row0 (X : (ZMod 5)[X]);
  let t : (ZMod 5)[X] := 1 + 3 * X + 3 * X ^ 2 + X ^ 4 + 3 * X ^ 5
  obtain ⟨b, H⟩ := factor5Row0Power3; change X ^ 125 - t = g * b at H
  have A : IsCoprime g (t - X) := by
    dsimp [g, t, factor5Row0]; have ch : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
    use 3 + 4 * X + 2 * X ^ 2 + X ^ 3 + 3 * X ^ 4, 2 + 4 * X + X ^ 2 + 4 * X ^ 4 + 4 * X ^ 6
    linear_combination
      (2 + 4 * X + 6 * X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 7 * X ^ 5 + 10 * X ^ 6 + 5 * X ^ 7 +
                5 * X ^ 8 +
              4 * X ^ 9 +
            X ^ 10 +
          3 * X ^ 11) *
        ch
  obtain ⟨a, c, C⟩ := A; use a - c * b, c; linear_combination C + c * H

private lemma factor5Row0Irr : Irreducible (factor5Row0 (X : (ZMod 5)[X])) := by
  let primeModulus : Fact (Nat.Prime 5) := ⟨by decide⟩
  let g := factor5Row0 (X : (ZMod 5)[X]);
  have D : g.natDegree = 7 := by dsimp [g, factor5Row0]; compute_degree!
  have M : g.Monic := by dsimp [g, factor5Row0]; monicity!
  apply (M.irreducible_iff_lt_natDegree_lt (fun e ↦ by simp [e] at D)).mpr
  intro h mon deg dv; rw [Finset.mem_Ioc, D] at deg
  obtain ⟨a, I, div⟩ :=
    WfDvdMonoid.exists_irreducible_factor (h.not_isUnit_of_natDegree_pos deg.1) mon.ne_zero
  have le := natDegree_le_of_dvd div mon.ne_zero; have pos := I.natDegree_pos
  have stop (k : ℕ) (d : a.natDegree ∣ k) (c : IsCoprime g (X ^ 5 ^ k - X)) : False := by
    have V := (I.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := k)).mp d
    exact
      I.not_isUnit
        (c.isUnit_of_dvd' (div.trans dv) (by simpa [Nat.card_eq_fintype_card] using V))
  have v : a.natDegree = 1 ∨ a.natDegree = 2 ∨ a.natDegree = 3 := by omega
  rcases v with h | h | h
  · exact stop 2 (by rw [h]; decide) factor5Row0Coprime2
  · exact stop 2 (by rw [h]) factor5Row0Coprime2
  · exact stop 3 (by rw [h]) factor5Row0Coprime3

private abbrev factor5Row1 {R : Type*} [Ring R] (x : R) :=
  3 + 3 * x + x ^ 2 + 4 * x ^ 3 + x ^ 4 + 4 * x ^ 5 + x ^ 7

private lemma factor5Row1Power2 :
    factor5Row1 (X : (ZMod 5)[X]) ∣
      X ^ 25 - (2 * X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 5 + 2 * X ^ 6) := by
  let f := factor5Row1 (X : (ZMod 5)[X]); let z := AdjoinRoot.root f
  have rel : 3 + 3 * z + z ^ 2 + 4 * z ^ 3 + z ^ 4 + 4 * z ^ 5 + z ^ 7 = 0 := by
    have H := AdjoinRoot.mk_self (f := f);
    simp only [f, factor5Row1, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X] at H;
    linear_combination H
  have ch : (5 : AdjoinRoot f) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (AdjoinRoot.mk f) (CharP.cast_eq_zero ((ZMod 5)[X]) 5)
  have h3 : z ^ 3 = z ^ 3 := by
    calc
      _ = (z ^ 1) ^ 2 * z := by ring
      _ = _ := by
        rw [pow_one]
        ring
  have h6 : z ^ 6 = z ^ 6 := by
    calc
      _ = (z ^ 3) ^ 2 := by ring
      _ = _ := by
        rw [h3]
        ring
  have h12 : z ^ 12 = 4 + 3 * z + 3 * z ^ 4 + z ^ 6 := by
    calc
      _ = (z ^ 6) ^ 2 := by ring
      _ = _ := by
        rw [h6]
        linear_combination
          (2 + 2 * z + 4 * z ^ 2 + z ^ 3 + z ^ 5) * rel +
            (-2 - 3 * z - 4 * z ^ 2 - 5 * z ^ 3 - 4 * z ^ 4 - 6 * z ^ 5 - 4 * z ^ 6 -
                      4 * z ^ 7 -
                    2 * z ^ 8 -
                  z ^ 9 -
                z ^ 10) *
              ch
  have h25 : z ^ 25 = 2 * z ^ 2 + 4 * z ^ 3 + 2 * z ^ 4 + 4 * z ^ 5 + 2 * z ^ 6 := by
    calc
      _ = (z ^ 12) ^ 2 * z := by ring
      _ = _ := by
        rw [h12]
        linear_combination
          (2 * z + 2 * z ^ 2 + 4 * z ^ 3 + 2 * z ^ 4 + z ^ 6) * rel +
            (2 * z + 2 * z ^ 2 - 3 * z ^ 3 - 6 * z ^ 4 - 3 * z ^ 6 - 3 * z ^ 7 - 3 * z ^ 8 -
                  z ^ 9 -
                z ^ 10) *
              ch
  apply AdjoinRoot.mk_eq_zero.mp;
  change
    (AdjoinRoot.mk f) (X ^ 25 - (2 * X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 5 + 2 * X ^ 6)) =
      0
  simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X];
  exact sub_eq_zero.mpr h25

private lemma factor5Row1Coprime2 : IsCoprime (factor5Row1 (X : (ZMod 5)[X])) (X ^ 25 - X) := by
  let g := factor5Row1 (X : (ZMod 5)[X]);
  let t : (ZMod 5)[X] := 2 * X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 5 + 2 * X ^ 6
  obtain ⟨b, H⟩ := factor5Row1Power2; change X ^ 25 - t = g * b at H
  have A : IsCoprime g (t - X) := by
    dsimp [g, t, factor5Row1]; have ch : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
    use 2 + 4 * X + 4 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5,
      3 + 2 * X + 2 * X ^ 2 + 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6
    linear_combination
      (1 + 3 * X + 6 * X ^ 2 + 10 * X ^ 3 + 12 * X ^ 4 + 17 * X ^ 5 + 18 * X ^ 6 +
                    15 * X ^ 7 +
                  16 * X ^ 8 +
                12 * X ^ 9 +
              8 * X ^ 10 +
            4 * X ^ 11 +
          2 * X ^ 12) *
        ch
  obtain ⟨a, c, C⟩ := A; use a - c * b, c; linear_combination C + c * H

private lemma factor5Row1Power3 :
    factor5Row1 (X : (ZMod 5)[X]) ∣
      X ^ 125 - (2 * X + 2 * X ^ 2 + 3 * X ^ 3 + 4 * X ^ 4 + X ^ 5 + 2 * X ^ 6) := by
  let f := factor5Row1 (X : (ZMod 5)[X]); let z := AdjoinRoot.root f
  have rel : 3 + 3 * z + z ^ 2 + 4 * z ^ 3 + z ^ 4 + 4 * z ^ 5 + z ^ 7 = 0 := by
    have H := AdjoinRoot.mk_self (f := f);
    simp only [f, factor5Row1, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X] at H;
    linear_combination H
  have ch : (5 : AdjoinRoot f) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (AdjoinRoot.mk f) (CharP.cast_eq_zero ((ZMod 5)[X]) 5)
  have h3 : z ^ 3 = z ^ 3 := by
    calc
      _ = (z ^ 1) ^ 2 * z := by ring
      _ = _ := by
        rw [pow_one]
        ring
  have h7 : z ^ 7 = 2 + 2 * z + 4 * z ^ 2 + z ^ 3 + 4 * z ^ 4 + z ^ 5 := by
    calc
      _ = (z ^ 3) ^ 2 * z := by ring
      _ = _ := by
        rw [h3]
        linear_combination (1) * rel + (-1 - z - z ^ 2 - z ^ 3 - z ^ 4 - z ^ 5) * ch
  have h15 : z ^ 15 = 3 + 3 * z + 3 * z ^ 2 + 3 * z ^ 4 + 4 * z ^ 6 := by
    calc
      _ = (z ^ 7) ^ 2 * z := by ring
      _ = _ := by
        rw [h7]
        linear_combination
          (4 + 3 * z + 4 * z ^ 2 + 3 * z ^ 3 + z ^ 4) * rel +
            (-3 - 4 * z - 4 * z ^ 2 - 4 * z ^ 3 - 3 * z ^ 4 - z ^ 5 - z ^ 6 + 2 * z ^ 7 +
                  2 * z ^ 9 +
                z ^ 10) *
              ch
  have h31 : z ^ 31 = 3 + z + z ^ 2 + 4 * z ^ 5 + 2 * z ^ 6 := by
    calc
      _ = (z ^ 15) ^ 2 * z := by ring
      _ = _ := by
        rw [h15]
        linear_combination
          (4 + 2 * z + 4 * z ^ 2 + 4 * z ^ 3 + z ^ 6) * rel +
            (-3 - 2 * z - z ^ 2 - 3 * z ^ 3 - 2 * z ^ 4 - 3 * z ^ 5 - 3 * z ^ 6 + 3 * z ^ 7 +
                        z ^ 8 +
                      5 * z ^ 9 -
                    z ^ 10 +
                  4 * z ^ 11 +
                3 * z ^ 13) *
              ch
  have h62 : z ^ 62 = 1 + 2 * z + 4 * z ^ 2 + 2 * z ^ 4 + 2 * z ^ 6 := by
    calc
      _ = (z ^ 31) ^ 2 := by ring
      _ = _ := by
        rw [h31]
        linear_combination
          (1 + 2 * z + 2 * z ^ 2 + z ^ 4 + 4 * z ^ 5) * rel +
            (1 - z - 2 * z ^ 2 - 2 * z ^ 3 - 3 * z ^ 4 - z ^ 5 - z ^ 6 - z ^ 7 - 3 * z ^ 8 -
                  2 * z ^ 9 +
                3 * z ^ 11) *
              ch
  have h125 : z ^ 125 = 2 * z + 2 * z ^ 2 + 3 * z ^ 3 + 4 * z ^ 4 + z ^ 5 + 2 * z ^ 6 := by
    calc
      _ = (z ^ 62) ^ 2 * z := by ring
      _ = _ := by
        rw [h62]
        linear_combination
          (3 * z + z ^ 2 + z ^ 3 + 2 * z ^ 4 + 4 * z ^ 6) * rel +
            (-2 * z - 2 * z ^ 2 - 2 * z ^ 4 + z ^ 5 - 5 * z ^ 6 - z ^ 7 - z ^ 8 - z ^ 9 -
                  z ^ 10 -
                2 * z ^ 11) *
              ch
  apply AdjoinRoot.mk_eq_zero.mp;
  change
    (AdjoinRoot.mk f)
        (X ^ 125 - (2 * X + 2 * X ^ 2 + 3 * X ^ 3 + 4 * X ^ 4 + X ^ 5 + 2 * X ^ 6)) =
      0
  simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X];
  exact sub_eq_zero.mpr h125

private lemma factor5Row1Coprime3 : IsCoprime (factor5Row1 (X : (ZMod 5)[X])) (X ^ 125 - X) := by
  let g := factor5Row1 (X : (ZMod 5)[X]);
  let t : (ZMod 5)[X] := 2 * X + 2 * X ^ 2 + 3 * X ^ 3 + 4 * X ^ 4 + X ^ 5 + 2 * X ^ 6
  obtain ⟨b, H⟩ := factor5Row1Power3; change X ^ 125 - t = g * b at H
  have A : IsCoprime g (t - X) := by
    dsimp [g, t, factor5Row1]; have ch : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
    use 2 + 4 * X + 3 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5,
      2 + 3 * X + X ^ 2 + 4 * X ^ 3 + 3 * X ^ 4 + 3 * X ^ 5 + 4 * X ^ 6
    linear_combination
      (1 + 4 * X + 6 * X ^ 2 + 8 * X ^ 3 + 10 * X ^ 4 + 12 * X ^ 5 + 13 * X ^ 6 + 12 * X ^ 7 +
                  11 * X ^ 8 +
                8 * X ^ 9 +
              7 * X ^ 10 +
            2 * X ^ 11 +
          2 * X ^ 12) *
        ch
  obtain ⟨a, c, C⟩ := A; use a - c * b, c; linear_combination C + c * H

private lemma factor5Row1Irr : Irreducible (factor5Row1 (X : (ZMod 5)[X])) := by
  let primeModulus : Fact (Nat.Prime 5) := ⟨by decide⟩
  let g := factor5Row1 (X : (ZMod 5)[X]);
  have D : g.natDegree = 7 := by dsimp [g, factor5Row1]; compute_degree!
  have M : g.Monic := by dsimp [g, factor5Row1]; monicity!
  apply (M.irreducible_iff_lt_natDegree_lt (fun e ↦ by simp [e] at D)).mpr
  intro h mon deg dv; rw [Finset.mem_Ioc, D] at deg
  obtain ⟨a, I, div⟩ :=
    WfDvdMonoid.exists_irreducible_factor (h.not_isUnit_of_natDegree_pos deg.1) mon.ne_zero
  have le := natDegree_le_of_dvd div mon.ne_zero; have pos := I.natDegree_pos
  have stop (k : ℕ) (d : a.natDegree ∣ k) (c : IsCoprime g (X ^ 5 ^ k - X)) : False := by
    have V := (I.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := k)).mp d
    exact
      I.not_isUnit
        (c.isUnit_of_dvd' (div.trans dv) (by simpa [Nat.card_eq_fintype_card] using V))
  have v : a.natDegree = 1 ∨ a.natDegree = 2 ∨ a.natDegree = 3 := by omega
  rcases v with h | h | h
  · exact stop 2 (by rw [h]; decide) factor5Row1Coprime2
  · exact stop 2 (by rw [h]) factor5Row1Coprime2
  · exact stop 3 (by rw [h]) factor5Row1Coprime3

private abbrev factor5Row2 {R : Type*} [Ring R] (x : R) :=
  3 + x + 4 * x ^ 2 + 2 * x ^ 3 + 3 * x ^ 4 + 4 * x ^ 5 + x ^ 7

private lemma factor5Row2Power2 :
    factor5Row2 (X : (ZMod 5)[X]) ∣ X ^ 25 - (1 + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4) := by
  let f := factor5Row2 (X : (ZMod 5)[X]); let z := AdjoinRoot.root f
  have rel : 3 + z + 4 * z ^ 2 + 2 * z ^ 3 + 3 * z ^ 4 + 4 * z ^ 5 + z ^ 7 = 0 := by
    have H := AdjoinRoot.mk_self (f := f);
    simp only [f, factor5Row2, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X] at H;
    linear_combination H
  have ch : (5 : AdjoinRoot f) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (AdjoinRoot.mk f) (CharP.cast_eq_zero ((ZMod 5)[X]) 5)
  have h3 : z ^ 3 = z ^ 3 := by
    calc
      _ = (z ^ 1) ^ 2 * z := by ring
      _ = _ := by
        rw [pow_one]
        ring
  have h6 : z ^ 6 = z ^ 6 := by
    calc
      _ = (z ^ 3) ^ 2 := by ring
      _ = _ := by
        rw [h3]
        ring
  have h12 : z ^ 12 = 3 * z + 4 * z ^ 3 + 3 * z ^ 4 + 2 * z ^ 5 := by
    calc
      _ = (z ^ 6) ^ 2 := by ring
      _ = _ := by
        rw [h6]
        linear_combination
          (4 * z + 2 * z ^ 2 + z ^ 3 + z ^ 5) * rel +
            (-3 * z - 2 * z ^ 2 - 5 * z ^ 3 - 4 * z ^ 4 - 5 * z ^ 5 - 5 * z ^ 6 - 3 * z ^ 7 -
                    2 * z ^ 8 -
                  z ^ 9 -
                z ^ 10) *
              ch
  have h25 : z ^ 25 = 1 + 2 * z ^ 2 + 2 * z ^ 3 + 3 * z ^ 4 := by
    calc
      _ = (z ^ 12) ^ 2 * z := by ring
      _ = _ := by
        rw [h12]
        linear_combination
          (3 + 4 * z + 4 * z ^ 2 + 2 * z ^ 3 + 4 * z ^ 4) * rel +
            (-2 - 3 * z - 6 * z ^ 2 - 5 * z ^ 3 - 10 * z ^ 4 - 4 * z ^ 5 - 6 * z ^ 6 - z ^ 7 +
                  z ^ 9 +
                2 * z ^ 10) *
              ch
  apply AdjoinRoot.mk_eq_zero.mp;
  change (AdjoinRoot.mk f) (X ^ 25 - (1 + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4)) = 0
  simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, map_one, AdjoinRoot.mk_X];
  exact sub_eq_zero.mpr h25

private lemma factor5Row2Coprime2 : IsCoprime (factor5Row2 (X : (ZMod 5)[X])) (X ^ 25 - X) := by
  let g := factor5Row2 (X : (ZMod 5)[X]);
  let t : (ZMod 5)[X] := 1 + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4
  obtain ⟨b, H⟩ := factor5Row2Power2; change X ^ 25 - t = g * b at H
  have A : IsCoprime g (t - X) := by
    dsimp [g, t, factor5Row2]; have ch : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
    use 4 + X + 3 * X ^ 2 + 3 * X ^ 3,
      4 + 2 * X + 3 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + 3 * X ^ 5 + 4 * X ^ 6
    linear_combination
      (3 + X + 7 * X ^ 2 + 7 * X ^ 3 + 10 * X ^ 4 + 11 * X ^ 5 + 7 * X ^ 6 + 7 * X ^ 7 +
              6 * X ^ 8 +
            4 * X ^ 9 +
          3 * X ^ 10) *
        ch
  obtain ⟨a, c, C⟩ := A; use a - c * b, c; linear_combination C + c * H

private lemma factor5Row2Power3 :
    factor5Row2 (X : (ZMod 5)[X]) ∣ X ^ 125 - (2 * X ^ 2 + 4 * X ^ 4 + X ^ 5) := by
  let f := factor5Row2 (X : (ZMod 5)[X]); let z := AdjoinRoot.root f
  have rel : 3 + z + 4 * z ^ 2 + 2 * z ^ 3 + 3 * z ^ 4 + 4 * z ^ 5 + z ^ 7 = 0 := by
    have H := AdjoinRoot.mk_self (f := f);
    simp only [f, factor5Row2, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X] at H;
    linear_combination H
  have ch : (5 : AdjoinRoot f) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (AdjoinRoot.mk f) (CharP.cast_eq_zero ((ZMod 5)[X]) 5)
  have h3 : z ^ 3 = z ^ 3 := by
    calc
      _ = (z ^ 1) ^ 2 * z := by ring
      _ = _ := by
        rw [pow_one]
        ring
  have h7 : z ^ 7 = 2 + 4 * z + z ^ 2 + 3 * z ^ 3 + 2 * z ^ 4 + z ^ 5 := by
    calc
      _ = (z ^ 3) ^ 2 * z := by ring
      _ = _ := by
        rw [h3]
        linear_combination (1) * rel + (-1 - z - z ^ 2 - z ^ 3 - z ^ 4 - z ^ 5) * ch
  have h15 : z ^ 15 = 1 + z + z ^ 2 + z ^ 3 + 2 * z ^ 5 + z ^ 6 := by
    calc
      _ = (z ^ 7) ^ 2 * z := by ring
      _ = _ := by
        rw [h7]
        linear_combination
          (3 + z ^ 2 + 4 * z ^ 3 + z ^ 4) * rel + (-2 + 2 * z ^ 6 - z ^ 8 + z ^ 9) * ch
  have h31 : z ^ 31 = 1 + 2 * z + 2 * z ^ 2 + 3 * z ^ 3 + 2 * z ^ 5 + 4 * z ^ 6 := by
    calc
      _ = (z ^ 15) ^ 2 * z := by ring
      _ = _ := by
        rw [h15]
        linear_combination
          (3 + 2 * z + 2 * z ^ 2 + 3 * z ^ 3 + 4 * z ^ 5 + z ^ 6) * rel +
            (-2 - 2 * z - 4 * z ^ 2 - 5 * z ^ 3 - 4 * z ^ 4 - 9 * z ^ 5 - 5 * z ^ 6 -
                      6 * z ^ 7 -
                    4 * z ^ 8 -
                  2 * z ^ 9 -
                4 * z ^ 10) *
              ch
  have h62 : z ^ 62 = 1 + 4 * z ^ 2 + 4 * z ^ 4 + 4 * z ^ 5 + 2 * z ^ 6 := by
    calc
      _ = (z ^ 31) ^ 2 := by ring
      _ = _ := by
        rw [h31]
        linear_combination
          (3 * z + 2 * z ^ 2 + z ^ 4 + z ^ 5) * rel +
            (-z - z ^ 2 - z ^ 4 - z ^ 5 + 2 * z ^ 7 + 4 * z ^ 8 + 3 * z ^ 9 + 3 * z ^ 11 +
                3 * z ^ 12) *
              ch
  have h125 : z ^ 125 = 2 * z ^ 2 + 4 * z ^ 4 + z ^ 5 := by
    calc
      _ = (z ^ 62) ^ 2 * z := by ring
      _ = _ := by
        rw [h62]
        linear_combination
          (2 * z + 2 * z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + 4 * z ^ 6) * rel +
            (-z - 2 * z ^ 2 - z ^ 3 - 4 * z ^ 4 + z ^ 5 - 5 * z ^ 6 + 3 * z ^ 7 + z ^ 8 +
                      3 * z ^ 9 +
                    3 * z ^ 10 +
                  3 * z ^ 11 +
                3 * z ^ 12) *
              ch
  apply AdjoinRoot.mk_eq_zero.mp;
  change (AdjoinRoot.mk f) (X ^ 125 - (2 * X ^ 2 + 4 * X ^ 4 + X ^ 5)) = 0
  simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X];
  exact sub_eq_zero.mpr h125

private lemma factor5Row2Coprime3 : IsCoprime (factor5Row2 (X : (ZMod 5)[X])) (X ^ 125 - X) := by
  let g := factor5Row2 (X : (ZMod 5)[X]); let t : (ZMod 5)[X] := 2 * X ^ 2 + 4 * X ^ 4 + X ^ 5
  obtain ⟨b, H⟩ := factor5Row2Power3; change X ^ 125 - t = g * b at H
  have A : IsCoprime g (t - X) := by
    dsimp [g, t, factor5Row2]; have ch : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
    use 2 + 3 * X ^ 2 + 2 * X ^ 4, 2 + X + 4 * X ^ 2 + 2 * X ^ 4 + 3 * X ^ 5 + 3 * X ^ 6
    linear_combination
      (1 + 4 * X ^ 2 + X ^ 3 + 8 * X ^ 4 + 4 * X ^ 5 + 7 * X ^ 6 + 5 * X ^ 7 + 4 * X ^ 8 +
              5 * X ^ 9 +
            3 * X ^ 10 +
          X ^ 11) *
        ch
  obtain ⟨a, c, C⟩ := A; use a - c * b, c; linear_combination C + c * H

private lemma factor5Row2Irr : Irreducible (factor5Row2 (X : (ZMod 5)[X])) := by
  let primeModulus : Fact (Nat.Prime 5) := ⟨by decide⟩
  let g := factor5Row2 (X : (ZMod 5)[X]);
  have D : g.natDegree = 7 := by dsimp [g, factor5Row2]; compute_degree!
  have M : g.Monic := by dsimp [g, factor5Row2]; monicity!
  apply (M.irreducible_iff_lt_natDegree_lt (fun e ↦ by simp [e] at D)).mpr
  intro h mon deg dv; rw [Finset.mem_Ioc, D] at deg
  obtain ⟨a, I, div⟩ :=
    WfDvdMonoid.exists_irreducible_factor (h.not_isUnit_of_natDegree_pos deg.1) mon.ne_zero
  have le := natDegree_le_of_dvd div mon.ne_zero; have pos := I.natDegree_pos
  have stop (k : ℕ) (d : a.natDegree ∣ k) (c : IsCoprime g (X ^ 5 ^ k - X)) : False := by
    have V := (I.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := k)).mp d
    exact
      I.not_isUnit
        (c.isUnit_of_dvd' (div.trans dv) (by simpa [Nat.card_eq_fintype_card] using V))
  have v : a.natDegree = 1 ∨ a.natDegree = 2 ∨ a.natDegree = 3 := by omega
  rcases v with h | h | h
  · exact stop 2 (by rw [h]; decide) factor5Row2Coprime2
  · exact stop 2 (by rw [h]) factor5Row2Coprime2
  · exact stop 3 (by rw [h]) factor5Row2Coprime3

private lemma profile5 :
    resolvent (X : (ZMod 5)[X]) = factor5Row0 X * factor5Row1 X * factor5Row2 X := by
  dsimp [resolvent, factor5Row0, factor5Row1, factor5Row2];
  have ch : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
  linear_combination
    (22113 + 232236 * X + 812835 * X ^ 2 + 948297 * X ^ 3 - 33 * X ^ 4 - 63 * X ^ 5 -
                                  55 * X ^ 6 -
                                133252 * X ^ 7 +
                              16050 * X ^ 8 -
                            33315 * X ^ 9 -
                          81 * X ^ 10 -
                        53 * X ^ 11 -
                      59 * X ^ 12 -
                    34 * X ^ 13 -
                  575 * X ^ 14 +
                261 * X ^ 15 -
              8 * X ^ 16 -
            8 * X ^ 17 -
          X ^ 18 -
        2 * X ^ 19) *
      ch

private lemma factors5 :
    ∃ l : List ((ZMod 5)[X]),
      l.prod = resolvent X ∧
        l.map Polynomial.natDegree = [7, 7, 7] ∧
          (∀ g ∈ l, Irreducible g) ∧ l.Pairwise (· ≠ ·) := by
  let primeModulus : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨[factor5Row0 X, factor5Row1 X, factor5Row2 X], ?_, ?_, ?_, ?_⟩
  · rw [profile5]; simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  · have D0 : (factor5Row0 (X : (ZMod 5)[X])).natDegree = 7 := by
      dsimp [factor5Row0];
      compute_degree!
    have D1 : (factor5Row1 (X : (ZMod 5)[X])).natDegree = 7 := by
      dsimp [factor5Row1];
      compute_degree!
    have D2 : (factor5Row2 (X : (ZMod 5)[X])).natDegree = 7 := by
      dsimp [factor5Row2];
      compute_degree!
    simp only [List.map_cons, List.map_nil, D0, D1, D2]
  · intro g H; simp only [List.mem_cons, List.not_mem_nil, or_false] at H;
    rcases H with rfl | rfl | rfl; exacts [factor5Row0Irr, factor5Row1Irr, factor5Row2Irr]
  · simp only [ne_eq, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, add_left_inj, forall_eq, IsEmpty.forall_iff, implies_true,
      List.Pairwise.nil, and_self, and_true]; repeat' constructor
    · intro H; have v := congrArg (Polynomial.eval (2 : ZMod 5)) H;
      simp only [eval_add, eval_ofNat, eval_mul,
        eval_pow, eval_X, ZMod.pow_card] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (1 : ZMod 5)) H;
      simp only [eval_add, eval_ofNat, eval_mul,
        eval_pow, eval_X, one_pow, mul_one] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (1 : ZMod 5)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_one,
        eval_pow, one_pow] at v; revert v;
      decide +kernel

private abbrev factor23Row0 {R : Type*} [Ring R] (x : R) :=
  9 + x

private lemma factor23Row0Irr : Irreducible (factor23Row0 (X : (ZMod 23)[X])) := by
  let primeModulus : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply irreducible_of_degree_eq_one; dsimp [factor23Row0]; compute_degree!

private abbrev factor23Row1 {R : Type*} [Ring R] (x : R) :=
  17 + x

private lemma factor23Row1Irr : Irreducible (factor23Row1 (X : (ZMod 23)[X])) := by
  let primeModulus : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply irreducible_of_degree_eq_one; dsimp [factor23Row1]; compute_degree!

private abbrev factor23Row2 {R : Type*} [Ring R] (x : R) :=
  3 + 3 * x + x ^ 2

private lemma factor23Row2Irr : Irreducible (factor23Row2 (X : (ZMod 23)[X])) := by
  let primeModulus : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (factor23Row2 (X : (ZMod 23)[X])).natDegree = 2 by
      dsimp [factor23Row2]; compute_degree!];
    decide
  · intro t; change ¬eval t _ = 0;
    simp only [factor23Row2, eval_pow, eval_X, eval_add, eval_mul, eval_ofNat]; revert t;
    decide +kernel

private abbrev factor23Row3 {R : Type*} [Ring R] (x : R) :=
  10 + 3 * x + x ^ 2

private lemma factor23Row3Irr : Irreducible (factor23Row3 (X : (ZMod 23)[X])) := by
  let primeModulus : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (factor23Row3 (X : (ZMod 23)[X])).natDegree = 2 by
      dsimp [factor23Row3]; compute_degree!];
    decide
  · intro t; change ¬eval t _ = 0;
    simp only [factor23Row3, eval_pow, eval_X, eval_add, eval_mul, eval_ofNat]; revert t;
    decide +kernel

private abbrev factor23Row4 {R : Type*} [Ring R] (x : R) :=
  12 + 4 * x + 17 * x ^ 2 + x ^ 3

private lemma factor23Row4Irr : Irreducible (factor23Row4 (X : (ZMod 23)[X])) := by
  let primeModulus : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (factor23Row4 (X : (ZMod 23)[X])).natDegree = 3 by
      dsimp [factor23Row4]; compute_degree!];
    decide
  · intro t; change ¬eval t _ = 0;
    simp only [factor23Row4, eval_pow, eval_X, eval_add, eval_mul, eval_ofNat]; revert t;
    decide +kernel

private abbrev factor23Row5 {R : Type*} [Ring R] (x : R) :=
  16 + 11 * x + 8 * x ^ 3 + 7 * x ^ 4 + 21 * x ^ 5 + x ^ 6

private lemma factor23Row5Power2 :
    factor23Row5 (X : (ZMod 23)[X]) ∣
      X ^ 529 - (22 + 3 * X + 7 * X ^ 2 + 11 * X ^ 3 + 10 * X ^ 4 + 11 * X ^ 5) := by
  let f := factor23Row5 (X : (ZMod 23)[X]); let z := AdjoinRoot.root f
  have rel : 16 + 11 * z + 8 * z ^ 3 + 7 * z ^ 4 + 21 * z ^ 5 + z ^ 6 = 0 := by
    have H := AdjoinRoot.mk_self (f := f);
    simp only [f, factor23Row5, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X] at H;
    linear_combination H
  have ch : (23 : AdjoinRoot f) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (AdjoinRoot.mk f) (CharP.cast_eq_zero ((ZMod 23)[X]) 23)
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
  have h8 : z ^ 8 = 2 + z + 8 * z ^ 2 + 13 * z ^ 3 + 5 * z ^ 4 + 18 * z ^ 5 := by
    calc
      _ = (z ^ 4) ^ 2 := by ring
      _ = _ := by
        rw [h4]
        linear_combination
          (20 + 2 * z + z ^ 2) * rel +
            (-14 - 11 * z - 2 * z ^ 2 - 8 * z ^ 3 - 7 * z ^ 4 - 20 * z ^ 5 - 3 * z ^ 6 -
                z ^ 7) *
              ch
  have h16 : z ^ 16 = 6 + 12 * z + 18 * z ^ 2 + 21 * z ^ 3 + 6 * z ^ 4 + 20 * z ^ 5 := by
    calc
      _ = (z ^ 8) ^ 2 := by ring
      _ = _ := by
        rw [h8]
        linear_combination
          (20 + 3 * z + 19 * z ^ 2 + 2 * z ^ 4) * rel +
            (-14 - 12 * z - 14 * z ^ 2 - 14 * z ^ 3 - 4 * z ^ 4 - 15 * z ^ 5 + 3 * z ^ 6 +
                    20 * z ^ 8 +
                  6 * z ^ 9 +
                14 * z ^ 10) *
              ch
  have h33 : z ^ 33 = 9 + 11 * z + 6 * z ^ 2 + 21 * z ^ 3 + 17 * z ^ 4 + 22 * z ^ 5 := by
    calc
      _ = (z ^ 16) ^ 2 * z := by ring
      _ = _ := by
        rw [h16]
        linear_combination
          (21 + 13 * z + 4 * z ^ 2 + 18 * z ^ 3 + 5 * z ^ 4 + 9 * z ^ 5) * rel +
            (-15 - 18 * z - 3 * z ^ 2 - 7 * z ^ 3 + 6 * z ^ 4 + 5 * z ^ 5 + 25 * z ^ 6 +
                        38 * z ^ 7 +
                      21 * z ^ 8 +
                    30 * z ^ 9 +
                  2 * z ^ 10 +
                17 * z ^ 11) *
              ch
  have h66 : z ^ 66 = 3 + 4 * z + 3 * z ^ 2 + 13 * z ^ 3 + 5 * z ^ 4 + 9 * z ^ 5 := by
    calc
      _ = (z ^ 33) ^ 2 := by ring
      _ = _ := by
        rw [h33]
        linear_combination
          (2 + 5 * z + 15 * z ^ 2 + 14 * z ^ 3 + z ^ 4) * rel +
            (2 + 4 * z - 3 * z ^ 2 + 4 * z ^ 3 + 25 * z ^ 4 + 35 * z ^ 5 + 35 * z ^ 6 +
                      24 * z ^ 7 +
                    39 * z ^ 8 +
                  31 * z ^ 9 +
                21 * z ^ 10) *
              ch
  have h132 : z ^ 132 = 4 + 4 * z + 5 * z ^ 2 + 18 * z ^ 3 + 4 * z ^ 4 := by
    calc
      _ = (z ^ 66) ^ 2 := by ring
      _ = _ := by
        rw [h66]
        linear_combination
          (19 + 4 * z + 12 * z ^ 2 + 22 * z ^ 3 + 12 * z ^ 4) * rel +
            (-13 - 11 * z - 9 * z ^ 2 - 24 * z ^ 3 - 20 * z ^ 4 - 21 * z ^ 5 - 4 * z ^ 6 -
                      14 * z ^ 7 -
                    13 * z ^ 8 -
                  8 * z ^ 9 +
                3 * z ^ 10) *
              ch
  have h264 : z ^ 264 = 12 + 2 * z + 3 * z ^ 2 + 6 * z ^ 3 + 16 * z ^ 4 + 14 * z ^ 5 := by
    calc
      _ = (z ^ 132) ^ 2 := by ring
      _ = _ := by
        rw [h132]
        linear_combination
          (6 + 15 * z + 16 * z ^ 2) * rel +
            (-4 - 12 * z - 16 * z ^ 2 - 2 * z ^ 3 + z ^ 4 - 7 * z ^ 5 - 3 * z ^ 6 -
                9 * z ^ 7) *
              ch
  have h529 : z ^ 529 = 22 + 3 * z + 7 * z ^ 2 + 11 * z ^ 3 + 10 * z ^ 4 + 11 * z ^ 5 := by
    calc
      _ = (z ^ 264) ^ 2 * z := by ring
      _ = _ := by
        rw [h264]
        linear_combination
          (13 + 20 * z + 19 * z ^ 2 + 19 * z ^ 3 + 12 * z ^ 4 + 12 * z ^ 5) * rel +
            (-10 - 14 * z - 21 * z ^ 2 - 24 * z ^ 3 - 22 * z ^ 4 - 21 * z ^ 5 - 18 * z ^ 6 -
                        20 * z ^ 7 -
                      14 * z ^ 8 +
                    3 * z ^ 9 +
                  8 * z ^ 10 +
                8 * z ^ 11) *
              ch
  apply AdjoinRoot.mk_eq_zero.mp;
  change
    (AdjoinRoot.mk f)
        (X ^ 529 - (22 + 3 * X + 7 * X ^ 2 + 11 * X ^ 3 + 10 * X ^ 4 + 11 * X ^ 5)) =
      0
  simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X];
  exact sub_eq_zero.mpr h529

private lemma factor23Row5Coprime2 :
    IsCoprime (factor23Row5 (X : (ZMod 23)[X])) (X ^ 529 - X) := by
  let g := factor23Row5 (X : (ZMod 23)[X]);
  let t : (ZMod 23)[X] := 22 + 3 * X + 7 * X ^ 2 + 11 * X ^ 3 + 10 * X ^ 4 + 11 * X ^ 5
  obtain ⟨b, H⟩ := factor23Row5Power2; change X ^ 529 - t = g * b at H
  have A : IsCoprime g (t - X) := by
    dsimp [g, t, factor23Row5]; have ch : (23 : (ZMod 23)[X]) = 0 := CharP.cast_eq_zero _ 23
    use 11 + 19 * X + 15 * X ^ 2 + 12 * X ^ 3 + 22 * X ^ 4,
      14 + 16 * X + 4 * X ^ 2 + 6 * X ^ 3 + 11 * X ^ 4 + 21 * X ^ 5
    linear_combination
      (21 + 35 * X + 29 * X ^ 2 + 37 * X ^ 3 + 57 * X ^ 4 + 70 * X ^ 5 + 44 * X ^ 6 +
                42 * X ^ 7 +
              36 * X ^ 8 +
            35 * X ^ 9 +
          11 * X ^ 10) *
        ch
  obtain ⟨a, c, C⟩ := A; use a - c * b, c; linear_combination C + c * H

private lemma factor23Row5Power3 :
    factor23Row5 (X : (ZMod 23)[X]) ∣
      X ^ 12167 - (1 + 5 * X + 12 * X ^ 2 + 2 * X ^ 3 + 7 * X ^ 4 + 13 * X ^ 5) := by
  let f := factor23Row5 (X : (ZMod 23)[X]); let z := AdjoinRoot.root f
  have rel : 16 + 11 * z + 8 * z ^ 3 + 7 * z ^ 4 + 21 * z ^ 5 + z ^ 6 = 0 := by
    have H := AdjoinRoot.mk_self (f := f);
    simp only [f, factor23Row5, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X] at H;
    linear_combination H
  have ch : (23 : AdjoinRoot f) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (AdjoinRoot.mk f) (CharP.cast_eq_zero ((ZMod 23)[X]) 23)
  have h2 : z ^ 2 = z ^ 2 := by
    calc
      _ = (z ^ 1) ^ 2 := by ring
      _ = _ := by rw [pow_one]
  have h5 : z ^ 5 = z ^ 5 := by
    calc
      _ = (z ^ 2) ^ 2 * z := by ring
      _ = _ := by
        rw [h2]
        ring
  have h11 : z ^ 11 = 13 + 7 * z + 20 * z ^ 2 + 6 * z ^ 3 + 5 * z ^ 4 + 21 * z ^ 5 := by
    calc
      _ = (z ^ 5) ^ 2 * z := by ring
      _ = _ := by
        rw [h5]
        linear_combination
          (15 + 18 * z + 18 * z ^ 2 + 20 * z ^ 3 + 2 * z ^ 4 + z ^ 5) * rel +
            (-11 - 20 * z - 22 * z ^ 2 - 28 * z ^ 3 - 22 * z ^ 4 - 28 * z ^ 5 - 30 * z ^ 6 -
                      24 * z ^ 7 -
                    20 * z ^ 8 -
                  3 * z ^ 9 -
                z ^ 10) *
              ch
  have h23 : z ^ 23 = 13 + 17 * z + 10 * z ^ 2 + 11 * z ^ 3 + 21 * z ^ 4 + 17 * z ^ 5 := by
    calc
      _ = (z ^ 11) ^ 2 * z := by ring
      _ = _ := by
        rw [h11]
        linear_combination
          (15 + 15 * z + 22 * z ^ 2 + 18 * z ^ 3 + 11 * z ^ 4 + 4 * z ^ 5) * rel +
            (-11 - 11 * z - 15 * z ^ 2 - 4 * z ^ 3 - 8 * z ^ 4 - 8 * z ^ 5 + 8 * z ^ 6 -
                      7 * z ^ 7 +
                    17 * z ^ 8 +
                  5 * z ^ 10 +
                19 * z ^ 11) *
              ch
  have h47 : z ^ 47 = 6 + 22 * z + 5 * z ^ 2 + 4 * z ^ 3 + 17 * z ^ 4 + z ^ 5 := by
    calc
      _ = (z ^ 23) ^ 2 * z := by ring
      _ = _ := by
        rw [h23]
        linear_combination
          (14 + z + 18 * z ^ 2 + 19 * z ^ 3 + 4 * z ^ 4 + 13 * z ^ 5) * rel +
            (-10 - z + 6 * z ^ 2 - 3 * z ^ 3 + 10 * z ^ 4 + 14 * z ^ 5 + 40 * z ^ 6 +
                        25 * z ^ 7 +
                      11 * z ^ 8 +
                    27 * z ^ 9 +
                  19 * z ^ 10 +
                12 * z ^ 11) *
              ch
  have h95 : z ^ 95 = 1 + 5 * z + 7 * z ^ 2 + 14 * z ^ 3 + 15 * z ^ 4 + 22 * z ^ 5 := by
    calc
      _ = (z ^ 47) ^ 2 * z := by ring
      _ = _ := by
        rw [h47]
        linear_combination
          (10 + 8 * z + 12 * z ^ 2 + 17 * z ^ 3 + 13 * z ^ 4 + z ^ 5) * rel +
            (-7 - 9 * z - z ^ 2 + 2 * z ^ 3 - 12 * z ^ 4 - 6 * z ^ 5 + 17 * z ^ 6 -
                  11 * z ^ 7 -
                14 * z ^ 8) *
              ch
  have h190 : z ^ 190 = 22 + 8 * z + 5 * z ^ 2 + 14 * z ^ 3 + 11 * z ^ 4 + 18 * z ^ 5 := by
    calc
      _ = (z ^ 95) ^ 2 := by ring
      _ = _ := by
        rw [h95]
        linear_combination
          (3 + 11 * z + 19 * z ^ 2 + 18 * z ^ 3 + z ^ 4) * rel +
            (-3 - 9 * z - 17 * z ^ 2 - 19 * z ^ 3 - 5 * z ^ 4 + 3 * z ^ 5 + 5 * z ^ 6 +
                      8 * z ^ 7 +
                    19 * z ^ 8 +
                  27 * z ^ 9 +
                21 * z ^ 10) *
              ch
  have h380 : z ^ 380 = 13 + 6 * z + 12 * z ^ 2 + 10 * z ^ 3 + 19 * z ^ 4 + 12 * z ^ 5 := by
    calc
      _ = (z ^ 190) ^ 2 := by ring
      _ = _ := by
        rw [h190]
        linear_combination
          (5 + 11 * z + 8 * z ^ 2 + 9 * z ^ 3 + 2 * z ^ 4) * rel +
            (17 + 5 * z + z ^ 2 + 18 * z ^ 3 + 20 * z ^ 4 + 36 * z ^ 5 + 10 * z ^ 6 +
                      10 * z ^ 7 +
                    18 * z ^ 8 +
                  15 * z ^ 9 +
                14 * z ^ 10) *
              ch
  have h760 : z ^ 760 = 5 + 18 * z + 9 * z ^ 2 + 10 * z ^ 3 + 21 * z ^ 4 + 18 * z ^ 5 := by
    calc
      _ = (z ^ 380) ^ 2 := by ring
      _ = _ := by
        rw [h380]
        linear_combination
          (16 + 12 * z + 8 * z ^ 3 + 6 * z ^ 4) * rel +
            (-4 - 10 * z + 9 * z ^ 2 + 6 * z ^ 3 + 15 * z ^ 4 + 12 * z ^ 5 + 16 * z ^ 6 +
                      24 * z ^ 7 +
                    17 * z ^ 8 +
                  14 * z ^ 9 +
                6 * z ^ 10) *
              ch
  have h1520 : z ^ 1520 = 19 + 5 * z + 14 * z ^ 2 + 6 * z ^ 3 + z ^ 4 + 5 * z ^ 5 := by
    calc
      _ = (z ^ 760) ^ 2 := by ring
      _ = _ := by
        rw [h760]
        linear_combination
          (9 + 22 * z + 7 * z ^ 2 + z ^ 3 + 2 * z ^ 4) * rel +
            (-6 - 12 * z + 2 * z ^ 2 + 11 * z ^ 3 + 16 * z ^ 4 + 30 * z ^ 5 + 26 * z ^ 6 +
                      24 * z ^ 7 +
                    33 * z ^ 8 +
                  31 * z ^ 9 +
                14 * z ^ 10) *
              ch
  have h3041 : z ^ 3041 = 16 + 10 * z + 18 * z ^ 2 + 11 * z ^ 3 + 19 * z ^ 4 + 22 * z ^ 5 := by
    calc
      _ = (z ^ 1520) ^ 2 * z := by ring
      _ = _ := by
        rw [h1520]
        linear_combination
          (22 + 14 * z + 4 * z ^ 2 + 6 * z ^ 3 + 14 * z ^ 4 + 2 * z ^ 5) * rel +
            (-16 - 5 * z - 2 * z ^ 2 + 10 * z ^ 3 - 9 * z ^ 4 - 22 * z ^ 5 - 2 * z ^ 6 -
                        6 * z ^ 7 -
                      4 * z ^ 8 -
                    11 * z ^ 9 -
                  2 * z ^ 10 +
                z ^ 11) *
              ch
  have h6083 : z ^ 6083 = 8 * z + 18 * z ^ 2 + 10 * z ^ 3 + 6 * z ^ 4 + 18 * z ^ 5 := by
    calc
      _ = (z ^ 3041) ^ 2 * z := by ring
      _ = _ := by
        rw [h3041]
        linear_combination
          (4 * z + 19 * z ^ 2 + 7 * z ^ 3 + 10 * z ^ 4 + z ^ 5) * rel +
            (8 * z - 2 * z ^ 2 + 15 * z ^ 3 + 19 * z ^ 4 + 36 * z ^ 5 + 52 * z ^ 6 +
                        31 * z ^ 7 +
                      42 * z ^ 8 +
                    27 * z ^ 9 +
                  35 * z ^ 10 +
                21 * z ^ 11) *
              ch
  have h12167 : z ^ 12167 = 1 + 5 * z + 12 * z ^ 2 + 2 * z ^ 3 + 7 * z ^ 4 + 13 * z ^ 5 := by
    calc
      _ = (z ^ 6083) ^ 2 * z := by ring
      _ = _ := by
        rw [h6083]
        linear_combination
          (10 + 5 * z ^ 2 + 17 * z ^ 3 + 13 * z ^ 4 + 2 * z ^ 5) * rel +
            (-7 - 5 * z - 4 * z ^ 2 - 15 * z ^ 3 - 8 * z ^ 4 + 2 * z ^ 5 + 11 * z ^ 6 +
                        12 * z ^ 7 +
                      13 * z ^ 8 +
                    4 * z ^ 9 +
                  7 * z ^ 10 +
                14 * z ^ 11) *
              ch
  apply AdjoinRoot.mk_eq_zero.mp;
  change
    (AdjoinRoot.mk f)
        (X ^ 12167 - (1 + 5 * X + 12 * X ^ 2 + 2 * X ^ 3 + 7 * X ^ 4 + 13 * X ^ 5)) =
      0
  simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, map_one, AdjoinRoot.mk_X];
  exact sub_eq_zero.mpr h12167

private lemma factor23Row5Coprime3 :
    IsCoprime (factor23Row5 (X : (ZMod 23)[X])) (X ^ 12167 - X) := by
  let g := factor23Row5 (X : (ZMod 23)[X]);
  let t : (ZMod 23)[X] := 1 + 5 * X + 12 * X ^ 2 + 2 * X ^ 3 + 7 * X ^ 4 + 13 * X ^ 5
  obtain ⟨b, H⟩ := factor23Row5Power3; change X ^ 12167 - t = g * b at H
  have A : IsCoprime g (t - X) := by
    dsimp [g, t, factor23Row5]; have ch : (23 : (ZMod 23)[X]) = 0 := CharP.cast_eq_zero _ 23
    use 6 + 6 * X + 12 * X ^ 2 + 19 * X ^ 3 + X ^ 4,
      20 + 11 * X + 10 * X ^ 2 + 17 * X ^ 3 + 2 * X ^ 4 + 7 * X ^ 5
    linear_combination
      (5 + 11 * X + 24 * X ^ 2 + 31 * X ^ 3 + 29 * X ^ 4 + 37 * X ^ 5 + 29 * X ^ 6 +
                32 * X ^ 7 +
              29 * X ^ 8 +
            5 * X ^ 9 +
          4 * X ^ 10) *
        ch
  obtain ⟨a, c, C⟩ := A; use a - c * b, c; linear_combination C + c * H

private lemma factor23Row5Irr : Irreducible (factor23Row5 (X : (ZMod 23)[X])) := by
  let primeModulus : Fact (Nat.Prime 23) := ⟨by decide⟩
  let g := factor23Row5 (X : (ZMod 23)[X]);
  have D : g.natDegree = 6 := by dsimp [g, factor23Row5]; compute_degree!
  have M : g.Monic := by dsimp [g, factor23Row5]; monicity!
  apply (M.irreducible_iff_lt_natDegree_lt (fun e ↦ by simp [e] at D)).mpr
  intro h mon deg dv; rw [Finset.mem_Ioc, D] at deg
  obtain ⟨a, I, div⟩ :=
    WfDvdMonoid.exists_irreducible_factor (h.not_isUnit_of_natDegree_pos deg.1) mon.ne_zero
  have le := natDegree_le_of_dvd div mon.ne_zero; have pos := I.natDegree_pos
  have stop (k : ℕ) (d : a.natDegree ∣ k) (c : IsCoprime g (X ^ 23 ^ k - X)) : False := by
    have V := (I.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := k)).mp d
    exact
      I.not_isUnit
        (c.isUnit_of_dvd' (div.trans dv) (by simpa [Nat.card_eq_fintype_card] using V))
  have v : a.natDegree = 1 ∨ a.natDegree = 2 ∨ a.natDegree = 3 := by omega
  rcases v with h | h | h
  · exact stop 2 (by rw [h]; decide) factor23Row5Coprime2
  · exact stop 2 (by rw [h]) factor23Row5Coprime2
  · exact stop 3 (by rw [h]) factor23Row5Coprime3

private abbrev factor23Row6 {R : Type*} [Ring R] (x : R) :=
  16 + 5 * x + 15 * x ^ 2 + 10 * x ^ 3 + 18 * x ^ 4 + 22 * x ^ 5 + x ^ 6

private lemma factor23Row6Power2 :
    factor23Row6 (X : (ZMod 23)[X]) ∣
      X ^ 529 - (X + 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4 + 4 * X ^ 5) := by
  let f := factor23Row6 (X : (ZMod 23)[X]); let z := AdjoinRoot.root f
  have rel : 16 + 5 * z + 15 * z ^ 2 + 10 * z ^ 3 + 18 * z ^ 4 + 22 * z ^ 5 + z ^ 6 = 0 := by
    have H := AdjoinRoot.mk_self (f := f);
    simp only [f, factor23Row6, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X] at H;
    linear_combination H
  have ch : (23 : AdjoinRoot f) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (AdjoinRoot.mk f) (CharP.cast_eq_zero ((ZMod 23)[X]) 23)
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
  have h8 : z ^ 8 = 19 + 4 * z ^ 2 + 12 * z ^ 3 + 5 * z ^ 4 + z ^ 5 := by
    calc
      _ = (z ^ 4) ^ 2 := by ring
      _ = _ := by
        rw [h4]
        linear_combination
          (6 + z + z ^ 2) * rel +
            (-5 - 2 * z - 5 * z ^ 2 - 4 * z ^ 3 - 6 * z ^ 4 - 7 * z ^ 5 - 2 * z ^ 6 - z ^ 7) *
              ch
  have h16 : z ^ 16 = 5 * z + 9 * z ^ 3 + 5 * z ^ 4 + 22 * z ^ 5 := by
    calc
      _ = (z ^ 8) ^ 2 := by ring
      _ = _ := by
        rw [h8]
        linear_combination
          (1 + 8 * z + 19 * z ^ 2 + 11 * z ^ 3 + z ^ 4) * rel +
            (15 - 6 * z - 9 * z ^ 2 + 2 * z ^ 3 - 11 * z ^ 4 - 18 * z ^ 5 - 20 * z ^ 6 -
                    22 * z ^ 7 -
                  10 * z ^ 8 -
                z ^ 9) *
              ch
  have h33 : z ^ 33 = 1 + 9 * z + 18 * z ^ 2 + 14 * z ^ 3 + 11 * z ^ 4 + 9 * z ^ 5 := by
    calc
      _ = (z ^ 16) ^ 2 * z := by ring
      _ = _ := by
        rw [h16]
        linear_combination
          (10 + 15 * z + 15 * z ^ 2 + 3 * z ^ 3 + 14 * z ^ 4 + z ^ 5) * rel +
            (-7 - 13 * z - 21 * z ^ 2 - 19 * z ^ 3 - 35 * z ^ 4 - 30 * z ^ 5 - 35 * z ^ 6 -
                        11 * z ^ 7 -
                      11 * z ^ 8 +
                    4 * z ^ 9 +
                  8 * z ^ 10 +
                21 * z ^ 11) *
              ch
  have h66 : z ^ 66 = 4 + 8 * z + 20 * z ^ 2 + 8 * z ^ 3 + 11 * z ^ 4 + 19 * z ^ 5 := by
    calc
      _ = (z ^ 33) ^ 2 := by ring
      _ = _ := by
        rw [h33]
        linear_combination
          (7 + 20 * z + 22 * z ^ 2 + 3 * z ^ 3 + 12 * z ^ 4) * rel +
            (-5 - 15 * z - 20 * z ^ 2 - 8 * z ^ 3 - 12 * z ^ 4 - 6 * z ^ 5 - 13 * z ^ 6 -
                      2 * z ^ 7 +
                    3 * z ^ 8 -
                  3 * z ^ 9 +
                3 * z ^ 10) *
              ch
  have h132 : z ^ 132 = 22 * z + 7 * z ^ 2 + 12 * z ^ 3 := by
    calc
      _ = (z ^ 66) ^ 2 := by ring
      _ = _ := by
        rw [h66]
        linear_combination
          (1 + 21 * z + 19 * z ^ 2 + 20 * z ^ 3 + 16 * z ^ 4) * rel +
            (-13 * z - 9 * z ^ 2 - 16 * z ^ 3 - 11 * z ^ 4 - 14 * z ^ 5 - 19 * z ^ 6 - z ^ 7 -
                    14 * z ^ 8 +
                  2 * z ^ 9 +
                15 * z ^ 10) *
              ch
  have h264 : z ^ 264 = 19 + 16 * z + 3 * z ^ 2 + 18 * z ^ 3 + 9 * z ^ 4 + 13 * z ^ 5 := by
    calc
      _ = (z ^ 132) ^ 2 := by ring
      _ = _ := by
        rw [h132]
        linear_combination
          (6) * rel +
            (-5 - 2 * z + 17 * z ^ 2 + 10 * z ^ 3 + 20 * z ^ 4 + z ^ 5 + 6 * z ^ 6) * ch
  have h529 : z ^ 529 = z + 5 * z ^ 2 + 3 * z ^ 3 + z ^ 4 + 4 * z ^ 5 := by
    calc
      _ = (z ^ 264) ^ 2 * z := by ring
      _ = _ := by
        rw [h264]
        linear_combination
          (11 * z + 17 * z ^ 2 + 3 * z ^ 3 + 12 * z ^ 4 + 8 * z ^ 5) * rel +
            (8 * z + 12 * z ^ 2 + 3 * z ^ 3 + 9 * z ^ 4 + 14 * z ^ 5 + 4 * z ^ 6 + 5 * z ^ 7 +
                      z ^ 8 +
                    6 * z ^ 9 +
                  2 * z ^ 10 +
                7 * z ^ 11) *
              ch
  apply AdjoinRoot.mk_eq_zero.mp;
  change (AdjoinRoot.mk f) (X ^ 529 - (X + 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4 + 4 * X ^ 5)) = 0
  simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X];
  exact sub_eq_zero.mpr h529

private lemma factor23Row6Coprime2 :
    IsCoprime (factor23Row6 (X : (ZMod 23)[X])) (X ^ 529 - X) := by
  let g := factor23Row6 (X : (ZMod 23)[X]);
  let t : (ZMod 23)[X] := X + 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4 + 4 * X ^ 5
  obtain ⟨b, H⟩ := factor23Row6Power2; change X ^ 529 - t = g * b at H
  have A : IsCoprime g (t - X) := by
    dsimp [g, t, factor23Row6]; have ch : (23 : (ZMod 23)[X]) = 0 := CharP.cast_eq_zero _ 23
    use 13 + 6 * X + 4 * X ^ 2 + 20 * X ^ 3 + 13 * X ^ 4,
      2 + 11 * X + 17 * X ^ 2 + X ^ 3 + 12 * X ^ 4 + 14 * X ^ 5
    linear_combination
      (9 + 7 * X + 13 * X ^ 2 + 27 * X ^ 3 + 34 * X ^ 4 + 38 * X ^ 5 + 32 * X ^ 6 +
                33 * X ^ 7 +
              32 * X ^ 8 +
            16 * X ^ 9 +
          3 * X ^ 10) *
        ch
  obtain ⟨a, c, C⟩ := A; use a - c * b, c; linear_combination C + c * H

private lemma factor23Row6Power3 :
    factor23Row6 (X : (ZMod 23)[X]) ∣
      X ^ 12167 - (12 + 4 * X + 15 * X ^ 2 + 9 * X ^ 3 + 9 * X ^ 4 + 8 * X ^ 5) := by
  let f := factor23Row6 (X : (ZMod 23)[X]); let z := AdjoinRoot.root f
  have rel : 16 + 5 * z + 15 * z ^ 2 + 10 * z ^ 3 + 18 * z ^ 4 + 22 * z ^ 5 + z ^ 6 = 0 := by
    have H := AdjoinRoot.mk_self (f := f);
    simp only [f, factor23Row6, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X] at H;
    linear_combination H
  have ch : (23 : AdjoinRoot f) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (AdjoinRoot.mk f) (CharP.cast_eq_zero ((ZMod 23)[X]) 23)
  have h2 : z ^ 2 = z ^ 2 := by
    calc
      _ = (z ^ 1) ^ 2 := by ring
      _ = _ := by rw [pow_one]
  have h5 : z ^ 5 = z ^ 5 := by
    calc
      _ = (z ^ 2) ^ 2 * z := by ring
      _ = _ := by
        rw [h2]
        ring
  have h11 : z ^ 11 = 19 * z + 16 * z ^ 3 + 17 * z ^ 4 + z ^ 5 := by
    calc
      _ = (z ^ 5) ^ 2 * z := by ring
      _ = _ := by
        rw [h5]
        linear_combination
          (6 * z + z ^ 2 + 6 * z ^ 3 + z ^ 4 + z ^ 5) * rel +
            (-5 * z - 2 * z ^ 2 - 9 * z ^ 3 - 6 * z ^ 4 - 10 * z ^ 5 - 10 * z ^ 6 -
                      7 * z ^ 7 -
                    7 * z ^ 8 -
                  2 * z ^ 9 -
                z ^ 10) *
              ch
  have h23 : z ^ 23 = 6 + 8 * z + 22 * z ^ 2 + 4 * z ^ 3 + 6 * z ^ 4 + 15 * z ^ 5 := by
    calc
      _ = (z ^ 11) ^ 2 * z := by ring
      _ = _ := by
        rw [h11]
        linear_combination
          (14 + 21 * z + 12 * z ^ 2 + 16 * z ^ 3 + 12 * z ^ 4 + z ^ 5) * rel +
            (-10 - 18 * z - 23 * z ^ 2 - 18 * z ^ 3 - 40 * z ^ 4 - 23 * z ^ 5 - 17 * z ^ 6 -
                    18 * z ^ 7 -
                  2 * z ^ 8 +
                z ^ 9) *
              ch
  have h47 : z ^ 47 = 20 + 8 * z + 19 * z ^ 2 + 18 * z ^ 3 + 22 * z ^ 4 + 12 * z ^ 5 := by
    calc
      _ = (z ^ 23) ^ 2 * z := by ring
      _ = _ := by
        rw [h23]
        linear_combination
          (16 + 14 * z + 7 * z ^ 2 + 7 * z ^ 3 + 14 * z ^ 4 + 18 * z ^ 5) * rel +
            (-12 - 12 * z - 15 * z ^ 2 - 9 * z ^ 3 - 18 * z ^ 4 - 23 * z ^ 5 - 16 * z ^ 6 -
                        8 * z ^ 7 +
                      5 * z ^ 8 -
                    21 * z ^ 9 -
                  10 * z ^ 10 +
                9 * z ^ 11) *
              ch
  have h95 : z ^ 95 = 18 + 21 * z + 12 * z ^ 2 + 17 * z ^ 3 + 21 * z ^ 4 + 13 * z ^ 5 := by
    calc
      _ = (z ^ 47) ^ 2 * z := by ring
      _ = _ := by
        rw [h47]
        linear_combination
          (19 + 12 * z + 2 * z ^ 2 + 8 * z ^ 3 + 5 * z ^ 4 + 6 * z ^ 5) * rel +
            (-14 + 4 * z - 3 * z ^ 2 + 13 * z ^ 3 + 17 * z ^ 4 + 27 * z ^ 5 + 44 * z ^ 6 +
                        44 * z ^ 7 +
                      40 * z ^ 8 +
                    30 * z ^ 9 +
                  17 * z ^ 10 +
                6 * z ^ 11) *
              ch
  have h190 : z ^ 190 = 2 + 8 * z + 13 * z ^ 2 + 7 * z ^ 3 + 2 * z ^ 4 + 3 * z ^ 5 := by
    calc
      _ = (z ^ 95) ^ 2 := by ring
      _ = _ := by
        rw [h95]
        linear_combination
          (18 * z + 5 * z ^ 2 + 2 * z ^ 3 + 8 * z ^ 4) * rel +
            (14 + 20 * z + 30 * z ^ 2 + 34 * z ^ 3 + 53 * z ^ 4 + 57 * z ^ 5 + 31 * z ^ 6 +
                      34 * z ^ 7 +
                    30 * z ^ 8 +
                  16 * z ^ 9 +
                7 * z ^ 10) *
              ch
  have h380 : z ^ 380 = 20 + 12 * z + 3 * z ^ 2 + 18 * z ^ 3 + 4 * z ^ 4 + 2 * z ^ 5 := by
    calc
      _ = (z ^ 190) ^ 2 := by ring
      _ = _ := by
        rw [h190]
        linear_combination
          (22 + 3 * z + 20 * z ^ 2 + 21 * z ^ 3 + 9 * z ^ 4) * rel +
            (-16 - 6 * z - 24 * z ^ 2 - 21 * z ^ 3 - 30 * z ^ 4 - 38 * z ^ 5 - 28 * z ^ 6 -
                    35 * z ^ 7 -
                  26 * z ^ 8 -
                9 * z ^ 9) *
              ch
  have h760 : z ^ 760 = 6 + 2 * z + 5 * z ^ 2 + 9 * z ^ 3 + 10 * z ^ 4 + 6 * z ^ 5 := by
    calc
      _ = (z ^ 380) ^ 2 := by ring
      _ = _ := by
        rw [h380]
        linear_combination
          (16 + 22 * z + 13 * z ^ 2 + 20 * z ^ 3 + 4 * z ^ 4) * rel +
            (6 + 2 * z - 13 * z ^ 2 - 4 * z ^ 3 - 12 * z ^ 4 - 40 * z ^ 5 - 26 * z ^ 6 -
                    24 * z ^ 7 -
                  19 * z ^ 8 -
                4 * z ^ 9) *
              ch
  have h1520 : z ^ 1520 = 2 + 9 * z + 8 * z ^ 2 + 9 * z ^ 3 + 17 * z ^ 4 + 15 * z ^ 5 := by
    calc
      _ = (z ^ 760) ^ 2 := by ring
      _ = _ := by
        rw [h760]
        linear_combination
          (5 + 8 * z + 15 * z ^ 2 + 18 * z ^ 3 + 13 * z ^ 4) * rel +
            (-2 - 6 * z - 13 * z ^ 2 - 18 * z ^ 3 - 23 * z ^ 4 - 24 * z ^ 5 - 27 * z ^ 6 -
                      24 * z ^ 7 -
                    19 * z ^ 8 -
                  8 * z ^ 9 +
                z ^ 10) *
              ch
  have h3041 : z ^ 3041 = 7 + 14 * z + 9 * z ^ 2 + 12 * z ^ 3 + 14 * z ^ 4 + 19 * z ^ 5 := by
    calc
      _ = (z ^ 1520) ^ 2 * z := by ring
      _ = _ := by
        rw [h1520]
        linear_combination
          (1 + 12 * z + 20 * z ^ 2 + 4 * z ^ 3 + 22 * z ^ 4 + 18 * z ^ 5) * rel +
            (-1 - 9 * z - 16 * z ^ 2 - 11 * z ^ 3 - 28 * z ^ 4 - 27 * z ^ 5 - 25 * z ^ 6 -
                        17 * z ^ 7 -
                      6 * z ^ 8 -
                    11 * z ^ 9 +
                  4 * z ^ 10 +
                9 * z ^ 11) *
              ch
  have h6083 : z ^ 6083 = 10 + 21 * z + 8 * z ^ 2 + 7 * z ^ 3 + 18 * z ^ 4 := by
    calc
      _ = (z ^ 3041) ^ 2 * z := by ring
      _ = _ := by
        rw [h3041]
        linear_combination
          (8 + 5 * z + 7 * z ^ 2 + 15 * z ^ 3 + 19 * z ^ 4 + 16 * z ^ 5) * rel +
            (-6 - 4 * z - 3 * z ^ 2 - 5 * z ^ 3 - 12 * z ^ 4 - 13 * z ^ 5 + 5 * z ^ 6 +
                        3 * z ^ 7 -
                      7 * z ^ 8 -
                    3 * z ^ 9 +
                  7 * z ^ 10 +
                15 * z ^ 11) *
              ch
  have h12167 : z ^ 12167 = 12 + 4 * z + 15 * z ^ 2 + 9 * z ^ 3 + 9 * z ^ 4 + 8 * z ^ 5 := by
    calc
      _ = (z ^ 6083) ^ 2 * z := by ring
      _ = _ := by
        rw [h6083]
        linear_combination
          (5 + 3 * z + z ^ 2 + 2 * z ^ 3) * rel +
            (-4 + z + 13 * z ^ 2 + 20 * z ^ 3 + 14 * z ^ 4 + 22 * z ^ 5 + 33 * z ^ 6 +
                    12 * z ^ 7 +
                  9 * z ^ 8 +
                14 * z ^ 9) *
              ch
  apply AdjoinRoot.mk_eq_zero.mp;
  change
    (AdjoinRoot.mk f)
        (X ^ 12167 - (12 + 4 * X + 15 * X ^ 2 + 9 * X ^ 3 + 9 * X ^ 4 + 8 * X ^ 5)) =
      0
  simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, AdjoinRoot.mk_X];
  exact sub_eq_zero.mpr h12167

private lemma factor23Row6Coprime3 :
    IsCoprime (factor23Row6 (X : (ZMod 23)[X])) (X ^ 12167 - X) := by
  let g := factor23Row6 (X : (ZMod 23)[X]);
  let t : (ZMod 23)[X] := 12 + 4 * X + 15 * X ^ 2 + 9 * X ^ 3 + 9 * X ^ 4 + 8 * X ^ 5
  obtain ⟨b, H⟩ := factor23Row6Power3; change X ^ 12167 - t = g * b at H
  have A : IsCoprime g (t - X) := by
    dsimp [g, t, factor23Row6]; have ch : (23 : (ZMod 23)[X]) = 0 := CharP.cast_eq_zero _ 23
    use 14 + 22 * X + 7 * X ^ 2 + 18 * X ^ 3 + 2 * X ^ 4,
      14 + 15 * X + 6 * X ^ 2 + 22 * X ^ 3 + 22 * X ^ 4 + 17 * X ^ 5
    linear_combination
      (17 + 28 * X + 33 * X ^ 2 + 62 * X ^ 3 + 60 * X ^ 4 + 85 * X ^ 5 + 69 * X ^ 6 +
                53 * X ^ 7 +
              42 * X ^ 8 +
            17 * X ^ 9 +
          6 * X ^ 10) *
        ch
  obtain ⟨a, c, C⟩ := A; use a - c * b, c; linear_combination C + c * H

private lemma factor23Row6Irr : Irreducible (factor23Row6 (X : (ZMod 23)[X])) := by
  let primeModulus : Fact (Nat.Prime 23) := ⟨by decide⟩
  let g := factor23Row6 (X : (ZMod 23)[X]);
  have D : g.natDegree = 6 := by dsimp [g, factor23Row6]; compute_degree!
  have M : g.Monic := by dsimp [g, factor23Row6]; monicity!
  apply (M.irreducible_iff_lt_natDegree_lt (fun e ↦ by simp [e] at D)).mpr
  intro h mon deg dv; rw [Finset.mem_Ioc, D] at deg
  obtain ⟨a, I, div⟩ :=
    WfDvdMonoid.exists_irreducible_factor (h.not_isUnit_of_natDegree_pos deg.1) mon.ne_zero
  have le := natDegree_le_of_dvd div mon.ne_zero; have pos := I.natDegree_pos
  have stop (k : ℕ) (d : a.natDegree ∣ k) (c : IsCoprime g (X ^ 23 ^ k - X)) : False := by
    have V := (I.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := k)).mp d
    exact
      I.not_isUnit
        (c.isUnit_of_dvd' (div.trans dv) (by simpa [Nat.card_eq_fintype_card] using V))
  have v : a.natDegree = 1 ∨ a.natDegree = 2 ∨ a.natDegree = 3 := by omega
  rcases v with h | h | h
  · exact stop 2 (by rw [h]; decide) factor23Row6Coprime2
  · exact stop 2 (by rw [h]) factor23Row6Coprime2
  · exact stop 3 (by rw [h]) factor23Row6Coprime3

private lemma profile23 :
    resolvent (X : (ZMod 23)[X]) =
      factor23Row0 X * factor23Row1 X * factor23Row2 X * factor23Row3 X * factor23Row4 X *
          factor23Row5 X *
        factor23Row6 X := by
  dsimp [resolvent, factor23Row0, factor23Row1, factor23Row2, factor23Row3, factor23Row4,
    factor23Row5, factor23Row6];
  have ch : (23 : (ZMod 23)[X]) = 0 := CharP.cast_eq_zero _ 23
  linear_combination
    (-608256 - 1668096 * X - 3393192 * X ^ 2 - 5638836 * X ^ 3 - 8049238 * X ^ 4 -
                                      11349635 * X ^ 5 -
                                    14297324 * X ^ 6 -
                                  16942270 * X ^ 7 -
                                17444670 * X ^ 8 -
                              16228854 * X ^ 9 -
                            14736640 * X ^ 10 -
                          12855718 * X ^ 11 -
                        10329708 * X ^ 12 -
                      6715193 * X ^ 13 -
                    3198278 * X ^ 14 -
                  1054037 * X ^ 15 -
                240676 * X ^ 16 -
              34843 * X ^ 17 -
            3022 * X ^ 18 -
          151 * X ^ 19 -
        4 * X ^ 20) *
      ch

private lemma factors23 :
    ∃ l : List ((ZMod 23)[X]),
      l.prod = resolvent X ∧
        l.map Polynomial.natDegree = [1, 1, 2, 2, 3, 6, 6] ∧
          (∀ g ∈ l, Irreducible g) ∧ l.Pairwise (· ≠ ·) := by
  let primeModulus : Fact (Nat.Prime 23) := ⟨by decide⟩
  refine
    ⟨[factor23Row0 X, factor23Row1 X, factor23Row2 X, factor23Row3 X, factor23Row4 X,
        factor23Row5 X, factor23Row6 X],
      ?_, ?_, ?_, ?_⟩
  · rw [profile23]; simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  · have D0 : (factor23Row0 (X : (ZMod 23)[X])).natDegree = 1 := by
      dsimp [factor23Row0];
      compute_degree!
    have D1 : (factor23Row1 (X : (ZMod 23)[X])).natDegree = 1 := by
      dsimp [factor23Row1];
      compute_degree!
    have D2 : (factor23Row2 (X : (ZMod 23)[X])).natDegree = 2 := by
      dsimp [factor23Row2];
      compute_degree!
    have D3 : (factor23Row3 (X : (ZMod 23)[X])).natDegree = 2 := by
      dsimp [factor23Row3];
      compute_degree!
    have D4 : (factor23Row4 (X : (ZMod 23)[X])).natDegree = 3 := by
      dsimp [factor23Row4];
      compute_degree!
    have D5 : (factor23Row5 (X : (ZMod 23)[X])).natDegree = 6 := by
      dsimp [factor23Row5];
      compute_degree!
    have D6 : (factor23Row6 (X : (ZMod 23)[X])).natDegree = 6 := by
      dsimp [factor23Row6];
      compute_degree!
    simp only [List.map_cons, List.map_nil, D0, D1, D2, D3, D4, D5, D6]
  · intro g H; simp only [List.mem_cons, List.not_mem_nil, or_false] at H;
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl;
    exacts [factor23Row0Irr, factor23Row1Irr, factor23Row2Irr, factor23Row3Irr,
      factor23Row4Irr, factor23Row5Irr, factor23Row6Irr]
  · simp only [ne_eq, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, add_left_inj, forall_eq, IsEmpty.forall_iff, implies_true,
      List.Pairwise.nil, and_self, and_true]; repeat' constructor
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [eval_ofNat] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row0, factor23Row2, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row0, factor23Row3, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row0, factor23Row4, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row0, factor23Row5, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row0, factor23Row6, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row1, factor23Row2, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row1, factor23Row3, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row1, factor23Row4, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row1, factor23Row5, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row1, factor23Row6, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [eval_ofNat] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row2, factor23Row4, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row2, factor23Row5, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row2, factor23Row6, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row3, factor23Row4, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row3, factor23Row5, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row3, factor23Row6, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row4, factor23Row5, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 23)) H;
      simp only [factor23Row4, factor23Row6, eval_add, eval_mul, eval_X, eval_ofNat,
        eval_pow
        ] at v;
      revert v; decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (2 : ZMod 23)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, eval_pow] at v; revert v;
      decide +kernel

private abbrev factor31Row0 {R : Type*} [Ring R] (x : R) :=
  23 + 18 * x + 4 * x ^ 2 + x ^ 3

private lemma factor31Row0Irr : Irreducible (factor31Row0 (X : (ZMod 31)[X])) := by
  let primeModulus : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (factor31Row0 (X : (ZMod 31)[X])).natDegree = 3 by
      dsimp [factor31Row0]; compute_degree!];
    decide
  · intro t; change ¬eval t _ = 0;
    simp only [factor31Row0, eval_pow, eval_X, eval_add, eval_mul, eval_ofNat]; revert t;
    decide +kernel

private abbrev factor31Row1 {R : Type*} [Ring R] (x : R) :=
  27 + 18 * x + 4 * x ^ 2 + x ^ 3

private lemma factor31Row1Irr : Irreducible (factor31Row1 (X : (ZMod 31)[X])) := by
  let primeModulus : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (factor31Row1 (X : (ZMod 31)[X])).natDegree = 3 by
      dsimp [factor31Row1]; compute_degree!];
    decide
  · intro t; change ¬eval t _ = 0;
    simp only [factor31Row1, eval_pow, eval_X, eval_add, eval_mul, eval_ofNat]; revert t;
    decide +kernel

private abbrev factor31Row2 {R : Type*} [Ring R] (x : R) :=
  28 + 23 * x + 5 * x ^ 2 + x ^ 3

private lemma factor31Row2Irr : Irreducible (factor31Row2 (X : (ZMod 31)[X])) := by
  let primeModulus : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (factor31Row2 (X : (ZMod 31)[X])).natDegree = 3 by
      dsimp [factor31Row2]; compute_degree!];
    decide
  · intro t; change ¬eval t _ = 0;
    simp only [factor31Row2, eval_pow, eval_X, eval_add, eval_mul, eval_ofNat]; revert t;
    decide +kernel

private abbrev factor31Row3 {R : Type*} [Ring R] (x : R) :=
  9 + 20 * x ^ 2 + x ^ 3

private lemma factor31Row3Irr : Irreducible (factor31Row3 (X : (ZMod 31)[X])) := by
  let primeModulus : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (factor31Row3 (X : (ZMod 31)[X])).natDegree = 3 by
      dsimp [factor31Row3]; compute_degree!];
    decide
  · intro t; change ¬eval t _ = 0;
    simp only [factor31Row3, eval_pow, eval_X, eval_add, eval_mul, eval_ofNat]; revert t;
    decide +kernel

private abbrev factor31Row4 {R : Type*} [Ring R] (x : R) :=
  29 + 6 * x + 20 * x ^ 2 + x ^ 3

private lemma factor31Row4Irr : Irreducible (factor31Row4 (X : (ZMod 31)[X])) := by
  let primeModulus : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (factor31Row4 (X : (ZMod 31)[X])).natDegree = 3 by
      dsimp [factor31Row4]; compute_degree!];
    decide
  · intro t; change ¬eval t _ = 0;
    simp only [factor31Row4, eval_pow, eval_X, eval_add, eval_mul, eval_ofNat]; revert t;
    decide +kernel

private abbrev factor31Row5 {R : Type*} [Ring R] (x : R) :=
  17 + 11 * x + 20 * x ^ 2 + x ^ 3

private lemma factor31Row5Irr : Irreducible (factor31Row5 (X : (ZMod 31)[X])) := by
  let primeModulus : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (factor31Row5 (X : (ZMod 31)[X])).natDegree = 3 by
      dsimp [factor31Row5]; compute_degree!];
    decide
  · intro t; change ¬eval t _ = 0;
    simp only [factor31Row5, eval_pow, eval_X, eval_add, eval_mul, eval_ofNat]; revert t;
    decide +kernel

private abbrev factor31Row6 {R : Type*} [Ring R] (x : R) :=
  22 + 24 * x + 20 * x ^ 2 + x ^ 3

private lemma factor31Row6Irr : Irreducible (factor31Row6 (X : (ZMod 31)[X])) := by
  let primeModulus : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (factor31Row6 (X : (ZMod 31)[X])).natDegree = 3 by
      dsimp [factor31Row6]; compute_degree!];
    decide
  · intro t; change ¬eval t _ = 0;
    simp only [factor31Row6, eval_pow, eval_X, eval_add, eval_mul, eval_ofNat]; revert t;
    decide +kernel

private lemma profile31 :
    resolvent (X : (ZMod 31)[X]) =
      factor31Row0 X * factor31Row1 X * factor31Row2 X * factor31Row3 X * factor31Row4 X *
          factor31Row5 X *
        factor31Row6 X := by
  dsimp [resolvent, factor31Row0, factor31Row1, factor31Row2, factor31Row3, factor31Row4,
    factor31Row5, factor31Row6];
  have ch : (31 : (ZMod 31)[X]) = 0 := CharP.cast_eq_zero _ 31
  linear_combination
    (-54748440 - 230773374 * X - 694779192 * X ^ 2 - 1510474968 * X ^ 3 - 2598509881 * X ^ 4 -
                                      3607578654 * X ^ 5 -
                                    4105020174 * X ^ 6 -
                                  3864533070 * X ^ 7 -
                                3012340137 * X ^ 8 -
                              1945638357 * X ^ 9 -
                            1034126436 * X ^ 10 -
                          448481482 * X ^ 11 -
                        158792962 * X ^ 12 -
                      45840304 * X ^ 13 -
                    10702428 * X ^ 14 -
                  2005676 * X ^ 15 -
                292499 * X ^ 16 -
              32264 * X ^ 17 -
            2456 * X ^ 18 -
          116 * X ^ 19 -
        3 * X ^ 20) *
      ch

private lemma factors31 :
    ∃ l : List ((ZMod 31)[X]),
      l.prod = resolvent X ∧
        l.map Polynomial.natDegree = [3, 3, 3, 3, 3, 3, 3] ∧
          (∀ g ∈ l, Irreducible g) ∧ l.Pairwise (· ≠ ·) := by
  let primeModulus : Fact (Nat.Prime 31) := ⟨by decide⟩
  refine
    ⟨[factor31Row0 X, factor31Row1 X, factor31Row2 X, factor31Row3 X, factor31Row4 X,
        factor31Row5 X, factor31Row6 X],
      ?_, ?_, ?_, ?_⟩
  · rw [profile31]; simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  · have D0 : (factor31Row0 (X : (ZMod 31)[X])).natDegree = 3 := by
      dsimp [factor31Row0];
      compute_degree!
    have D1 : (factor31Row1 (X : (ZMod 31)[X])).natDegree = 3 := by
      dsimp [factor31Row1];
      compute_degree!
    have D2 : (factor31Row2 (X : (ZMod 31)[X])).natDegree = 3 := by
      dsimp [factor31Row2];
      compute_degree!
    have D3 : (factor31Row3 (X : (ZMod 31)[X])).natDegree = 3 := by
      dsimp [factor31Row3];
      compute_degree!
    have D4 : (factor31Row4 (X : (ZMod 31)[X])).natDegree = 3 := by
      dsimp [factor31Row4];
      compute_degree!
    have D5 : (factor31Row5 (X : (ZMod 31)[X])).natDegree = 3 := by
      dsimp [factor31Row5];
      compute_degree!
    have D6 : (factor31Row6 (X : (ZMod 31)[X])).natDegree = 3 := by
      dsimp [factor31Row6];
      compute_degree!
    simp only [List.map_cons, List.map_nil, D0, D1, D2, D3, D4, D5, D6]
  · intro g H; simp only [List.mem_cons, List.not_mem_nil, or_false] at H;
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl;
    exacts [factor31Row0Irr, factor31Row1Irr, factor31Row2Irr, factor31Row3Irr,
      factor31Row4Irr, factor31Row5Irr, factor31Row6Irr]
  · simp only [ne_eq, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, add_left_inj, forall_eq, IsEmpty.forall_iff, implies_true,
      List.Pairwise.nil, and_self, and_true]; repeat' constructor
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_ofNat] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero,
        eval_pow, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_ofNat, eval_add, eval_mul, eval_X, mul_zero, add_zero] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_ofNat, eval_add, eval_mul, eval_X, mul_zero, add_zero] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_ofNat, eval_add, eval_mul, eval_X, mul_zero, add_zero] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero] at v; revert v;
      decide +kernel
    · intro H; have v := congrArg (Polynomial.eval (0 : ZMod 31)) H;
      simp only [eval_add, eval_ofNat, eval_mul, eval_X, mul_zero, add_zero] at v; revert v;
      decide +kernel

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
  have deg : F.natDegree = 21 := by dsimp [F, resolvent]; compute_degree!
  suffices I : Irreducible F by
    simpa [F, resolvent] using
      (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp I
  apply (mon.irreducible_iff_lt_natDegree_lt (fun e ↦ by simp [e] at deg)).mpr
  intro g m D ⟨h, H⟩; rw [Finset.mem_Ioc, deg] at D
  let fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
  let thirtyOnePrime : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨l, L, d, I, _⟩ := factors5; let φ := Int.castRingHom (ZMod 5)
  have Y : l.prod = (g.map φ) * (h.map φ) := by
    rw [← Polynomial.map_mul, ← H, L];
    simp [F, resolvent, φ]
  have Z5 := degrees l I _ _ Y; rw [d, m.natDegree_map] at Z5
  obtain ⟨l, L, d, I, _⟩ := factors31; let φ := Int.castRingHom (ZMod 31)
  have Y : l.prod = (g.map φ) * (h.map φ) := by
    rw [← Polynomial.map_mul, ← H, L];
    simp [F, resolvent, φ]
  have Z31 := degrees l I _ _ Y; rw [d, m.natDegree_map] at Z31
  let j : Fin 22 := ⟨g.natDegree, by omega⟩
  exact
    (by decide +kernel :
        ∀ j : Fin 22,
          0 < j.val →
            j.val ≤ 10 →
              j.val ∈ possible [7, 7, 7] → j.val ∈ possible [3, 3, 3, 3, 3, 3, 3] → False)
      j D.1 D.2 Z5 Z31

private abbrev septic {K : Type*} [Ring K] (x : K) :=
  x ^ 7 - 56 * x + 48

private lemma relation {K : Type*} [Field K] [CharZero K] (x y : K) (N : x ≠ y)
    (X : septic x = 0) (Y : septic y = 0) : resolvent (x + y) = 0 := by
  dsimp only [septic] at X Y
  have div :
    x ^ 6 + x ^ 5 * y + x ^ 4 * y ^ 2 + x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 + x * y ^ 5 + y ^ 6 -
        56 =
      0 :=
    (mul_eq_zero.mp
          (show
            (x - y) *
                (x ^ 6 + x ^ 5 * y + x ^ 4 * y ^ 2 + x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 +
                      x * y ^ 5 +
                    y ^ 6 -
                  56) =
              0
            by linear_combination X - Y)).resolve_left
      (sub_ne_zero.mpr N)
  dsimp only [resolvent];
  linear_combination
    (25214 * x ^ 15 - 1676192 * x ^ 9 + 1138176 * x ^ 8 + 14364 * x ^ 5 * y ^ 10 +
                                          4655 * x ^ 4 * y ^ 11 +
                                        1120 * x ^ 3 * y ^ 12 +
                                      14795648 * x ^ 3 +
                                    189 * x ^ 2 * y ^ 13 -
                                  8193024 * x ^ 2 +
                                20 * x * y ^ 14 -
                              3995136 * x +
                            y ^ 15 +
                          y ^ 9 * (33915 * x ^ 6 + 1456) +
                        y ^ 8 * (62017 * x ^ 7 + 20664 * x - 2736) +
                      y ^ 7 * (87230 * x ^ 8 + 135464 * x ^ 2 - 35568 * x) +
                    y ^ 6 * (90629 * x ^ 9 + 542136 * x ^ 3 - 210672 * x ^ 2) +
                  y ^ 5 * (59906 * x ^ 10 + 1471960 * x ^ 4 - 746928 * x ^ 3) +
                y ^ 4 * (4655 * x ^ 11 + 2836904 * x ^ 5 - 1742832 * x ^ 4) +
              y ^ 3 * (-44422 * x ^ 12 + 3897656 * x ^ 6 - 2738736 * x ^ 5 - 84672) +
            y ^ 2 *
              (-56525 * x ^ 13 + 3577168 * x ^ 7 - 2738736 * x ^ 6 - 254016 * x - 72576) +
          y *
            (-25193 * x ^ 14 + 1432592 * x ^ 8 - 1176480 * x ^ 7 + 1941184 * x ^ 2 -
                1274112 * x -
              665856)) *
        div +
      (-25213 * x ^ 14 + 56714 * x ^ 12 * y ^ 2 + 102256 * x ^ 11 * y ^ 3 +
                                102256 * x ^ 10 * y ^ 4 +
                              56714 * x ^ 9 * y ^ 5 +
                            1677648 * x ^ 8 +
                          x ^ 7 * (69312 - 1146208 * y) -
                        3175984 * x ^ 6 * y ^ 2 +
                      x ^ 5 * (-3355520 * y ^ 3 - 194208 * y ^ 2) +
                    x ^ 4 * (-2170112 * y ^ 4 - 388416 * y ^ 3) +
                  x ^ 3 * (-805168 * y ^ 5 - 388416 * y ^ 4) +
                x ^ 2 * (-194208 * y ^ 5 - 14880320) +
              x * (-2195200 * y - 4634112) -
            752640 * y +
          2304) *
        X

open Classical in
/-- **The twenty-one pair sums of the alternating septic.**
The sums of distinct pairs of roots of $X⁷-56X+48$ are distinct rational conjugates of degree
21. Their common minimal polynomial factors modulo 5 into three septics; modulo 23 its
irreducible factor degrees are 1, 1, 2, 2, 3, 6, 6. Neither reduction has repeated factors.

Source: K. Conrad, [*Recognizing Galois groups Sₙ and Aₙ*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisSnAn.pdf),
Example 2.7, p. 4. The pair-sum minimal polynomial and both factorizations are derived here. -/
public theorem the_twenty_one_pair_sums_of_the_alternating_septic :
    let K := AlgebraicClosure ℚ;
    let f : ℚ[X] := X ^ 7 - 56 * X + 48
    let G {R : Type} [Ring R] (t : R) : R :=
      t ^ 21 + 1400 * t ^ 15 - 2736 * t ^ 14 - 166208 * t ^ 9 + 80640 * t ^ 8 -
                665856 * t ^ 7 +
              4741632 * t ^ 3 +
            4064256 * t ^ 2 +
          1161216 * t +
        110592
    let S := (f.rootSet K).toFinite.toFinset.powersetCard 2
    let V (s : Finset K) := s.sum id
    Set.InjOn V (S : Set (Finset K)) ∧
      (V '' (S : Set (Finset K))) = (G (X : ℚ[X])).rootSet K ∧
        (V '' (S : Set (Finset K))).ncard = 21 ∧
          (∀ t ∈ S, minpoly ℚ (V t) = G X) ∧
            (∃ l : List ((ZMod 5)[X]),
                l.prod = G X ∧
                  l.map natDegree = [7, 7, 7] ∧
                    (∀ t ∈ l, Irreducible t) ∧ l.Pairwise (· ≠ ·)) ∧
              ∃ l : List ((ZMod 23)[X]),
                l.prod = G X ∧
                  l.map natDegree = [1, 1, 2, 2, 3, 6, 6] ∧
                    (∀ t ∈ l, Irreducible t) ∧ l.Pairwise (· ≠ ·) := by
  classical
  intro K f G S V; let R := (f.rootSet K).toFinite.toFinset
  have M : f.Monic := by dsimp only [f]; monicity!
  have sf : f.Separable := by
    have der : derivative f = 7 * X ^ 6 - 56 := by
      simp only [derivative_sub, derivative_X_pow_succ, Nat.cast_ofNat, map_add, map_one,
        derivative_mul, derivative_ofNat, zero_mul, derivative_X, mul_one, zero_add,
        add_zero, sub_left_inj, mul_eq_mul_right_iff, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, pow_eq_zero_iff, X_ne_zero, or_false, f];
      rw [show (1 : ℚ[X]) = C 1 by simp, show (7 : ℚ[X]) = C 7 from (C_ofNat 7).symm, ←
        C_add];
      norm_num
    rw [separable_def, der];
    use C (-1 / 336 : ℚ) * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1),
      C (1 / 2352 : ℚ) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X - 48)
    dsimp only [f];
    have eq : C (-1 / 336 : ℚ) = -7 * C (1 / 2352 : ℚ) := by
      rw [show (-7 : ℚ[X]) = C (-7 : ℚ) by rw [map_neg, C_ofNat], ← C_mul]; norm_num
    have norm : (2352 : ℚ[X]) * C (1 / 2352 : ℚ) = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
    rw [eq]; linear_combination norm
  have card (p : ℚ[X]) (hp : p.Separable) : (p.rootSet K).ncard = p.natDegree := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      card_rootSet_eq_natDegree hp (IsAlgClosed.splits _)]
  have cf : (f.rootSet K).ncard = 7 := (card _ sf).trans (by dsimp only [f]; compute_degree!)
  have count : S.card = 21 := by
    change (R.powersetCard 2).card = _; rw [Finset.card_powersetCard];
    have eq : R.card = 7 := by rw [← Set.ncard_coe_finset]; simpa [R] using cf
    rw [eq]; decide
  let g := resolvent (X : ℚ[X]); have mg : g.Monic := by dsimp [g, resolvent]; monicity!
  have roots (x : K) : x ∈ f.rootSet K ↔ septic x = 0 := by
    rw [mem_rootSet_of_ne M.ne_zero];
    simp only [f, septic, map_pow, map_add, map_sub, map_mul, map_ofNat, aeval_X]
  have min (x y : K) (A : x ∈ f.rootSet K) (B : y ∈ f.rootSet K) (N : x ≠ y) :
    minpoly ℚ (x + y) = g := by
    symm; apply minpoly.eq_of_irreducible_of_monic irr _ mg;
    simpa only [g, resolvent, map_pow, map_sub, map_add, map_mul, map_ofNat, aeval_X] using
      relation x y N ((roots _).mp A) ((roots _).mp B)
  have ms (s : Finset K) (h : s ∈ S) : minpoly ℚ (V s) = g := by
    obtain ⟨sub, n⟩ := Finset.mem_powersetCard.mp h;
    obtain ⟨x, y, N, rfl⟩ := Finset.card_eq_two.mp n
    have hx := sub (Finset.mem_insert_self x { y });
    have hy := sub (show y ∈ ({ x, y } : Finset K) by simp)
    rw [show V { x, y } = x + y by simpa [V] using (Finset.sum_pair (f := id) N)];
    exact min _ _ (by simpa [R] using hx) (by simpa [R] using hy) N
  have eq : V '' (S : Set (Finset K)) = g.rootSet K := by
    ext z; rw [mem_rootSet_of_ne mg.ne_zero]; constructor
    · rintro ⟨s, h, rfl⟩; rw [← ms _ h]; exact minpoly.aeval ..
    · intro h;
      obtain ⟨a, A, b, B, N⟩ :=
        (Set.one_lt_ncard (s := f.rootSet K)).mp (cf ▸ (by decide : 1 < 7));
      have mz := minpoly.eq_of_irreducible_of_monic irr h mg
      have conj : IsConjRoot ℚ z (a + b) := mz.symm.trans (min _ _ A B N).symm
      obtain ⟨σ, H⟩ := conj.exists_algEquiv;
      have keep (v : K) (m : v ∈ f.rootSet K) : σ v ∈ R := by
        change σ v ∈ (f.rootSet K).toFinite.toFinset;
        simp only [Set.Finite.mem_toFinset, mem_rootSet_of_ne M.ne_zero, aeval_algHom_apply,
          aeval_eq_zero_of_mem_rootSet m, map_zero]
      have D := σ.injective.ne N;
      refine ⟨{σ a, σ b}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair D⟩, ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx;
        rcases hx with rfl | rfl; exacts [keep a A, keep b B]
      · change ∑ x ∈ {σ a, σ b}, id x = z; rw [Finset.sum_pair D];
        exact (map_add σ a b).symm.trans H
  have n : (V '' (S : Set (Finset K))).ncard = 21 :=
    eq ▸ (card _ irr.separable).trans (by dsimp [g, resolvent]; compute_degree!)
  have GQ {A : Type} [CommRing A] (v : A) : G v = resolvent v := by dsimp [G, resolvent]; ring
  simp only [GQ]; refine ⟨Finset.card_image_iff.mp ?_, eq, n, ms, factors5, factors23⟩
  rw [← Set.ncard_coe_finset, Finset.coe_image, n, count]

end MetaMathlibExt
