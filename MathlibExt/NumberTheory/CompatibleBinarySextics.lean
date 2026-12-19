/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Finite.PrimitivePolynomial
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

namespace MetaMathlibExt
open Polynomial
private abbrev R := (ZMod 2)[X]
private lemma two : (2 : R) = 0 := by exact CharP.cast_eq_zero R 2

private lemma primitiveOfCertificates {f : R} (degree : f.natDegree = 6) (mon : f.Monic)
    (field : f ∣ X ^ 64 - X) (sub3 : IsCoprime f (X ^ 8 - X))
    (sub2 : IsCoprime f (X ^ 4 - X)) (sub1 : IsCoprime f (X ^ 2 - X))
    (cp9 : IsCoprime f (X ^ 9 - 1)) (cp21 : IsCoprime f (X ^ 21 - 1)) :
    f.IsPrimitivePolynomial := by
  have irr : Irreducible f := by
    apply (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rw [degree]; decide)).mpr
    rw [Nat.card_zmod,degree]; refine ⟨field,?_⟩
    intro m hd ne; have h := Nat.le_of_dvd (by decide : 0<6) hd
    interval_cases m <;> first | exact sub1 | exact sub2 | exact sub3 | exact (ne rfl).elim
                               | norm_num at hd
  refine ⟨mon,irr,?_⟩; rw [Nat.card_zmod,degree]
  let binaryPrimitiveField : Fact (Irreducible f) := ⟨irr⟩
  let a := AdjoinRoot.root f
  have eq (q : R) : f ∣ q ↔ aeval a q = 0 :=
    (irr.dvd_iff_aeval_eq_zero (b:=a) (by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self])).symm
  have nn (k : ℕ) (cp : IsCoprime f (X^k-1)) : a^k≠1 := by
    intro h; exact irr.not_isUnit (cp.isUnit_of_dvd' dvd_rfl ((eq _).mpr (by simp [h])))
  have hp : a^64=a := by simpa [sub_eq_zero] using (eq _).mp field
  have nz : a≠0 := by
    intro z; have d := (eq X).mpr (by simpa using z)
    have e := natDegree_le_of_dvd d (X_ne_zero (R:=ZMod 2)); rw [natDegree_X,degree] at e; omega
  have cyc : a^63=1 := by apply mul_right_cancel₀ nz; simpa [← pow_succ] using hp
  have div := orderOf_dvd_of_pow_eq_one cyc
  have small := Nat.le_of_dvd (by decide : 0<63) div
  have exc : ¬(orderOf a ∣ 9) ∧ ¬(orderOf a ∣ 21) :=
    ⟨mt orderOf_dvd_iff_pow_eq_one.mp (nn 9 cp9),mt orderOf_dvd_iff_pow_eq_one.mp (nn 21 cp21)⟩
  exact (by decide : ∀ i : Fin 64, i.val ∣ 63 → ¬(i.val ∣ 9) ∧ ¬(i.val ∣ 21) → i.val=63)
    ⟨orderOf a,Nat.lt_succ_of_le small⟩ div exc

private noncomputable def s67 : R := X ^ 6 + X + 1
private lemma deg67 : s67.natDegree = 6 := by unfold s67; compute_degree!
private lemma mon67 : s67.Monic := by unfold s67; monicity!
private lemma field67 : s67 ∣ (X ^ 64 - X) := by
  refine ⟨X ^ 58 + X ^ 53 + X ^ 52 + X ^ 48 + X ^ 46 + X ^ 43 + X ^ 42 + X ^ 41 + X ^ 40 +
        X ^ 38 + X ^ 34 + X ^ 33 + X ^ 32 + X ^ 29 + X ^ 26 + X ^ 24 + X ^ 23 + X ^ 21 +
        X ^ 20 + X ^ 19 + X ^ 17 + X ^ 16 + X ^ 13 + X ^ 12 + X ^ 10 + X ^ 8 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X,?_⟩
  unfold s67
  linear_combination (-X ^ 59 - X ^ 58 - X ^ 54 - X ^ 53 - X ^ 52 - X ^ 49 - X ^ 48 - X ^ 47 -
        X ^ 46 - X ^ 44 - X ^ 43 - X ^ 42 - X ^ 41 - X ^ 40 - X ^ 39 - X ^ 38 - X ^ 35 -
        X ^ 34 - X ^ 33 - X ^ 32 - X ^ 30 - X ^ 29 - X ^ 27 - X ^ 26 - X ^ 25 - X ^ 24 -
        X ^ 23 - X ^ 22 - X ^ 21 - X ^ 20 - X ^ 19 - X ^ 18 - X ^ 17 - X ^ 16 - X ^ 14 -
        X ^ 13 - X ^ 12 - X ^ 11 - X ^ 10 - X ^ 9 - X ^ 8 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 -
        X ^ 3 - X ^ 2 - X) * two
private lemma sub367 : IsCoprime s67 (X ^ 8 - X) := by
  refine ⟨X ^ 6 + X ^ 4 + X ^ 3 + X + 1, X ^ 4 + X ^ 2 + X, ?_⟩
  unfold s67
  linear_combination (X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X) * two
private lemma sub267 : IsCoprime s67 (X ^ 4 - X) := by
  refine ⟨X ^ 3 + X ^ 2 + 1, X ^ 5 + X ^ 4 + X + 1, ?_⟩
  unfold s67
  linear_combination (X ^ 9 + X ^ 8 + X ^ 4 + X ^ 3) * two
private lemma sub167 : IsCoprime s67 (X ^ 2 - X) := by
  refine ⟨1, X ^ 4 + X ^ 3 + X ^ 2 + X + 1, ?_⟩
  unfold s67
  linear_combination (X ^ 6) * two
private lemma ord967 : IsCoprime s67 (X ^ 9 - 1) := by
  refine ⟨X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X, X ^ 3 + X ^ 2 + X + 1, ?_⟩
  unfold s67
  linear_combination (X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 - 1) * two
private lemma ord2167 : IsCoprime s67 (X ^ 21 - 1) := by
  refine ⟨X ^ 20 + X ^ 19 + X ^ 18 + X ^ 16 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 7 + X ^ 4 +
        X ^ 2 + X, X ^ 5 + X ^ 4 + X ^ 3 + X + 1, ?_⟩
  unfold s67
  linear_combination (X ^ 26 + X ^ 25 + X ^ 24 + X ^ 22 + X ^ 21 + X ^ 20 + X ^ 19 + X ^ 18 +
        X ^ 17 + X ^ 16 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 2 - 1) * two
private lemma prim67 : s67.IsPrimitivePolynomial :=
  primitiveOfCertificates deg67 mon67 field67 sub367 sub267 sub167 ord967 ord2167

private noncomputable def s109 : R := X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 + 1
private lemma deg109 : s109.natDegree = 6 := by unfold s109; compute_degree!
private lemma mon109 : s109.Monic := by unfold s109; monicity!
private lemma field109 : s109 ∣ (X ^ 64 - X) := by
  refine ⟨X ^ 58 + X ^ 57 + X ^ 56 + X ^ 51 + X ^ 48 + X ^ 44 + X ^ 43 + X ^ 41 + X ^ 40 +
        X ^ 37 + X ^ 35 + X ^ 34 + X ^ 32 + X ^ 30 + X ^ 29 + X ^ 28 + X ^ 26 + X ^ 25 +
        X ^ 24 + X ^ 23 + X ^ 20 + X ^ 19 + X ^ 15 + X ^ 13 + X ^ 11 + X ^ 8 + X ^ 7 + X ^ 6 +
        X ^ 5 + X ^ 4 + X ^ 3 + X,?_⟩
  unfold s109
  linear_combination (-X ^ 63 - X ^ 62 - X ^ 61 - X ^ 60 - X ^ 59 - X ^ 58 - X ^ 57 - X ^ 56 -
        X ^ 54 - X ^ 53 - X ^ 51 - X ^ 50 - X ^ 49 - X ^ 48 - X ^ 47 - 2 * X ^ 46 - X ^ 45 -
        X ^ 44 - 2 * X ^ 43 - X ^ 42 - X ^ 41 - 2 * X ^ 40 - X ^ 39 - X ^ 38 - 2 * X ^ 37 -
        X ^ 36 - 2 * X ^ 35 - 2 * X ^ 34 - X ^ 33 - 2 * X ^ 32 - 2 * X ^ 31 - 2 * X ^ 30 -
        2 * X ^ 29 - 2 * X ^ 28 - X ^ 27 - 2 * X ^ 26 - 2 * X ^ 25 - X ^ 24 - X ^ 23 - X ^ 22 -
        X ^ 21 - X ^ 20 - X ^ 19 - X ^ 18 - X ^ 17 - X ^ 16 - X ^ 15 - X ^ 14 - 2 * X ^ 13 -
        X ^ 12 - 2 * X ^ 11 - 2 * X ^ 10 - 2 * X ^ 9 - 2 * X ^ 8 - 2 * X ^ 7 - 2 * X ^ 6 -
        X ^ 5 - X ^ 4 - X ^ 3 - X) * two
private lemma sub3109 : IsCoprime s109 (X ^ 8 - X) := by
  refine ⟨X ^ 2 + X + 1, 1, ?_⟩
  unfold s109
  linear_combination (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2) * two
private lemma sub2109 : IsCoprime s109 (X ^ 4 - X) := by
  refine ⟨1, X ^ 2 + X, ?_⟩
  unfold s109
  linear_combination (X ^ 6 + X ^ 5) * two
private lemma sub1109 : IsCoprime s109 (X ^ 2 - X) := by
  refine ⟨1, X ^ 4 + X, ?_⟩
  unfold s109
  linear_combination (X ^ 6 + X ^ 3) * two
private lemma ord9109 : IsCoprime s109 (X ^ 9 - 1) := by
  refine ⟨X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + 1, X ^ 4 + X ^ 2, ?_⟩
  unfold s109
  linear_combination (X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + 2 * X ^ 9 + X ^ 8 + X ^ 7 +
        2 * X ^ 6 + X ^ 5 + X ^ 3) * two
private lemma ord21109 : IsCoprime s109 (X ^ 21 - 1) := by
  refine ⟨X ^ 19 + X ^ 18 + X ^ 15 + X ^ 13 + X ^ 12 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 +
        X ^ 3 + X ^ 2 + X, X ^ 4 + X ^ 2 + X + 1, ?_⟩
  unfold s109
  linear_combination (X ^ 25 + X ^ 24 + X ^ 23 + X ^ 22 + 2 * X ^ 21 + X ^ 20 + X ^ 19 +
        2 * X ^ 18 + X ^ 17 + X ^ 16 + 2 * X ^ 15 + X ^ 14 + 2 * X ^ 13 + 2 * X ^ 12 + X ^ 11 +
        2 * X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 + 2 * X ^ 7 + 2 * X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 -
        1) * two
private lemma prim109 : s109.IsPrimitivePolynomial :=
  primitiveOfCertificates deg109 mon109 field109 sub3109 sub2109 sub1109 ord9109 ord21109

private noncomputable def s115 : R := X ^ 6 + X ^ 5 + X ^ 4 + X + 1
private lemma deg115 : s115.natDegree = 6 := by unfold s115; compute_degree!
private lemma mon115 : s115.Monic := by unfold s115; monicity!
private lemma field115 : s115 ∣ (X ^ 64 - X) := by
  refine ⟨X ^ 58 + X ^ 57 + X ^ 55 + X ^ 54 + X ^ 53 + X ^ 50 + X ^ 49 + X ^ 45 + X ^ 44 +
        X ^ 43 + X ^ 41 + X ^ 39 + X ^ 38 + X ^ 37 + X ^ 36 + X ^ 35 + X ^ 34 + X ^ 32 +
        X ^ 31 + X ^ 29 + X ^ 25 + X ^ 20 + X ^ 18 + X ^ 17 + X ^ 14 + X ^ 12 + X ^ 10 +
        X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + X,?_⟩
  unfold s115
  linear_combination (-X ^ 63 - X ^ 62 - X ^ 61 - X ^ 60 - 2 * X ^ 59 - 2 * X ^ 58 - X ^ 57 -
        X ^ 56 - 2 * X ^ 55 - 2 * X ^ 54 - X ^ 53 - X ^ 51 - 2 * X ^ 50 - 2 * X ^ 49 - X ^ 48 -
        X ^ 47 - X ^ 46 - 2 * X ^ 45 - 2 * X ^ 44 - 2 * X ^ 43 - 2 * X ^ 42 - 2 * X ^ 41 -
        2 * X ^ 40 - 2 * X ^ 39 - 2 * X ^ 38 - 2 * X ^ 37 - 2 * X ^ 36 - 2 * X ^ 35 - X ^ 34 -
        X ^ 33 - X ^ 32 - X ^ 31 - X ^ 30 - X ^ 29 - X ^ 26 - X ^ 25 - X ^ 24 - X ^ 23 -
        X ^ 22 - X ^ 21 - X ^ 20 - X ^ 19 - 2 * X ^ 18 - X ^ 17 - X ^ 16 - X ^ 15 - X ^ 14 -
        X ^ 13 - X ^ 12 - X ^ 11 - X ^ 10 - X ^ 9 - 2 * X ^ 8 - 2 * X ^ 7 - X ^ 6 - X ^ 5 -
        X ^ 4 - X ^ 3 - X ^ 2 - X) * two
private lemma sub3115 : IsCoprime s115 (X ^ 8 - X) := by
  refine ⟨X ^ 7 + X ^ 6 + X ^ 3 + X + 1, X ^ 5 + X ^ 2 + X, ?_⟩
  unfold s115
  linear_combination (X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + 2 * X ^ 7 + X ^ 6 +
        X ^ 5 + X ^ 4 + X) * two
private lemma sub2115 : IsCoprime s115 (X ^ 4 - X) := by
  refine ⟨X ^ 3 + X + 1, X ^ 5 + X ^ 4 + X ^ 2 + X, ?_⟩
  unfold s115
  linear_combination (X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X) * two
private lemma sub1115 : IsCoprime s115 (X ^ 2 - X) := by
  refine ⟨1, X ^ 4 + X ^ 2 + X + 1, ?_⟩
  unfold s115
  linear_combination (X ^ 6 + X ^ 4) * two
private lemma ord9115 : IsCoprime s115 (X ^ 9 - 1) := by
  refine ⟨X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1, X ^ 5 + X ^ 3, ?_⟩
  unfold s115
  linear_combination (X ^ 14 + X ^ 13 + 2 * X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + 2 * X ^ 8 +
        2 * X ^ 7 + 2 * X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2 + X) * two
private lemma ord21115 : IsCoprime s115 (X ^ 21 - 1) := by
  refine ⟨X ^ 19 + X ^ 17 + X ^ 16 + X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 +
        X ^ 7 + X ^ 3, X ^ 4 + X ^ 3 + 1, ?_⟩
  unfold s115
  linear_combination (X ^ 25 + X ^ 24 + X ^ 23 + X ^ 22 + 2 * X ^ 21 + 2 * X ^ 20 +
        2 * X ^ 19 + 2 * X ^ 18 + 2 * X ^ 17 + 2 * X ^ 16 + 2 * X ^ 15 + 2 * X ^ 14 +
        2 * X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 - 1) * two
private lemma prim115 : s115.IsPrimitivePolynomial :=
  primitiveOfCertificates deg115 mon115 field115 sub3115 sub2115 sub1115 ord9115 ord21115

private noncomputable def s91 : R := X ^ 6 + X ^ 4 + X ^ 3 + X + 1
private lemma deg91 : s91.natDegree = 6 := by unfold s91; compute_degree!
private lemma mon91 : s91.Monic := by unfold s91; monicity!
private lemma field91 : s91 ∣ (X ^ 64 - X) := by
  refine ⟨X ^ 58 + X ^ 56 + X ^ 55 + X ^ 54 + X ^ 53 + X ^ 52 + X ^ 51 + X ^ 48 + X ^ 46 +
        X ^ 44 + X ^ 40 + X ^ 39 + X ^ 36 + X ^ 35 + X ^ 34 + X ^ 33 + X ^ 31 + X ^ 30 +
        X ^ 29 + X ^ 27 + X ^ 25 + X ^ 24 + X ^ 22 + X ^ 19 + X ^ 18 + X ^ 16 + X ^ 15 +
        X ^ 11 + X ^ 8 + X ^ 3 + X ^ 2 + X,?_⟩
  unfold s91
  linear_combination (-X ^ 62 - X ^ 61 - X ^ 60 - 2 * X ^ 59 - 2 * X ^ 58 - 2 * X ^ 57 -
        2 * X ^ 56 - 2 * X ^ 55 - 2 * X ^ 54 - X ^ 53 - 2 * X ^ 52 - X ^ 51 - X ^ 50 - X ^ 49 -
        X ^ 48 - X ^ 47 - X ^ 46 - X ^ 45 - X ^ 44 - X ^ 43 - X ^ 42 - X ^ 41 - 2 * X ^ 40 -
        2 * X ^ 39 - X ^ 38 - 2 * X ^ 37 - 2 * X ^ 36 - 2 * X ^ 35 - 2 * X ^ 34 - 2 * X ^ 33 -
        X ^ 32 - 2 * X ^ 31 - 2 * X ^ 30 - X ^ 29 - 2 * X ^ 28 - X ^ 27 - X ^ 26 - 2 * X ^ 25 -
        X ^ 24 - X ^ 23 - 2 * X ^ 22 - X ^ 21 - X ^ 20 - 2 * X ^ 19 - X ^ 18 - X ^ 17 -
        X ^ 16 - X ^ 15 - X ^ 14 - X ^ 12 - X ^ 11 - X ^ 9 - X ^ 8 - X ^ 7 - X ^ 6 - X ^ 5 -
        X ^ 4 - X ^ 3 - X ^ 2 - X) * two
private lemma sub391 : IsCoprime s91 (X ^ 8 - X) := by
  refine ⟨X ^ 6 + X + 1, X ^ 4 + X ^ 2 + X, ?_⟩
  unfold s91
  linear_combination (X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X) * two
private lemma sub291 : IsCoprime s91 (X ^ 4 - X) := by
  refine ⟨1, X ^ 2 + 1, ?_⟩
  unfold s91
  linear_combination (X ^ 6 + X ^ 4) * two
private lemma sub191 : IsCoprime s91 (X ^ 2 - X) := by
  refine ⟨1, X ^ 4 + X ^ 3 + X + 1, ?_⟩
  unfold s91
  linear_combination (X ^ 6 + X ^ 3) * two
private lemma ord991 : IsCoprime s91 (X ^ 9 - 1) := by
  refine ⟨X ^ 8 + X ^ 6 + X ^ 5 + X ^ 3 + 1, X ^ 5 + X, ?_⟩
  unfold s91
  linear_combination (X ^ 14 + X ^ 12 + X ^ 11 + X ^ 10 + 2 * X ^ 9 + X ^ 8 + X ^ 7 +
        2 * X ^ 6 + X ^ 4 + X ^ 3) * two
private lemma ord2191 : IsCoprime s91 (X ^ 21 - 1) := by
  refine ⟨X ^ 18 + X ^ 17 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 5 +
        X ^ 3 + X ^ 2 + 1, X ^ 3 + X ^ 2 + X, ?_⟩
  unfold s91
  linear_combination (X ^ 24 + X ^ 23 + X ^ 22 + X ^ 21 + X ^ 20 + X ^ 19 + 2 * X ^ 18 +
        2 * X ^ 17 + X ^ 16 + 2 * X ^ 15 + 2 * X ^ 14 + 2 * X ^ 13 + 2 * X ^ 12 + 2 * X ^ 11 +
        X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 + X ^ 7 + 2 * X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3) * two
private lemma prim91 : s91.IsPrimitivePolynomial :=
  primitiveOfCertificates deg91 mon91 field91 sub391 sub291 sub191 ord991 ord2191

private noncomputable def s97 : R := X ^ 6 + X ^ 5 + 1
private lemma deg97 : s97.natDegree = 6 := by unfold s97; compute_degree!
private lemma mon97 : s97.Monic := by unfold s97; monicity!
private lemma field97 : s97 ∣ (X ^ 64 - X) := by
  refine ⟨X ^ 58 + X ^ 57 + X ^ 56 + X ^ 55 + X ^ 54 + X ^ 53 + X ^ 51 + X ^ 49 + X ^ 47 +
        X ^ 46 + X ^ 43 + X ^ 42 + X ^ 40 + X ^ 39 + X ^ 38 + X ^ 36 + X ^ 35 + X ^ 33 +
        X ^ 30 + X ^ 27 + X ^ 26 + X ^ 25 + X ^ 21 + X ^ 19 + X ^ 18 + X ^ 17 + X ^ 16 +
        X ^ 13 + X ^ 11 + X ^ 7 + X ^ 6 + X,?_⟩
  unfold s97
  linear_combination (-X ^ 63 - X ^ 62 - X ^ 61 - X ^ 60 - X ^ 59 - X ^ 58 - X ^ 57 - X ^ 56 -
        X ^ 55 - X ^ 54 - X ^ 53 - X ^ 52 - X ^ 51 - X ^ 49 - X ^ 48 - X ^ 47 - X ^ 46 -
        X ^ 45 - X ^ 44 - X ^ 43 - X ^ 42 - X ^ 41 - X ^ 40 - X ^ 39 - X ^ 38 - X ^ 36 -
        X ^ 35 - X ^ 33 - X ^ 32 - X ^ 31 - X ^ 30 - X ^ 27 - X ^ 26 - X ^ 25 - X ^ 24 -
        X ^ 23 - X ^ 22 - X ^ 21 - X ^ 19 - X ^ 18 - X ^ 17 - X ^ 16 - X ^ 13 - X ^ 12 -
        X ^ 11 - X ^ 7 - X ^ 6 - X) * two
private lemma sub397 : IsCoprime s97 (X ^ 8 - X) := by
  refine ⟨X ^ 5 + X ^ 4 + X ^ 2 + X + 1, X ^ 3 + X + 1, ?_⟩
  unfold s97
  linear_combination (X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5) * two
private lemma sub297 : IsCoprime s97 (X ^ 4 - X) := by
  refine ⟨X ^ 3 + X + 1, X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1, ?_⟩
  unfold s97
  linear_combination (X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6) * two
private lemma sub197 : IsCoprime s97 (X ^ 2 - X) := by
  refine ⟨1, X ^ 4, ?_⟩
  unfold s97
  linear_combination (X ^ 6) * two
private lemma ord997 : IsCoprime s97 (X ^ 9 - 1) := by
  refine ⟨X ^ 8 + X ^ 7 + X ^ 6 + X ^ 2 + 1, X ^ 5 + X ^ 2, ?_⟩
  unfold s97
  linear_combination (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 8 + X ^ 7 + X ^ 6) * two
private lemma ord2197 : IsCoprime s97 (X ^ 21 - 1) := by
  refine ⟨X ^ 20 + X ^ 18 + X ^ 17 + X ^ 16 + X ^ 14 + X ^ 13 + X ^ 11 + X ^ 8 + X ^ 5 +
        X ^ 4 + X ^ 3, X ^ 5 + X ^ 4 + X ^ 3 + 1, ?_⟩
  unfold s97
  linear_combination (X ^ 26 + X ^ 25 + X ^ 24 + X ^ 23 + X ^ 22 + X ^ 21 + X ^ 20 + X ^ 19 +
        X ^ 18 + X ^ 17 + X ^ 16 + X ^ 14 + X ^ 13 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 - 1) * two
private lemma prim97 : s97.IsPrimitivePolynomial :=
  primitiveOfCertificates deg97 mon97 field97 sub397 sub297 sub197 ord997 ord2197

private noncomputable def s103 : R := X ^ 6 + X ^ 5 + X ^ 2 + X + 1
private lemma deg103 : s103.natDegree = 6 := by unfold s103; compute_degree!
private lemma mon103 : s103.Monic := by unfold s103; monicity!
private lemma field103 : s103 ∣ (X ^ 64 - X) := by
  refine ⟨X ^ 58 + X ^ 57 + X ^ 56 + X ^ 55 + X ^ 52 + X ^ 49 + X ^ 47 + X ^ 45 + X ^ 42 +
        X ^ 41 + X ^ 39 + X ^ 34 + X ^ 30 + X ^ 28 + X ^ 27 + X ^ 25 + X ^ 24 + X ^ 23 +
        X ^ 22 + X ^ 21 + X ^ 20 + X ^ 18 + X ^ 16 + X ^ 15 + X ^ 14 + X ^ 10 + X ^ 9 + X ^ 6 +
        X ^ 5 + X ^ 4 + X ^ 2 + X,?_⟩
  unfold s103
  linear_combination (-X ^ 63 - X ^ 62 - X ^ 61 - X ^ 60 - X ^ 59 - 2 * X ^ 58 - 2 * X ^ 57 -
        X ^ 56 - X ^ 55 - X ^ 54 - X ^ 53 - X ^ 52 - X ^ 51 - X ^ 50 - X ^ 49 - X ^ 48 -
        2 * X ^ 47 - X ^ 46 - X ^ 45 - X ^ 44 - X ^ 43 - X ^ 42 - X ^ 41 - X ^ 40 - X ^ 39 -
        X ^ 36 - X ^ 35 - X ^ 34 - X ^ 33 - X ^ 32 - X ^ 31 - 2 * X ^ 30 - 2 * X ^ 29 -
        2 * X ^ 28 - 2 * X ^ 27 - 2 * X ^ 26 - 2 * X ^ 25 - 2 * X ^ 24 - 2 * X ^ 23 -
        2 * X ^ 22 - 2 * X ^ 21 - 2 * X ^ 20 - X ^ 19 - X ^ 18 - X ^ 17 - 2 * X ^ 16 -
        2 * X ^ 15 - X ^ 14 - X ^ 12 - 2 * X ^ 11 - 2 * X ^ 10 - X ^ 9 - X ^ 8 - 2 * X ^ 7 -
        2 * X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 - X ^ 2 - X) * two
private lemma sub3103 : IsCoprime s103 (X ^ 8 - X) := by
  refine ⟨X ^ 5 + X ^ 2 + 1, X ^ 3 + X ^ 2 + 1, ?_⟩
  unfold s103
  linear_combination (X ^ 11 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 2) * two
private lemma sub2103 : IsCoprime s103 (X ^ 4 - X) := by
  refine ⟨X ^ 3 + X ^ 2 + 1, X ^ 5 + X ^ 3 + 1, ?_⟩
  unfold s103
  linear_combination (X ^ 9 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2) * two
private lemma sub1103 : IsCoprime s103 (X ^ 2 - X) := by
  refine ⟨1, X ^ 4 + 1, ?_⟩
  unfold s103
  linear_combination (X ^ 6 + X ^ 2) * two
private lemma ord9103 : IsCoprime s103 (X ^ 9 - 1) := by
  refine ⟨X ^ 8 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X, X ^ 5 + X ^ 4 + X ^ 3 + X + 1, ?_⟩
  unfold s103
  linear_combination (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + 2 * X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 +
        2 * X ^ 7 + 2 * X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 - 1) * two
private lemma ord21103 : IsCoprime s103 (X ^ 21 - 1) := by
  refine ⟨X ^ 20 + X ^ 19 + X ^ 17 + X ^ 12 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 + X +
        1, X ^ 5 + X ^ 3 + X ^ 2, ?_⟩
  unfold s103
  linear_combination (X ^ 26 + X ^ 25 + X ^ 24 + X ^ 23 + X ^ 22 + X ^ 21 + X ^ 20 + X ^ 19 +
        X ^ 18 + X ^ 17 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + 2 * X ^ 8 +
        2 * X ^ 7 + 2 * X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) * two
private lemma prim103 : s103.IsPrimitivePolynomial :=
  primitiveOfCertificates deg103 mon103 field103 sub3103 sub2103 sub1103 ord9103 ord21103

private lemma gcdCert : (X ^ 6) * (X^42+X^21+1) + (X ^ 21 + X ^ 12 + X ^ 3 +
        1) * (X^27+X^18+1) = s67*s109*s115 := by
  unfold s67 s109 s115
  linear_combination (X ^ 48 + X ^ 39 + X ^ 30 + X ^ 27 + X ^ 21 - X ^ 17 - X ^ 16 - X ^ 15 -
        X ^ 14 - 2 * X ^ 13 - 3 * X ^ 12 - 3 * X ^ 11 - 3 * X ^ 10 - 3 * X ^ 9 - 3 * X ^ 8 -
        4 * X ^ 7 - 3 * X ^ 6 - 2 * X ^ 5 - 2 * X ^ 4 - X ^ 3 - X ^ 2 - X) * two
private lemma quadraticDiv : s67*s109*s115 ∣ (X ^ 42 + X ^ 21 + 1) := by
  refine ⟨X ^ 24 + X ^ 18 + X ^ 9 + X ^ 3 + 1,?_⟩
  unfold s67 s109 s115
  linear_combination (-X ^ 41 - X ^ 40 - X ^ 39 - X ^ 38 - 2 * X ^ 37 - 4 * X ^ 36 -
        4 * X ^ 35 - 4 * X ^ 34 - 4 * X ^ 33 - 4 * X ^ 32 - 6 * X ^ 31 - 7 * X ^ 30 -
        5 * X ^ 29 - 5 * X ^ 28 - 5 * X ^ 27 - 5 * X ^ 26 - 6 * X ^ 25 - 5 * X ^ 24 -
        3 * X ^ 23 - 4 * X ^ 22 - 5 * X ^ 21 - 5 * X ^ 20 - 5 * X ^ 19 - 5 * X ^ 18 -
        5 * X ^ 17 - 7 * X ^ 16 - 8 * X ^ 15 - 6 * X ^ 14 - 7 * X ^ 13 - 8 * X ^ 12 -
        7 * X ^ 11 - 8 * X ^ 10 - 7 * X ^ 9 - 5 * X ^ 8 - 6 * X ^ 7 - 5 * X ^ 6 - 3 * X ^ 5 -
        3 * X ^ 4 - 2 * X ^ 3 - X ^ 2 - X) * two
private lemma cubicDiv : s67*s109*s115 ∣ (X ^ 27 + X ^ 18 + 1) := by
  refine ⟨X ^ 9 + X ^ 3 + 1,?_⟩
  unfold s67 s109 s115
  linear_combination (-X ^ 26 - X ^ 25 - X ^ 24 - X ^ 23 - 2 * X ^ 22 - 4 * X ^ 21 -
        4 * X ^ 20 - 4 * X ^ 19 - 4 * X ^ 18 - 5 * X ^ 17 - 7 * X ^ 16 - 8 * X ^ 15 -
        6 * X ^ 14 - 7 * X ^ 13 - 8 * X ^ 12 - 7 * X ^ 11 - 8 * X ^ 10 - 7 * X ^ 9 -
        5 * X ^ 8 - 6 * X ^ 7 - 5 * X ^ 6 - 3 * X ^ 5 - 3 * X ^ 4 - 2 * X ^ 3 - X ^ 2 - X) * two
private lemma compatible (f : R) :
    f.IsPrimitivePolynomial ∧ f.natDegree = 6 ∧ f ∣ X^42+X^21+1 ∧ f ∣ X^27+X^18+1 ↔
      f=s67 ∨ f=s109 ∨ f=s115 := by
  constructor
  · rintro ⟨p,deg,h,j⟩; have dvd : f ∣ s67*s109*s115 :=
      gcdCert ▸ dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right j _)
    rcases p.irreducible.prime.dvd_mul.mp dvd with l|r
    · rcases p.irreducible.prime.dvd_mul.mp l with z|z
      · exact Or.inl (eq_of_monic_of_dvd_of_natDegree_le p.monic mon67 z
          (by rw [deg,deg67])).symm
      · exact Or.inr (Or.inl (eq_of_monic_of_dvd_of_natDegree_le p.monic mon109 z
          (by rw [deg,deg109])).symm)
    · exact Or.inr (Or.inr (eq_of_monic_of_dvd_of_natDegree_le p.monic mon115 r
          (by rw [deg,deg115])).symm)
  · rintro (rfl|rfl|rfl)
    all_goals first
      | refine ⟨prim67,deg67,?_,?_⟩
      | refine ⟨prim109,deg109,?_,?_⟩
      | refine ⟨prim115,deg115,?_,?_⟩
    all_goals first | apply dvd_trans _ quadraticDiv | apply dvd_trans _ cubicDiv
    all_goals simp [dvd_mul_of_dvd_left]


private lemma allSix (f : R) : f.IsPrimitivePolynomial ∧ f.natDegree=6 ↔
    f=s67 ∨ f=s109 ∨ f=s115 ∨ f=s91 ∨ f=s97 ∨ f=s103 := by
  constructor
  · rintro ⟨p,h⟩; let a := AdjoinRoot.root f
    let binarySexticIrreducible : Fact (Irreducible f) := ⟨p.irreducible⟩
    have ord : orderOf a=63 := by rw [p.root_orderOf,Nat.card_zmod,h]; decide
    have I (k : ℕ) : f ∣ X^k-1 ↔ 63 ∣ k := by
      rw [← p.irreducible.dvd_iff_aeval_eq_zero (b:=a)
        (by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self])]
      simp only [map_sub,map_pow,aeval_X,map_one,sub_eq_zero,← ord]
      exact orderOf_dvd_iff_pow_eq_one.symm
    have id : (X^9-1)*(X^21-1)*(s67 * s109 * s115 * s91 * s97 * s103)=(X^63-1)*(X^3-1) := by
      unfold s67 s109 s115 s91 s97 s103
      linear_combination (2 * X ^ 65 + 4 * X ^ 64 + 7 * X ^ 63 + 10 * X ^ 62 + 15 * X ^ 61 +
        24 * X ^ 60 + 36 * X ^ 59 + 48 * X ^ 58 + 61 * X ^ 57 + 74 * X ^ 56 + 90 * X ^ 55 +
        112 * X ^ 54 + 128 * X ^ 53 + 136 * X ^ 52 + 140 * X ^ 51 + 138 * X ^ 50 +
        138 * X ^ 49 + 133 * X ^ 48 + 110 * X ^ 47 + 80 * X ^ 46 + 45 * X ^ 45 + 11 * X ^ 44 -
        17 * X ^ 43 - 52 * X ^ 42 - 90 * X ^ 41 - 125 * X ^ 40 - 157 * X ^ 39 - 174 * X ^ 38 -
        186 * X ^ 37 - 201 * X ^ 36 - 210 * X ^ 35 - 218 * X ^ 34 - 224 * X ^ 33 -
        218 * X ^ 32 - 210 * X ^ 31 - 201 * X ^ 30 - 186 * X ^ 29 - 174 * X ^ 28 -
        157 * X ^ 27 - 125 * X ^ 26 - 90 * X ^ 25 - 52 * X ^ 24 - 17 * X ^ 23 + 11 * X ^ 22 +
        45 * X ^ 21 + 80 * X ^ 20 + 110 * X ^ 19 + 133 * X ^ 18 + 138 * X ^ 17 + 138 * X ^ 16 +
        140 * X ^ 15 + 136 * X ^ 14 + 128 * X ^ 13 + 112 * X ^ 12 + 90 * X ^ 11 + 74 * X ^ 10 +
        61 * X ^ 9 + 48 * X ^ 8 + 36 * X ^ 7 + 24 * X ^ 6 + 15 * X ^ 5 + 10 * X ^ 4 +
        7 * X ^ 3 + 4 * X ^ 2 + 2 * X) * two
    have d : f ∣ (X^9-1)*(X^21-1)*(s67 * s109 * s115 * s91 * s97 * s103) :=
      id ▸ dvd_mul_of_dvd_left ((I 63).mpr dvd_rfl) _
    have pos := (p.irreducible.prime.dvd_mul.mp d).resolve_left fun l ↦ by
      rcases p.irreducible.prime.dvd_mul.mp l with q|q
      · exact (by decide : ¬63 ∣ 9) ((I 9).mp q)
      · exact (by decide : ¬63 ∣ 21) ((I 21).mp q)
    simp only [p.irreducible.prime.dvd_mul] at pos
    rcases pos with pos|z
    swap
    · have eq :=
        (eq_of_monic_of_dvd_of_natDegree_le p.monic mon103 z (by rw [h,deg103])).symm
      tauto
    rcases pos with pos|z
    swap
    · have eq :=
        (eq_of_monic_of_dvd_of_natDegree_le p.monic mon97 z (by rw [h,deg97])).symm
      tauto
    rcases pos with pos|z
    swap
    · have eq :=
        (eq_of_monic_of_dvd_of_natDegree_le p.monic mon91 z (by rw [h,deg91])).symm
      tauto
    rcases pos with pos|z
    swap
    · have eq :=
        (eq_of_monic_of_dvd_of_natDegree_le p.monic mon115 z (by rw [h,deg115])).symm
      tauto
    rcases pos with pos|z
    swap
    · have eq :=
        (eq_of_monic_of_dvd_of_natDegree_le p.monic mon109 z (by rw [h,deg109])).symm
      tauto
    have eq :=
      (eq_of_monic_of_dvd_of_natDegree_le p.monic mon67 pos (by rw [h,deg67])).symm
    tauto
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> first
    | exact ⟨prim67,deg67⟩
    | exact ⟨prim109,deg109⟩
    | exact ⟨prim115,deg115⟩
    | exact ⟨prim91,deg91⟩
    | exact ⟨prim97,deg97⟩
    | exact ⟨prim103,deg103⟩
private lemma liftCount {G : Type*} [CommGroup G] [Finite G] [IsCyclic G] (card : Nat.card G = 63)
    (u v : G) (hu : orderOf u = 3) (hv : orderOf v = 7) :
    Nat.card {x : G // orderOf x = 63 ∧ x ^ 21 = u ∧ x ^ 9 = v} = 3 := by
  classical
  obtain ⟨g,hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := G)).mp inferInstance
  rw [card] at hg
  let f (i : Fin 63) := g ^ (i : ℕ)
  have inj : Function.Injective f := by
    intro i j e; apply Fin.ext; exact pow_injOn_Iio_orderOf (by simp [hg])
      (by simp [hg]) e
  let e := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [card]⟩)
  obtain ⟨i,rfl⟩ := e.surjective u; obtain ⟨j,rfl⟩ := e.surjective v
  have O (k : Fin 63) : orderOf (e k)=63/Nat.gcd 63 k.val := by
    change orderOf (g^k.val)=_; rw [orderOf_pow,hg]
  have P (k l : Fin 63) (n : ℕ) : (e k)^n=e l ↔ k.val*n%63=l.val := by
    change (g^k.val)^n=g^l.val ↔ _; rw [← pow_mul,pow_eq_pow_iff_modEq,hg]
    exact (by simp [Nat.ModEq, Nat.mod_eq_of_lt l.isLt])
  let R (k : Fin 63) := 63/Nat.gcd 63 k.val=63 ∧ k.val*21%63=i.val ∧ k.val*9%63=j.val
  let E : {k : Fin 63 // R k} ≃ {x : G // orderOf x=63 ∧ x^21=e i ∧ x^9=e j} :=
    e.subtypeEquiv (by intro k; rw [O,P,P])
  rw [← Nat.card_congr E,Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ i j : Fin 63,63/Nat.gcd 63 i.val=3 → 63/Nat.gcd 63 j.val=7 →
    Fintype.card {k : Fin 63 // 63/Nat.gcd 63 k.val=63 ∧ k.val*21%63=i.val ∧
      k.val*9%63=j.val}=3) i j
      ((O i).symm.trans hu) ((O j).symm.trans hv)

/-- **The three compatible binary sextics and the fibers of their two norm maps.**
A primitive binary sextic is compatible with the quadratic and cubic norm prescriptions
exactly when a root $\alpha$ satisfies $(\alpha^{21})^2+\alpha^{21}+1=0$ and
$(\alpha^{9})^3+(\alpha^{9})^2+1=0$; the norms from $\mathbb F_{64}$ to $\mathbb F_4$ and $\mathbb
F_8$ are $x\mapsto x^{21}$ and $x\mapsto x^9$. Exactly three of the six primitive sextics over
$\mathbb F_2$ do: $X^6+X+1$, $X^6+X^5+X^3+X^2+1$ and $X^6+X^5+X^4+X+1$; the second is the least in
low-degree-first coefficient order. Each fixed pair of primitive targets in the two proper subfields
of orders four and eight has three simultaneous primitive lifts in the field of 64 elements.

Source: posed as an exercise in Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring
2019, Lecture 3, after Definition 3.15, p. 4,
<https://math.mit.edu/classes/18.783/2019/LectureNotes3.pdf#page=4>. This explicit instance
uses relative norms from the larger field to its subfields. The polynomials and counts are
derived, not tabulated in the notes. -/
public theorem compatible_primitive_binary_sextics_and_norm_fibers :
    (∀ f : (ZMod 2)[X],
      (f.IsPrimitivePolynomial ∧ f.natDegree = 6 ∧
        (AdjoinRoot.root f ^ 21) ^ 2 + AdjoinRoot.root f ^ 21 + 1 = 0 ∧
        (AdjoinRoot.root f ^ 9) ^ 3 + (AdjoinRoot.root f ^ 9) ^ 2 + 1 = 0) ↔
      f = X^6 + X + 1 ∨ f = X^6 + X^5 + X^3 + X^2 + 1 ∨ f = X^6 + X^5 + X^4 + X + 1) ∧
    (Nat.card {f : (ZMod 2)[X] // f.IsPrimitivePolynomial ∧ f.natDegree = 6} = 6) ∧
    (let w (f : (ZMod 2)[X]) := (List.range 7).map (fun i ↦ (f.coeff i).val)
     w (X^6+X^5+X^3+X^2+1) < w (X^6+X+1) ∧
       w (X^6+X^5+X^3+X^2+1) < w (X^6+X^5+X^4+X+1)) ∧
    (∀ (K : Type*) [Field K] [Finite K], Nat.card K = 64 → ∀ u v : Kˣ, orderOf u = 3 →
      orderOf v = 7 → Nat.card {x : Kˣ // orderOf x = 63 ∧ x^21=u ∧ x^9=v} = 3) ∧
    (∀ (L K : Type*) [Field L] [Field K] [Finite L] [Finite K] [Algebra L K], Nat.card K=64 →
      ∀ x : K, (Nat.card L=4 → algebraMap L K (Algebra.norm L x)=x^21) ∧
        (Nat.card L=8 → algebraMap L K (Algebra.norm L x)=x^9)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro f; change _ ↔ f=s67 ∨ f=s109 ∨ f=s115; rw [← compatible f]; let a := AdjoinRoot.root f
    have cond (p : (ZMod 2)[X]) : f ∣ p ↔ aeval a p = 0 := by
      rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]
    rw [cond,cond]; simp only [map_add,map_pow,map_one,aeval_X,← pow_mul]; rfl
  · classical
    change Set.ncard {f : R | f.IsPrimitivePolynomial ∧ f.natDegree=6} = 6
    have eq : {f : R | f.IsPrimitivePolynomial ∧ f.natDegree=6} = {s67,s109,s115,s91,s97,s103} := by
      ext f; exact allSix f
    rw [eq]
    have ne67_109 : s67 ≠ s109 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 1) h
      norm_num [s67,s109,coeff_X_pow,coeff_X,coeff_one] at e
    have ne67_115 : s67 ≠ s115 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 4) h
      norm_num [s67,s115,coeff_X_pow,coeff_X,coeff_one] at e
    have ne67_91 : s67 ≠ s91 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 3) h
      norm_num [s67,s91,coeff_X_pow,coeff_X,coeff_one] at e
    have ne67_97 : s67 ≠ s97 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 1) h
      norm_num [s67,s97,coeff_X_pow,coeff_X,coeff_one] at e
    have ne67_103 : s67 ≠ s103 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 2) h
      norm_num [s67,s103,coeff_X_pow,coeff_X,coeff_one] at e
    have ne109_115 : s109 ≠ s115 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 1) h
      norm_num [s109,s115,coeff_X_pow,coeff_X,coeff_one] at e
    have ne109_91 : s109 ≠ s91 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 1) h
      norm_num [s109,s91,coeff_X_pow,coeff_X,coeff_one] at e
    have ne109_97 : s109 ≠ s97 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 2) h
      norm_num [s109,s97,coeff_X_pow,coeff_X,coeff_one] at e
    have ne109_103 : s109 ≠ s103 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 1) h
      norm_num [s109,s103,coeff_X_pow,coeff_X,coeff_one] at e
    have ne115_91 : s115 ≠ s91 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 3) h
      norm_num [s115,s91,coeff_X_pow,coeff_X,coeff_one] at e
    have ne115_97 : s115 ≠ s97 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 1) h
      norm_num [s115,s97,coeff_X_pow,coeff_X,coeff_one] at e
    have ne115_103 : s115 ≠ s103 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 2) h
      norm_num [s115,s103,coeff_X_pow,coeff_X,coeff_one] at e
    have ne91_97 : s91 ≠ s97 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 1) h
      norm_num [s91,s97,coeff_X_pow,coeff_X,coeff_one] at e
    have ne91_103 : s91 ≠ s103 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 2) h
      norm_num [s91,s103,coeff_X_pow,coeff_X,coeff_one] at e
    have ne97_103 : s97 ≠ s103 := by
      intro h; have e := congrArg (fun f : R ↦ f.coeff 1) h
      norm_num [s97,s103,coeff_X_pow,coeff_X,coeff_one] at e
    simp_all [Set.ncard_insert_of_notMem]
  · dsimp only; norm_num [List.range_succ,coeff_X_pow,coeff_X,coeff_one]; decide
  · intro K _ _ h u v hu hv; apply liftCount _ u v hu hv; rw [Nat.card_units,h]
  · intro L K _ _ _ _ _ h x; constructor <;> intro z <;>
      rw [FiniteField.algebraMap_norm_eq_pow,h,z]

end MetaMathlibExt
