/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # The twisted unit order at the cube root of two -/

namespace MetaMathlibExt
open Polynomial Ideal
private noncomputable abbrev f : ℤ[X] :=
  X ^ 6 + 3 * X ^ 5 - 5 * X ^ 3 + 3 * X + 1

private abbrev O :=
  AdjoinRoot f

private noncomputable abbrev ε :=
  AdjoinRoot.root f

private lemma mon : f.Monic := by dsimp [f]; monicity!

private lemma deg : f.natDegree = 6 := by dsimp [f]; compute_degree!

private noncomputable def basis : Module.Basis (Fin 6) ℤ O :=
  (AdjoinRoot.powerBasis' mon).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim mon).trans deg))

private lemma basisP (i : Fin 6) : basis i = ε ^ (i : ℕ) := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen];
  rfl

private abbrev vec :=
  Fin 6 → ℤ

private noncomputable abbrev val (v : vec) :=
  basis.equivFun.symm v

private lemma coord (v : vec) : val v = ∑ i : Fin 6, (v i : O) * ε ^ (i : ℕ) := by
  simp only [val, Module.Basis.equivFun_symm_apply, basisP, zsmul_eq_mul]

private lemma rel : ε ^ 6 + 3 * ε ^ 5 - 5 * ε ^ 3 + 3 * ε + 1 = 0 := by
  have H : aeval ε f = 0 := (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self;
  simpa only [f, map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, aeval_X] using H

private noncomputable abbrev t : O :=
  -5 * 1 - 5 * ε + 10 * ε ^ 2 + 3 * ε ^ 3 - 5 * ε ^ 4 - 2 * ε ^ 5

private noncomputable abbrev w : O :=
  3 * 1 + 4 * ε - 8 * ε ^ 2 - 2 * ε ^ 3 + 5 * ε ^ 4 + 2 * ε ^ 5

private noncomputable abbrev z :=
  w * ε

private noncomputable abbrev S :=
  Algebra.adjoin ℤ ({ z } : Set O)

private noncomputable abbrev Cid :=
  span ({2 * t} : Set O)

private lemma zee : z = -2 * 1 - 3 * ε + 4 * ε ^ 2 + 2 * ε ^ 3 - 2 * ε ^ 4 - ε ^ 5 := by
  dsimp only [z, w]; linear_combination ((2) * ε ^ 0) * rel

private lemma z0 : z ^ 0 = 1 := by dsimp only [z, w]; linear_combination (0) * rel

private lemma z1 : z ^ 1 = -2 * 1 - 3 * ε + 4 * ε ^ 2 + 2 * ε ^ 3 - 2 * ε ^ 4 - ε ^ 5 := by
  rw [zee]; linear_combination (0) * rel

private lemma z2 : z ^ 2 = -1 - ε + 2 * ε ^ 2 + ε ^ 3 - 2 * ε ^ 4 - ε ^ 5 := by
  rw [zee];
  linear_combination
    ((5) * ε ^ 0 + (-2) * ε ^ 1 + (-3) * ε ^ 2 + (1) * ε ^ 3 + (1) * ε ^ 4) * rel

private lemma z3 : z ^ 3 = ε ^ 3 := by
  rw [zee];
  linear_combination
    ((-8) * ε ^ 0 + (-12) * ε ^ 1 + (30) * ε ^ 2 + (10) * ε ^ 3 + (-30) * ε ^ 4 +
                (-6) * ε ^ 5 +
              (14) * ε ^ 6 +
            (3) * ε ^ 7 +
          (-3) * ε ^ 8 +
        (-1) * ε ^ 9) *
      rel

private lemma z4 : z ^ 4 = 1 + 2 * ε - 2 * ε ^ 2 - 4 * ε ^ 3 + 2 * ε ^ 4 + 2 * ε ^ 5 := by
  rw [zee];
  linear_combination
    ((15) * ε ^ 0 + (49) * ε ^ 1 + (-57) * ε ^ 2 + (-174) * ε ^ 3 + (142) * ε ^ 4 +
                          (234) * ε ^ 5 +
                        (-158) * ε ^ 6 +
                      (-182) * ε ^ 7 +
                    (91) * ε ^ 8 +
                  (93) * ε ^ 9 +
                (-25) * ε ^ 10 +
              (-30) * ε ^ 11 +
            (1) * ε ^ 12 +
          (5) * ε ^ 13 +
        (1) * ε ^ 14) *
      rel

private lemma z5 : z ^ 5 = 2 * 1 + 5 * ε - 2 * ε ^ 2 - 8 * ε ^ 3 + 4 * ε ^ 4 + 3 * ε ^ 5 := by
  rw [zee];
  linear_combination
    ((-34) * ε ^ 0 + (-143) * ε ^ 1 + (31) * ε ^ 2 + (745) * ε ^ 3 + (76) * ε ^ 4 +
                                    (-1817) * ε ^ 5 +
                                  (-101) * ε ^ 6 +
                                (2463) * ε ^ 7 +
                              (90) * ε ^ 8 +
                            (-2113) * ε ^ 9 +
                          (-147) * ε ^ 10 +
                        (1211) * ε ^ 11 +
                      (174) * ε ^ 12 +
                    (-460) * ε ^ 13 +
                  (-116) * ε ^ 14 +
                (104) * ε ^ 15 +
              (42) * ε ^ 16 +
            (-9) * ε ^ 17 +
          (-7) * ε ^ 18 +
        (-1) * ε ^ 19) *
      rel

private lemma expansion (v : vec) :
    val v =
      (v 0 : O) * ε ^ 0 + (v 1 : O) * ε ^ 1 + (v 2 : O) * ε ^ 2 + (v 3 : O) * ε ^ 3 +
          (v 4 : O) * ε ^ 4 +
        (v 5 : O) * ε ^ 5 :=
  by rw [coord, Fin.sum_univ_six]; rfl

private def rows (x : vec) : vec :=
  ![(x 0) - 2 * (x 1) - (x 2) + (x 4) + 2 * (x 5), -3 * (x 1) - (x 2) + 2 * (x 4) + 5 * (x 5),
    4 * (x 1) + 2 * (x 2) - 2 * (x 4) - 2 * (x 5),
    2 * (x 1) + (x 2) + (x 3) - 4 * (x 4) - 8 * (x 5),
    -2 * (x 1) - 2 * (x 2) + 2 * (x 4) + 4 * (x 5), -(x 1) - (x 2) + 2 * (x 4) + 3 * (x 5)]

private lemma evalRows (v : vec) : val (rows v) = ∑ i : Fin 6, (v i : O) * z ^ (i : ℕ) := by
  rw [expansion, Fin.sum_univ_six];
  change
    _ =
      (v 0 : O) * z ^ 0 + (v 1 : O) * z ^ 1 + (v 2 : O) * z ^ 2 + (v 3 : O) * z ^ 3 +
          (v 4 : O) * z ^ 4 +
        (v 5 : O) * z ^ 5;
  rw [z0, z1, z2, z3, z4, z5]; simp [rows]; ring

private def times (x : vec) : vec :=
  ![-10 * (x 0) + 4 * (x 1) - 2 * (x 2), -10 * (x 0) + 2 * (x 1) - 2 * (x 2) - 2 * (x 3),
    20 * (x 0) - 10 * (x 1) + 2 * (x 2) - 2 * (x 3) - 2 * (x 4),
    6 * (x 0) + 2 * (x 3) - 2 * (x 4) - 2 * (x 5),
    -10 * (x 0) + 6 * (x 1) + 2 * (x 4) - 2 * (x 5), -4 * (x 0) + 2 * (x 1) + 2 * (x 5)]

private lemma evaltimes (v : vec) : (2 * t) * val v = val (times v) := by
  simp only [expansion, times, t]; simp;
  linear_combination
    ((v 0 : O) * (0) + (v 1 : O) * ((-4) * ε ^ 0) + (v 2 : O) * ((2) * ε ^ 0 + (-4) * ε ^ 1) +
            (v 3 : O) * ((2) * ε ^ 1 + (-4) * ε ^ 2) +
          (v 4 : O) * ((2) * ε ^ 2 + (-4) * ε ^ 3) +
        (v 5 : O) * ((2) * ε ^ 3 + (-4) * ε ^ 4)) *
      rel

private def shift0 (x : vec) : vec :=
  ![(x 0), (x 1), (x 2), (x 3), (x 4), (x 5)]

private lemma evalshift0 (v : vec) : (ε ^ 0) * val v = val (shift0 v) := by simp [shift0]; rfl

private def shift1 (x : vec) : vec :=
  ![-(x 5), (x 0) - 3 * (x 5), (x 1), (x 2) + 5 * (x 5), (x 3), (x 4) - 3 * (x 5)]

private lemma evalshift1 (v : vec) : (ε ^ 1) * val v = val (shift1 v) := by
  simp only [expansion, shift1]; simp;
  linear_combination
    ((v 0 : O) * (0) + (v 1 : O) * (0) + (v 2 : O) * (0) + (v 3 : O) * (0) + (v 4 : O) * (0) +
        (v 5 : O) * ((1) * ε ^ 0)) *
      rel

private def shift2 (x : vec) : vec :=
  ![-(x 4) + 3 * (x 5), -3 * (x 4) + 8 * (x 5), (x 0) - 3 * (x 5),
    (x 1) + 5 * (x 4) - 15 * (x 5), (x 2) + 5 * (x 5), (x 3) - 3 * (x 4) + 9 * (x 5)]

private lemma evalshift2 (v : vec) : (ε ^ 2) * val v = val (shift2 v) := by
  simp only [expansion, shift2]; simp;
  linear_combination
    ((v 0 : O) * (0) + (v 1 : O) * (0) + (v 2 : O) * (0) + (v 3 : O) * (0) +
          (v 4 : O) * ((1) * ε ^ 0) +
        (v 5 : O) * ((-3) * ε ^ 0 + (1) * ε ^ 1)) *
      rel

private def shift3 (x : vec) : vec :=
  ![-(x 3) + 3 * (x 4) - 9 * (x 5), -3 * (x 3) + 8 * (x 4) - 24 * (x 5),
    -3 * (x 4) + 8 * (x 5), (x 0) + 5 * (x 3) - 15 * (x 4) + 42 * (x 5),
    (x 1) + 5 * (x 4) - 15 * (x 5), (x 2) - 3 * (x 3) + 9 * (x 4) - 22 * (x 5)]

private lemma evalshift3 (v : vec) : (ε ^ 3) * val v = val (shift3 v) := by
  simp only [expansion, shift3]; simp;
  linear_combination
    ((v 0 : O) * (0) + (v 1 : O) * (0) + (v 2 : O) * (0) + (v 3 : O) * ((1) * ε ^ 0) +
          (v 4 : O) * ((-3) * ε ^ 0 + (1) * ε ^ 1) +
        (v 5 : O) * ((9) * ε ^ 0 + (-3) * ε ^ 1 + (1) * ε ^ 2)) *
      rel

private def shift4 (x : vec) : vec :=
  ![-(x 2) + 3 * (x 3) - 9 * (x 4) + 22 * (x 5),
    -3 * (x 2) + 8 * (x 3) - 24 * (x 4) + 57 * (x 5), -3 * (x 3) + 8 * (x 4) - 24 * (x 5),
    5 * (x 2) - 15 * (x 3) + 42 * (x 4) - 102 * (x 5),
    (x 0) + 5 * (x 3) - 15 * (x 4) + 42 * (x 5),
    (x 1) - 3 * (x 2) + 9 * (x 3) - 22 * (x 4) + 51 * (x 5)]

private lemma evalshift4 (v : vec) : (ε ^ 4) * val v = val (shift4 v) := by
  simp only [expansion, shift4]; simp;
  linear_combination
    ((v 0 : O) * (0) + (v 1 : O) * (0) + (v 2 : O) * ((1) * ε ^ 0) +
            (v 3 : O) * ((-3) * ε ^ 0 + (1) * ε ^ 1) +
          (v 4 : O) * ((9) * ε ^ 0 + (-3) * ε ^ 1 + (1) * ε ^ 2) +
        (v 5 : O) * ((-22) * ε ^ 0 + (9) * ε ^ 1 + (-3) * ε ^ 2 + (1) * ε ^ 3)) *
      rel

private def shift5 (x : vec) : vec :=
  ![-(x 1) + 3 * (x 2) - 9 * (x 3) + 22 * (x 4) - 51 * (x 5),
    -3 * (x 1) + 8 * (x 2) - 24 * (x 3) + 57 * (x 4) - 131 * (x 5),
    -3 * (x 2) + 8 * (x 3) - 24 * (x 4) + 57 * (x 5),
    5 * (x 1) - 15 * (x 2) + 42 * (x 3) - 102 * (x 4) + 231 * (x 5),
    5 * (x 2) - 15 * (x 3) + 42 * (x 4) - 102 * (x 5),
    (x 0) - 3 * (x 1) + 9 * (x 2) - 22 * (x 3) + 51 * (x 4) - 111 * (x 5)]

private lemma evalshift5 (v : vec) : (ε ^ 5) * val v = val (shift5 v) := by
  simp only [expansion, shift5]; simp;
  linear_combination
    ((v 0 : O) * (0) + (v 1 : O) * ((1) * ε ^ 0) + (v 2 : O) * ((-3) * ε ^ 0 + (1) * ε ^ 1) +
            (v 3 : O) * ((9) * ε ^ 0 + (-3) * ε ^ 1 + (1) * ε ^ 2) +
          (v 4 : O) * ((-22) * ε ^ 0 + (9) * ε ^ 1 + (-3) * ε ^ 2 + (1) * ε ^ 3) +
        (v 5 : O) *
          ((51) * ε ^ 0 + (-22) * ε ^ 1 + (9) * ε ^ 2 + (-3) * ε ^ 3 + (1) * ε ^ 4)) *
      rel

private lemma memS (v : vec) : val v ∈ S ↔ ∃ c, rows c = v := by
  let g : ℤ[X] := X ^ 6 + 3 * X ^ 4 + 4 * X ^ 3 + 3 * X ^ 2 + 1
  have G : g.Monic := by dsimp [g]; monicity!
  have H : aeval z g = 0 := by
    simp only [g, map_add, map_mul, map_pow, map_ofNat, aeval_X, map_one]; rw [zee];
    linear_combination
      ((93) * ε ^ 0 + (477) * ε ^ 1 + (180) * ε ^ 2 + (-2703) * ε ^ 3 + (-2175) * ε ^ 4 +
                                                (7446) * ε ^ 5 +
                                              (7110) * ε ^ 6 +
                                            (-13794) * ε ^ 7 +
                                          (-12243) * ε ^ 8 +
                                        (17439) * ε ^ 9 +
                                      (13863) * ε ^ 10 +
                                    (-15168) * ε ^ 11 +
                                  (-11435) * ε ^ 12 +
                                (9099) * ε ^ 13 +
                              (7140) * ε ^ 14 +
                            (-3627) * ε ^ 15 +
                          (-3339) * ε ^ 16 +
                        (822) * ε ^ 17 +
                      (1109) * ε ^ 18 +
                    (-21) * ε ^ 19 +
                  (-231) * ε ^ 20 +
                (-42) * ε ^ 21 +
              (21) * ε ^ 22 +
            (9) * ε ^ 23 +
          (1) * ε ^ 24) *
        rel
  have L :
    (Finset.image (z ^ ·) (Finset.range g.natDegree) : Set O) =
      Set.range (fun i : Fin 6 ↦ z ^ (i : ℕ)) := by
    have D : g.natDegree = 6 := by dsimp [g]; compute_degree!
    ext x; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_range, D];
    exact ⟨fun ⟨i, I, T⟩ ↦ ⟨⟨i, I⟩, T⟩, fun ⟨i, T⟩ ↦ ⟨i.val, i.isLt, T⟩⟩
  change val v ∈ (Algebra.adjoin ℤ ({ z } : Set O)).toSubmodule ↔ _;
  rw [← Submodule.span_range_natDegree_eq_adjoin G H, L,
    Submodule.mem_span_range_iff_exists_fun];
  simp only [zsmul_eq_mul, ← evalRows, basis.equivFun.symm.injective.eq_iff]

private lemma memC (v : vec) : val v ∈ Cid ↔ ∃ c, times c = v := by
  rw [Ideal.mem_span_singleton]; constructor
  · rintro ⟨x, X⟩; obtain ⟨c, rfl⟩ := basis.equivFun.symm.surjective x;
    exact ⟨c, basis.equivFun.symm.injective ((evaltimes c).symm.trans X.symm)⟩
  · rintro ⟨c, rfl⟩; exact ⟨val c, (evaltimes c).symm⟩

private abbrev rowsT :=
  ZMod 2 × ZMod 2 × ZMod 4

private def rowsD (x : vec) :=
  2 ∣ ((x 2) - 2 * (x 3)) ∧ 2 ∣ ((x 4) - 2 * (x 5)) ∧ 4 ∣ ((x 1) + (x 2) + (x 4) - (x 5))

private lemma rowsI (x : vec) : (∃ c, rows c = x) ↔ rowsD x := by
  constructor
  · rintro ⟨c, rfl⟩; dsimp [rowsD, rows]; omega
  · rintro ⟨⟨h3, H3⟩, ⟨h4, H4⟩, ⟨h5, H5⟩⟩;
    use
      ![((x 0)) - 2 * ((x 5)) + ((x 3) + 2 * (x 5)) + h3 - h5,
        -((x 5)) + ((x 3) + 2 * (x 5)) + h3 + h4 - h5,
        -((x 3) + 2 * (x 5)) - h3 - 3 * h4 + 2 * h5, -h3 - 3 * h4 + 4 * h5, -h4 - h5, h5];
    ext i; fin_cases i <;> dsimp [rows] <;> omega

private def rowsQ : vec →+ rowsT
    where
  toFun
    x :=
    ⟨Int.cast ((x 2) - 2 * (x 3)), Int.cast ((x 4) - 2 * (x 5)),
      Int.cast ((x 1) + (x 2) + (x 4) - (x 5))⟩
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

private lemma rowsKer (x : vec) : rowsQ x = 0 ↔ rowsD x := by
  change _ = ((0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 4)) ↔ _
  simp only [rowsQ, rowsD, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]

private lemma rowsSurj : Function.Surjective rowsQ := by
  intro y;
  let v : vec :=
    ![0, 3 * 0 - 2 * 0 - ((y.1).val : ℤ) - ((y.2.1).val : ℤ) + ((y.2.2).val : ℤ),
      -4 * 0 + 2 * 0 + ((y.1).val : ℤ), -2 * 0 + 0, 2 * 0 + ((y.2.1).val : ℤ), 0];
  use v
  have H0 : (v 2) - 2 * (v 3) = (y.1.val : ℤ) := by dsimp [v]; ring
  have H1 : (v 4) - 2 * (v 5) = (y.2.1.val : ℤ) := by dsimp [v]; ring
  have H2 : (v 1) + (v 2) + (v 4) - (v 5) = (y.2.2.val : ℤ) := by dsimp [v]; ring
  dsimp only [rowsQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [H2, H1, H0]; simp

private abbrev timesT :=
  ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4

private def timesD (x : vec) :=
  2 ∣ ((x 1)) ∧
    2 ∣ ((x 0) - 2 * (x 1)) ∧
      2 ∣ ((x 3)) ∧
        2 ∣ (4 * (x 0) - 3 * (x 1) + (x 2) - 2 * (x 3)) ∧
          4 ∣ (13 * (x 0) - 9 * (x 1) + 4 * (x 2) - 5 * (x 3) + (x 4)) ∧
            4 ∣ (3 * (x 0) - 2 * (x 1) + (x 2) - (x 3) + (x 5))

private lemma timesI (x : vec) : (∃ c, times c = x) ↔ timesD x := by
  constructor
  · rintro ⟨c, rfl⟩; dsimp [timesD, times]; omega
  · rintro ⟨⟨h0, H0⟩, ⟨h1, H1⟩, ⟨h2, H2⟩, ⟨h3, H3⟩, ⟨h4, H4⟩, ⟨h5, H5⟩⟩;
    use
      ![-h3 + h4, h0 + h1 - h2 - 3 * h3 + 2 * h4 + h5, h1 - 2 * h2 - h3 - h4 + 2 * h5,
        h2 + 3 * h3 - 2 * h4 - h5, h4 - 2 * h5, h5];
    ext i; fin_cases i <;> dsimp [times] <;> omega

private def timesQ : vec →+ timesT
    where
  toFun
    x :=
    ⟨Int.cast ((x 1)), Int.cast ((x 0) - 2 * (x 1)), Int.cast ((x 3)),
      Int.cast (4 * (x 0) - 3 * (x 1) + (x 2) - 2 * (x 3)),
      Int.cast (13 * (x 0) - 9 * (x 1) + 4 * (x 2) - 5 * (x 3) + (x 4)),
      Int.cast (3 * (x 0) - 2 * (x 1) + (x 2) - (x 3) + (x 5))⟩
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

private lemma timesKer (x : vec) : timesQ x = 0 ↔ timesD x := by
  change
    _ = ((0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 4), (0 : ZMod 4)) ↔
      _
  simp only [timesQ, timesD, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]

private lemma timesSurj : Function.Surjective timesQ := by
  intro y;
  let v : vec :=
    ![2 * ((y.1).val : ℤ) + ((y.2.1).val : ℤ), ((y.1).val : ℤ),
      -5 * ((y.1).val : ℤ) - 4 * ((y.2.1).val : ℤ) + 2 * ((y.2.2.1).val : ℤ) +
        ((y.2.2.2.1).val : ℤ),
      ((y.2.2.1).val : ℤ),
      3 * ((y.1).val : ℤ) + 3 * ((y.2.1).val : ℤ) - 3 * ((y.2.2.1).val : ℤ) -
          4 * ((y.2.2.2.1).val : ℤ) +
        ((y.2.2.2.2.1).val : ℤ),
      ((y.1).val : ℤ) + ((y.2.1).val : ℤ) - ((y.2.2.1).val : ℤ) - ((y.2.2.2.1).val : ℤ) +
        ((y.2.2.2.2.2).val : ℤ)];
  use v
  have H0 : (v 1) = (y.1.val : ℤ) := by dsimp [v]
  have H1 : (v 0) - 2 * (v 1) = (y.2.1.val : ℤ) := by dsimp [v]; ring
  have H2 : (v 3) = (y.2.2.1.val : ℤ) := by dsimp [v]
  have H3 : 4 * (v 0) - 3 * (v 1) + (v 2) - 2 * (v 3) = (y.2.2.2.1.val : ℤ) := by
    dsimp [v]; ring
  have H4 : 13 * (v 0) - 9 * (v 1) + 4 * (v 2) - 5 * (v 3) + (v 4) = (y.2.2.2.2.1.val : ℤ) :=
    by dsimp [v]; ring
  have H5 : 3 * (v 0) - 2 * (v 1) + (v 2) - (v 3) + (v 5) = (y.2.2.2.2.2.val : ℤ) := by
    dsimp [v]; ring
  dsimp only [timesQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [H5, H4, H3, H2, H1, H0]; simp

set_option maxHeartbeats 1200000 in
-- Six multiplication tests impose eighteen simultaneous integral congruences.
private lemma conductor (x : vec) : (∀ y : O, val x * y ∈ S) ↔ val x ∈ Cid := by
  rw [memC, timesI]; constructor
  · intro H; have H0 := H (ε ^ 0); rw [mul_comm, evalshift0, memS, rowsI] at H0;
    have H1 := H (ε ^ 1); rw [mul_comm, evalshift1, memS, rowsI] at H1; have H2 := H (ε ^ 2);
    rw [mul_comm, evalshift2, memS, rowsI] at H2; have H3 := H (ε ^ 3);
    rw [mul_comm, evalshift3, memS, rowsI] at H3; have H4 := H (ε ^ 4);
    rw [mul_comm, evalshift4, memS, rowsI] at H4; have H5 := H (ε ^ 5);
    rw [mul_comm, evalshift5, memS, rowsI] at H5;
    dsimp [timesD, rowsD, shift0, shift1, shift2, shift3, shift4, shift5] at *; omega
  · intro H y; obtain ⟨a, A⟩ := Ideal.mem_span_singleton.mp ((memC x).mpr ((timesI x).mpr H));
    obtain ⟨u, U⟩ := basis.equivFun.symm.surjective (a * y);
    rw [A, mul_assoc, ← U, evaltimes, memS, rowsI]; dsimp [rowsD, times]; omega

private lemma eqv (B : AddSubgroup O) {T : Type*} [AddCommGroup T] (q : vec →+ T)
    (H : Function.Surjective q) (M : ∀ v : vec, val v ∈ B ↔ q v = 0) :
    Nonempty ((O ⧸ B) ≃+ T) := by
  let π := q.comp basis.equivFun.toAddEquiv.toAddMonoidHom;
  have E : B = π.ker := by
    ext x; obtain ⟨v, rfl⟩ := basis.equivFun.symm.surjective x;
    change val v ∈ B ↔ q (basis.equivFun (val v)) = 0; rw [LinearEquiv.apply_symm_apply];
    exact M v
  rw [E];
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective π (H.comp basis.equivFun.surjective)⟩

private lemma rad : t ^ 3 = 2 := by
  dsimp only [t, w];
  linear_combination
    ((-127) * ε ^ 0 + (6) * ε ^ 1 + (357) * ε ^ 2 + (-106) * ε ^ 3 + (-327) * ε ^ 4 +
                (72) * ε ^ 5 +
              (153) * ε ^ 6 +
            (-6) * ε ^ 7 +
          (-36) * ε ^ 8 +
        (-8) * ε ^ 9) *
      rel

private lemma unity : w ^ 2 + w + 1 = 0 := by
  dsimp only [t, w];
  linear_combination
    ((13) * ε ^ 0 + (-11) * ε ^ 1 + (-7) * ε ^ 2 + (8) * ε ^ 3 + (4) * ε ^ 4) * rel

private lemma sourceEq : ε * (1 + t) = w - (1 + t + t ^ 2) := by
  dsimp only [t, w];
  linear_combination
    ((18) * ε ^ 0 + (-17) * ε ^ 1 + (-11) * ε ^ 2 + (8) * ε ^ 3 + (4) * ε ^ 4) * rel

private lemma result :
    Nonempty ((O ⧸ S.toSubring.toAddSubgroup) ≃+ rowsT) ∧
      Cid.toAddSubgroup.index = 256 ∧
        Cid.toAddSubgroup.relIndex S.toSubring.toAddSubgroup = 16 := by
  have A :=
    eqv S.toSubring.toAddSubgroup rowsQ rowsSurj
      (fun x ↦ (memS x).trans ((rowsI x).trans (rowsKer x).symm))
  have C :=
    eqv Cid.toAddSubgroup timesQ timesSurj
      (fun x ↦ (memC x).trans ((timesI x).trans (timesKer x).symm))
  have I : Cid.toAddSubgroup.index = 256 := by
    rw [AddSubgroup.index_eq_card, Nat.card_congr C.some.toEquiv];
    simp [timesT]
  have J : S.toSubring.toAddSubgroup.index = 16 := by
    rw [AddSubgroup.index_eq_card, Nat.card_congr A.some.toEquiv]; simp [rowsT]
  have le : Cid.toAddSubgroup ≤ S.toSubring.toAddSubgroup := by
    intro x X;
    obtain ⟨v, rfl⟩ := basis.equivFun.symm.surjective x; have := (conductor v).mpr X 1;
    simpa using this
  have W := AddSubgroup.relIndex_mul_index le; rw [I, J] at W; exact ⟨A, I, by omega⟩

/-- **The conductor of a twisted unit order in the splitting field of the cube root of two.**

In the full integer ring $O$ of the splitting field of $X^3-2$, let $t^3=2$ and take a
primitive cube root $w$ of unity. Use the integral power basis generated by the unit
$e=(w-(1+t+t^2))/(1+t)$. For $A=\mathbb Z[we]$ the additive quotient $O/A$ has invariant
factors $2,2,4$. The conductor is $(t)^4=2tO$, of index 256 in $O$ and 16 in $A$.

Source: Keith Conrad, [The Splitting Field of X³−2 over ℚ](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Qw2.pdf#page=14),
pp. 14–15, Theorem 9. The integral sextic presentation is taken from Conrad. The quotient and
conductor calculations in that presentation are derived here. -/
public theorem twisted_cube_root_two_unit_order :
    let f : ℤ[X] := X ^ 6 + 3 * X ^ 5 - 5 * X ^ 3 + 3 * X + 1;
    let R := AdjoinRoot f;
    let e := AdjoinRoot.root f
    let t := -5 * 1 - 5 * e + 10 * e ^ 2 + 3 * e ^ 3 - 5 * e ^ 4 - 2 * e ^ 5;
    let w := 3 * 1 + 4 * e - 8 * e ^ 2 - 2 * e ^ 3 + 5 * e ^ 4 + 2 * e ^ 5;
    let A := Algebra.adjoin ℤ ({w * e} : Set R);
    let C := Ideal.span ({2 * t} : Set R)
    t ^ 3 = 2 ∧
      w ^ 2 + w + 1 = 0 ∧
        e * (1 + t) = w - (1 + t + t ^ 2) ∧
          (Ideal.span { t }) ^ 4 = C ∧
            Nonempty ((R ⧸ A.toSubring.toAddSubgroup) ≃+ (ZMod 2 × ZMod 2 × ZMod 4)) ∧
              (∀ x : R, (∀ y : R, x * y ∈ A) ↔ x ∈ C) ∧
                C.toAddSubgroup.index = 256 ∧
                  C.toAddSubgroup.relIndex A.toSubring.toAddSubgroup = 16 := by
  refine ⟨rad, unity, sourceEq, ?_, result.1, ?_, result.2⟩
  · change (Ideal.span { t }) ^ 4 = Cid; rw [Ideal.span_singleton_pow, pow_succ, rad]
  · intro x; obtain ⟨v, rfl⟩ := basis.equivFun.symm.surjective x; exact conductor v

end MetaMathlibExt
