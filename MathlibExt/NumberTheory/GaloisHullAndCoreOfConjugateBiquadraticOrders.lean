/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic

/-! # The extremal invariant orders of a biquadratic quartic -/

namespace MetaMathlibExt
namespace BiquadraticOrderHull
open Polynomial Module IntermediateField NumberField IsCyclotomicExtension
private abbrev L :=
  CyclotomicField 24 ℚ

private instance c24 : IsCyclotomicExtension { 24 } ℚ L := by
  let _ : NeZero ((24 : ℕ) : ℚ) := ⟨by norm_num⟩;
  exact CyclotomicField.isCyclotomicExtension 24 ℚ

private noncomputable abbrev η :=
  zeta 24 ℚ L

private lemma prim : IsPrimitiveRoot η 24 :=
  zeta_spec 24 ℚ L

private noncomputable abbrev O :=
  𝓞 L

private noncomputable abbrev z : O :=
  prim.toInteger

private lemma zo : IsPrimitiveRoot z 24 :=
  prim.of_map_of_injective (f := (algebraMap O L)) Subtype.val_injective

private lemma rel : 1 - z ^ 4 + z ^ 8 = 0 := by
  have h12 : z ^ 12 ≠ 1 := fun h ↦ (by decide : ¬24 ∣ 12) (zo.dvd_of_pow_eq_one _ h)
  have e := zo.pow_eq_one; have t : (z ^ 12 - 1) * (z ^ 12 + 1) = 0 := by linear_combination e
  have h := (mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr h12)
  have n : z ^ 4 + 1 ≠ 0 := by
    intro H
    have B : z ^ 8 = 1 := by linear_combination (z ^ 4 - 1) * H
    exact (by decide : ¬24 ∣ 8) (zo.dvd_of_pow_eq_one _ B)
  exact
    (mul_eq_zero.mp
          (show (z ^ 4 + 1) * (1 - z ^ 4 + z ^ 8) = 0 from by
            linear_combination h)).resolve_left
      n

private noncomputable abbrev u : O :=
  z ^ 3 + z ^ 21

private noncomputable abbrev w : O :=
  z ^ 8

private noncomputable abbrev K :=
  IntermediateField.adjoin ℚ ({(u : L), (w : L)} : Set L)

private noncomputable abbrev basis :=
  prim.integralPowerBasis.basis.reindex
    (finCongr (prim.integralPowerBasis_dim.trans (by decide +kernel : Nat.totient 24 = 8)))

private lemma basisP (i : Fin 8) : basis i = z ^ i.val := by
  rw [basis, Basis.reindex_apply, PowerBasis.basis_eq_pow, prim.integralPowerBasis_gen]; rfl

private noncomputable abbrev ev8 (a : Fin 8 → ℤ) :=
  basis.equivFun.symm a

private lemma ev8_apply (a : Fin 8 → ℤ) :
    ev8 a =
      (a 0 : O) * z ^ 0 + (a 1 : O) * z ^ 1 + (a 2 : O) * z ^ 2 + (a 3 : O) * z ^ 3 +
              (a 4 : O) * z ^ 4 +
            (a 5 : O) * z ^ 5 +
          (a 6 : O) * z ^ 6 +
        (a 7 : O) * z ^ 7 :=
  by
  simp only [ev8, Basis.equivFun_symm_apply, basisP, Fin.sum_univ_succ, zsmul_eq_mul];
  simp [add_assoc]

private noncomputable abbrev ev (a : Fin 4 → ℤ) : O :=
  (a 0 : O) + (a 1 : O) * u + (a 2 : O) * w + (a 3 : O) * u * w

private lemma uval : u = z + z ^ 3 - z ^ 5 := by
  dsimp only [u];
  linear_combination (-z + z ^ 9 + z ^ 13) * rel

private lemma wval : w = -1 + z ^ 4 := by dsimp only [w]; linear_combination (1) * rel

private lemma usq : u ^ 2 = 2 := by rw [uval]; linear_combination (-2 + z ^ 2) * rel

private lemma wsq : w ^ 2 + w + 1 = 0 := by rw [wval]; linear_combination (1) * rel

private lemma ev_coords (a : Fin 4 → ℤ) :
    ev a = ev8 ![a 0 - a 2, a 1, 0, a 1 - a 3, a 2, a 3 - a 1, 0, a 3] := by
  rw [ev8_apply];
  simp [ev, uval, wval]; linear_combination -(a 3 : O) * z * rel

private lemma ev_inj : Function.Injective ev := by
  intro a b H; rw [ev_coords, ev_coords] at H; have E := basis.equivFun.symm.injective H;
  have V (i : Fin 8) := congrFun E i
  funext i;
  fin_cases i <;>
    first
    | exact V 1
    | exact V 4
    | exact V 7
    | have h := V 0; have j := V 4; change a 0 - a 2 = b 0 - b 2 at h; change a 2 = b 2 at j;
      change a 0 = b 0; omega

private noncomputable abbrev τ (a : ℕ) (A : a.Coprime 24) : L ≃ₐ[ℚ] L :=
  (autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 24))).symm
    (ZMod.unitOfCoprime a A)

private noncomputable abbrev σ (a : ℕ) (A : a.Coprime 24) : O →+* O :=
  RingOfIntegers.mapRingHom (τ a A).toRingHom

private lemma sz (a : ℕ) (A : a.Coprime 24) (B : a < 24) : σ a A z = z ^ a := by
  apply Subtype.ext; change τ a A η = η ^ a; rw [τ, autEquivPow_symm_apply_zeta]; congr 1;
  exact (ZMod.val_natCast 24 a).trans (Nat.mod_eq_of_lt B)

private lemma u5 : σ 5 (by decide) u = -u := by
  rw [uval];
  simp only [map_pow, map_add, map_sub, sz 5 (by decide) (by decide),
    ← pow_mul];
  linear_combination (z + z ^ 3 + z ^ 5 + z ^ 7 - z ^ 13 - z ^ 17) * rel

private lemma w5 : σ 5 (by decide) w = -1 - w := by
  rw [wval];
  simp only [map_pow, map_add, map_neg, map_one, sz 5 (by decide) (by decide),
    ← pow_mul];
  linear_combination (-1 + z ^ 8 + z ^ 12) * rel

private lemma u7 : σ 7 (by decide) u = u := by
  rw [uval];
  simp only [map_pow, map_add, map_sub, sz 7 (by decide) (by decide),
    ← pow_mul];
  linear_combination (-z - z ^ 3 + z ^ 9 + z ^ 11 + z ^ 13 + z ^ 15 - z ^ 23 - z ^ 27) * rel

private lemma w7 : σ 7 (by decide) w = w := by
  rw [wval];
  simp only [map_pow, map_add, map_neg, map_one, sz 7 (by decide) (by decide),
    ← pow_mul];
  linear_combination (-z ^ 4 - z ^ 8 + z ^ 16 + z ^ 20) * rel

private lemma u13 : σ 13 (by decide) u = -u := by
  rw [uval];
  simp only [map_pow, map_add, map_sub, sz 13 (by decide) (by decide),
    ← pow_mul];
  linear_combination
    (z + z ^ 3 + z ^ 7 - z ^ 9 - z ^ 15 + z ^ 17 - z ^ 19 + z ^ 21 + z ^ 27 - z ^ 29 +
                  z ^ 31 -
                z ^ 33 +
              z ^ 41 +
            z ^ 45 -
          z ^ 53 -
        z ^ 57) *
      rel

private lemma w13 : σ 13 (by decide) w = w := by
  rw [wval];
  simp only [map_pow, map_add, map_neg, map_one, sz 13 (by decide) (by decide),
    ← pow_mul];
  linear_combination
    (-z ^ 4 - z ^ 8 + z ^ 16 + z ^ 20 - z ^ 28 - z ^ 32 + z ^ 40 + z ^ 44) * rel

private lemma u23 : σ 23 (by decide) u = u := by
  rw [uval];
  simp only [map_pow, map_add, map_sub, sz 23 (by decide) (by decide),
    ← pow_mul];
  linear_combination
    (-z - z ^ 3 - z ^ 7 + z ^ 9 + z ^ 13 + z ^ 15 + z ^ 19 - z ^ 21 + z ^ 23 - z ^ 25 -
                                              z ^ 31 +
                                            z ^ 33 -
                                          z ^ 35 +
                                        z ^ 37 +
                                      z ^ 43 -
                                    z ^ 45 +
                                  z ^ 47 -
                                z ^ 49 -
                              z ^ 55 +
                            z ^ 57 -
                          z ^ 59 +
                        z ^ 61 +
                      z ^ 67 +
                    z ^ 71 -
                  z ^ 79 -
                z ^ 83 +
              z ^ 91 +
            z ^ 95 -
          z ^ 103 -
        z ^ 107) *
      rel

private lemma w23 : σ 23 (by decide) w = -1 - w := by
  rw [wval];
  simp only [map_pow, map_add, map_neg, map_one, sz 23 (by decide) (by decide),
    ← pow_mul];
  linear_combination
    (-1 + z ^ 8 + z ^ 12 - z ^ 20 - z ^ 24 + z ^ 32 + z ^ 36 - z ^ 44 - z ^ 48 + z ^ 56 +
                z ^ 60 -
              z ^ 68 -
            z ^ 72 +
          z ^ 80 +
        z ^ 84) *
      rel

private abbrev sc (a : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![a 0, a 3 + a 7, -a 2, -a 5, a 4, -a 3, -a 6, a 1 + a 5]

private lemma scev (a : Fin 8 → ℤ) : σ 7 (by decide) (ev8 a) = ev8 (sc a) := by
  rw [ev8_apply, ev8_apply];
  simp only [map_add, map_mul, map_pow, map_intCast, sz 7 (by decide) (by decide), ← pow_mul];
  simp [sc];
  linear_combination
    ((a 0 : O) * (0) + (a 1 : O) * (0) + (a 2 : O) * (z ^ 2 + z ^ 6) +
                (a 3 : O) * (-z + z ^ 9 + z ^ 13) +
              (a 4 : O) * (-z ^ 4 - z ^ 8 + z ^ 16 + z ^ 20) +
            (a 5 : O) * (z ^ 3 - z ^ 11 - z ^ 15 + z ^ 23 + z ^ 27) +
          (a 6 : O) * (z ^ 6 + z ^ 10 - z ^ 18 - z ^ 22 + z ^ 30 + z ^ 34) +
        (a 7 : O) * (-z - z ^ 5 + z ^ 13 + z ^ 17 - z ^ 25 - z ^ 29 + z ^ 37 + z ^ 41)) *
      rel

private lemma fixed (y : O) : σ 7 (by decide) y = y ↔ ∃ a, ev a = y := by
  constructor
  · intro H; obtain ⟨c, rfl⟩ := basis.equivFun.symm.surjective y;
    change σ 7 _ (ev8 c) = ev8 c at H; rw [scev] at H
    have q := basis.equivFun.symm.injective H; have V (i : Fin 8) := congrFun q i
    refine ⟨![c 0 + c 4, c 1, c 4, c 7], ?_⟩; rw [ev_coords]; apply congrArg ev8; funext i
    have h1 := V 1; have h2 := V 2; have h3 := V 3; have h5 := V 5; have h6 := V 6
    simp only [sc, Matrix.cons_val] at h1 h2 h3 h5 h6
    fin_cases i <;> simp <;> omega
  · rintro ⟨a, rfl⟩; unfold ev;
    repeat rw [map_add]; repeat rw [map_mul]; simp only [map_intCast, u7, w7]

private lemma uk : (u : L) ∈ K :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

private lemma wk : (w : L) ∈ K :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

private lemma field_ints (y : O) : (y : L) ∈ K ↔ ∃ a, ev a = y := by
  constructor
  · intro H; apply (fixed y).mp; apply Subtype.ext
    change τ 7 (by decide) (y : L) = (y : L)
    generalize (y : L) = x at H ⊢
    induction H using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hh
      · exact congrArg (fun v : O ↦ (v : L)) u7
      · rw [Set.mem_singleton_iff.mp hh]; exact congrArg (fun v : O ↦ (v : L)) w7
    | algebraMap x => exact (τ 7 (by decide)).commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  · rintro ⟨a, rfl⟩;
    change
      (a 0 : L) + (a 1 : L) * (u : L) + (a 2 : L) * (w : L) + (a 3 : L) * (u : L) * (w : L) ∈
        K
    exact
      K.add_mem
        (K.add_mem (K.add_mem (K.intCast_mem _) (K.mul_mem (K.intCast_mem _) uk))
          (K.mul_mem (K.intCast_mem _) wk))
        (K.mul_mem (K.mul_mem (K.intCast_mem _) uk) wk)

private noncomputable def eLin : (Fin 4 → ℤ) →ₗ[ℤ] O :=
  { toFun := ev, map_add' := by intro a b; simp [ev]; ring,
    map_smul' := by intro n a; simp [ev, zsmul_eq_mul]; ring }

private noncomputable abbrev io :=
  Algebra.adjoin ℤ ({ u, w } : Set O)

private lemma io_mem (x : O) : x ∈ io ↔ ∃ a, ev a = x := by
  constructor
  · intro h; apply (fixed x).mp;
    induction h using Algebra.adjoin_induction with
    | mem y hy =>
      rcases Set.mem_insert_iff.mp hy with rfl | h
      · exact u7
      · rw [Set.mem_singleton_iff.mp h]; exact w7
    | algebraMap n => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  · rintro ⟨a, rfl⟩; have U : u ∈ io := Algebra.subset_adjoin (by simp);
    have W : w ∈ io := Algebra.subset_adjoin (by simp);
    exact
      io.add_mem
        (io.add_mem (io.add_mem (io.intCast_mem _) (io.mul_mem (io.intCast_mem _) U))
          (io.mul_mem (io.intCast_mem _) W))
        (io.mul_mem (io.mul_mem (io.intCast_mem _) U) W)

private abbrev V :=
  Fin 4 → ℤ

private abbrev mat :=
  Matrix (Fin 4) (Fin 4) ℤ

private noncomputable abbrev lat (M : mat) :=
  LinearMap.range (eLin.comp (Matrix.toLin' M))

private lemma lat_mem (M : mat) (x : O) : x ∈ lat M ↔ ∃ a : V, ev (M.mulVec a) = x :=
  Iff.rfl

private lemma lat_idx (M : mat) (inj : Function.Injective M.mulVec) :
    (lat M).toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = M.det.natAbs := by
  let n := (Matrix.toLin' M).range; let e := LinearEquiv.ofInjective (Matrix.toLin' M) inj
  have I : n.toAddSubgroup.index = M.det.natAbs := by
    have H := Submodule.natAbs_det_equiv n e;
    change Int.natAbs (LinearMap.det (Matrix.toLin' M)) = _ at H;
    rw [LinearMap.det_toLin'] at H; exact H.symm
  have h1 : (lat M).toAddSubgroup = n.toAddSubgroup.map eLin.toAddMonoidHom := by
    ext x; constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
  have h2 : io.toSubmodule.toAddSubgroup = (⊤ : AddSubgroup V).map eLin.toAddMonoidHom := by
    ext x; change x ∈ io ↔ _; rw [io_mem]; constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, trivial, rfl⟩
    · rintro ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
  rw [h1, h2, AddSubgroup.relIndex_map_map_of_injective _ _ ev_inj,
    AddSubgroup.relIndex_top_right, I]

private lemma lat_le (M N T : mat) (E : M = N * T) : lat M ≤ lat N := by
  rintro x ⟨v, rfl⟩;
  refine ⟨T.mulVec v, ?_⟩; change ev (N.mulVec (T.mulVec v)) = ev (M.mulVec v);
  rw [E, Matrix.mulVec_mulVec]

private abbrev vm (a b : V) : V :=
  ![(a 0 * b 0) + 2 * (a 1 * b 1) - (a 2 * b 2) - 2 * (a 3 * b 3),
    (a 0 * b 1) + (a 1 * b 0) - (a 2 * b 3) - (a 3 * b 2),
    (a 0 * b 2) + 2 * (a 1 * b 3) + (a 2 * b 0) - (a 2 * b 2) + 2 * (a 3 * b 1) -
      2 * (a 3 * b 3),
    (a 0 * b 3) + (a 1 * b 2) + (a 2 * b 1) - (a 2 * b 3) + (a 3 * b 0) - (a 3 * b 2)]

private lemma ev_mul (a b : V) : ev a * ev b = ev (vm a b) := by
  simp [ev, vm];
  linear_combination
    (((a 1 : O) * b 1 - a 3 * b 3) + ((a 1 : O) * b 3 + a 3 * b 1 - a 3 * b 3) * w) * usq +
      ((a 2 : O) + a 3 * u) * ((b 2 : O) + b 3 * u) * wsq

private noncomputable abbrev ps (x : O) (v : V) :=
  (v 0 : O) + (v 1 : O) * x + (v 2 : O) * x ^ 2 + (v 3 : O) * x ^ 3

private lemma powers (x : O) (F : x ^ 4 + 36 * x + 63 = 0) (y : O) :
    y ∈ Algebra.adjoin ℤ { x } ↔ ∃ v, ps x v = y := by
  constructor
  · intro hy;
    induction hy using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact ⟨![0, 1, 0, 0], by simp [ps]⟩
    | algebraMap n => exact ⟨![n, 0, 0, 0], by simp [ps]⟩
    | add a b _ _ ha hb =>
      obtain ⟨v, rfl⟩ := ha
      obtain ⟨s, rfl⟩ := hb
      exact ⟨v + s, by simp [ps]; ring⟩
    | mul a b _ _ ha hb =>
      obtain ⟨v, rfl⟩ := ha; obtain ⟨s, rfl⟩ := hb
      refine
        ⟨![(v 0 * s 0) - 63 * (v 1 * s 3 + v 2 * s 2 + v 3 * s 1),
            (v 0 * s 1 + v 1 * s 0) - 36 * (v 1 * s 3 + v 2 * s 2 + v 3 * s 1) -
              63 * (v 2 * s 3 + v 3 * s 2),
            (v 0 * s 2 + v 1 * s 1 + v 2 * s 0) - 36 * (v 2 * s 3 + v 3 * s 2) -
              63 * (v 3 * s 3),
            (v 0 * s 3 + v 1 * s 2 + v 2 * s 1 + v 3 * s 0) - 36 * (v 3 * s 3)],
          ?_⟩;
      simp [ps];
      linear_combination
        -((((v 1 : O) * s 3 + (v 2 : O) * s 2 + (v 3 : O) * s 1)) * x ^ 0 +
                (((v 2 : O) * s 3 + (v 3 : O) * s 2)) * x ^ 1 +
              (((v 3 : O) * s 3)) * x ^ 2) *
          F
  · rintro ⟨v, rfl⟩; let A := Algebra.adjoin ℤ ({ x } : Set O);
    have X : x ∈ A := Algebra.subset_adjoin (by simp)
    exact
      A.add_mem
        (A.add_mem (A.add_mem (A.intCast_mem _) (A.mul_mem (A.intCast_mem _) X))
          (A.mul_mem (A.intCast_mem _) (A.pow_mem X 2)))
        (A.mul_mem (A.intCast_mem _) (A.pow_mem X 3))

private abbrev m0 : mat :=
  ![![1, 0, 0, 0], ![0, 2, 0, 0], ![0, 2, 6, 0], ![0, 1, 6, 15]]

private abbrev m1 : mat :=
  ![![1, 0, 0, 0], ![0, 2, 0, 0], ![0, 4, 6, 0], ![0, 10, 9, 15]]

private abbrev m2 : mat :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 4, 6, 0], ![0, 23, 24, 30]]

private abbrev m3 : mat :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 2, 6, 0], ![0, 29, 6, 30]]

private abbrev hall : mat :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 2, 0], ![0, 2, 0, 3]]

private abbrev kernel : mat :=
  ![![1, 0, 0, 0], ![0, 6, 0, 0], ![0, 0, 30, 0], ![0, 12, 0, 30]]

private abbrev b1 : mat :=
  ![![1, 0, 0, 0], ![0, 6, 0, 0], ![0, 0, 30, 0], ![0, 12, 0, 15]]

private abbrev b2 : mat :=
  ![![1, 0, 0, 0], ![0, 2, 0, 0], ![0, 20, 30, 0], ![0, 4, 0, 30]]

private abbrev b3 : mat :=
  ![![1, 0, 0, 0], ![0, 6, 0, 0], ![0, 0, 6, 0], ![0, 12, 6, 30]]

private abbrev a0 : V :=
  ![1, 2, 2, 1]

private abbrev p0 : mat :=
  ![![1, 1, 3, -21], ![0, 2, 0, -12], ![0, 2, 6, 12], ![0, 1, 6, 3]]

private noncomputable abbrev o0 :=
  Algebra.adjoin ℤ ({ev a0} : Set O)

private lemma eq0 : (ev a0) ^ 4 + 36 * (ev a0) + 63 = 0 := by
  rw [show (ev a0) ^ 4 = (ev a0 * ev a0) * (ev a0 * ev a0) by ring]; simp only [ev_mul];
  change ev ![-99, -72, -72, -36] + 36 * ev a0 + 63 = 0; norm_num [ev, a0]; ring

private lemma rng0 : o0.toSubmodule = lat m0 := by
  have E : o0.toSubmodule = lat p0 := by
    ext y; change y ∈ Algebra.adjoin ℤ {ev a0} ↔ _; rw [powers _ eq0, lat_mem]
    have V (v : V) : ps (ev a0) v = ev ((p0).mulVec v) := by
      have sq : (ev a0) ^ 2 = ev ![3, 0, 6, 6] := by rw [pow_two, ev_mul]; rfl
      have cu : (ev a0) ^ 3 = ev ![-21, -12, 12, 3] := by rw [pow_succ, sq, ev_mul]; rfl
      dsimp only [ps]; rw [sq, cu];
      simp [ev, a0, p0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    simp_rw [V]
  rw [E]; apply le_antisymm
  · exact
      lat_le _ _ ![![1, 1, 3, -21], ![0, 1, 0, -6], ![0, 0, 1, 4], ![0, 0, 0, -1]]
        (by decide +kernel)
  · exact
      lat_le _ _ ![![1, -1, -3, -27], ![0, 1, 0, -6], ![0, 0, 1, 4], ![0, 0, 0, -1]]
        (by decide +kernel)

private abbrev a1 : V :=
  ![1, -2, 2, -1]

private abbrev p1 : mat :=
  ![![1, 1, 3, -21], ![0, -2, 0, 12], ![0, 2, 6, 12], ![0, -1, -6, -3]]

private noncomputable abbrev o1 :=
  Algebra.adjoin ℤ ({ev a1} : Set O)

private lemma eq1 : (ev a1) ^ 4 + 36 * (ev a1) + 63 = 0 := by
  rw [show (ev a1) ^ 4 = (ev a1 * ev a1) * (ev a1 * ev a1) by ring]; simp only [ev_mul];
  change ev ![-99, 72, -72, 36] + 36 * ev a1 + 63 = 0; norm_num [ev, a1]; ring

private lemma rng1 : o1.toSubmodule = lat m1 := by
  have E : o1.toSubmodule = lat p1 := by
    ext y; change y ∈ Algebra.adjoin ℤ {ev a1} ↔ _; rw [powers _ eq1, lat_mem]
    have V (v : V) : ps (ev a1) v = ev ((p1).mulVec v) := by
      have sq : (ev a1) ^ 2 = ev ![3, 0, 6, -6] := by rw [pow_two, ev_mul]; rfl
      have cu : (ev a1) ^ 3 = ev ![-21, 12, 12, -3] := by rw [pow_succ, sq, ev_mul]; rfl
      dsimp only [ps]; rw [sq, cu];
      simp [ev, a1, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    simp_rw [V]
  rw [E]; apply le_antisymm
  · exact
      lat_le _ _ ![![1, 1, 3, -21], ![0, -1, 0, 6], ![0, 1, 1, -2], ![0, 0, -1, -3]]
        (by decide +kernel)
  · exact
      lat_le _ _ ![![1, 25, 24, 27], ![0, 5, 6, 6], ![0, -3, -3, -4], ![0, 1, 1, 1]]
        (by decide +kernel)

private abbrev a2 : V :=
  ![-1, 1, -2, -1]

private abbrev p2 : mat :=
  ![![1, -1, -3, -33], ![0, 1, -6, -15], ![0, -2, -6, -12], ![0, -1, -6, -3]]

private noncomputable abbrev o2 :=
  Algebra.adjoin ℤ ({ev a2} : Set O)

private lemma eq2 : (ev a2) ^ 4 + 36 * (ev a2) + 63 = 0 := by
  rw [show (ev a2) ^ 4 = (ev a2 * ev a2) * (ev a2 * ev a2) by ring]; simp only [ev_mul];
  change ev ![-27, -36, 72, 36] + 36 * ev a2 + 63 = 0; norm_num [ev, a2]; ring

private lemma rng2 : o2.toSubmodule = lat m2 := by
  have E : o2.toSubmodule = lat p2 := by
    ext y; change y ∈ Algebra.adjoin ℤ {ev a2} ↔ _; rw [powers _ eq2, lat_mem]
    have V (v : V) : ps (ev a2) v = ev ((p2).mulVec v) := by
      have sq : (ev a2) ^ 2 = ev ![-3, -6, -6, -6] := by rw [pow_two, ev_mul]; rfl
      have cu : (ev a2) ^ 3 = ev ![-33, -15, -12, -3] := by rw [pow_succ, sq, ev_mul]; rfl
      dsimp only [ps]; rw [sq, cu];
      simp [ev, a2, p2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    simp_rw [V]
  rw [E]; apply le_antisymm
  · exact
      lat_le _ _ ![![1, -1, -3, -33], ![0, 1, -6, -15], ![0, -1, 3, 8], ![0, 0, 2, 5]]
        (by decide +kernel)
  · exact
      lat_le _ _ ![![1, 52, 51, 81], ![0, 1, 0, 3], ![0, -5, -5, -7], ![0, 2, 2, 3]]
        (by decide +kernel)

private abbrev a3 : V :=
  ![-1, -1, -2, 1]

private abbrev p3 : mat :=
  ![![1, -1, -3, -33], ![0, -1, 6, 15], ![0, -2, -6, -12], ![0, 1, 6, 3]]

private noncomputable abbrev o3 :=
  Algebra.adjoin ℤ ({ev a3} : Set O)

private lemma eq3 : (ev a3) ^ 4 + 36 * (ev a3) + 63 = 0 := by
  rw [show (ev a3) ^ 4 = (ev a3 * ev a3) * (ev a3 * ev a3) by ring]; simp only [ev_mul];
  change ev ![-27, 36, 72, -36] + 36 * ev a3 + 63 = 0; norm_num [ev, a3]; ring

private lemma rng3 : o3.toSubmodule = lat m3 := by
  have E : o3.toSubmodule = lat p3 := by
    ext y; change y ∈ Algebra.adjoin ℤ {ev a3} ↔ _; rw [powers _ eq3, lat_mem]
    have V (v : V) : ps (ev a3) v = ev ((p3).mulVec v) := by
      have sq : (ev a3) ^ 2 = ev ![-3, 6, -6, 6] := by rw [pow_two, ev_mul]; rfl
      have cu : (ev a3) ^ 3 = ev ![-33, 15, -12, 3] := by rw [pow_succ, sq, ev_mul]; rfl
      dsimp only [ps]; rw [sq, cu];
      simp [ev, a3, p3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    simp_rw [V]
  rw [E]; apply le_antisymm
  · exact
      lat_le _ _ ![![1, -1, -3, -33], ![0, -1, 6, 15], ![0, 0, -3, -7], ![0, 1, -5, -13]]
        (by decide +kernel)
  · exact
      lat_le _ _ ![![1, -82, -30, -81], ![0, -4, -3, -3], ![0, 7, 2, 7], ![0, -3, -1, -3]]
        (by decide +kernel)

private lemma index_m0 : (lat m0).toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = 180 := by
  have H : m0.det = 180 := by
    rw [Matrix.det_of_isLowerTriangular m0 (by decide +kernel), Fin.prod_univ_four];
    decide +kernel
  rw [lat_idx m0 (Matrix.mulVec_injective_of_det_ne_zero (by rw [H]; decide)), H]; decide

private lemma index_m1 : (lat m1).toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = 180 := by
  have H : m1.det = 180 := by
    rw [Matrix.det_of_isLowerTriangular m1 (by decide +kernel), Fin.prod_univ_four];
    decide +kernel
  rw [lat_idx m1 (Matrix.mulVec_injective_of_det_ne_zero (by rw [H]; decide)), H]; decide

private lemma index_m2 : (lat m2).toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = 180 := by
  have H : m2.det = 180 := by
    rw [Matrix.det_of_isLowerTriangular m2 (by decide +kernel), Fin.prod_univ_four];
    decide +kernel
  rw [lat_idx m2 (Matrix.mulVec_injective_of_det_ne_zero (by rw [H]; decide)), H]; decide

private lemma index_m3 : (lat m3).toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = 180 := by
  have H : m3.det = 180 := by
    rw [Matrix.det_of_isLowerTriangular m3 (by decide +kernel), Fin.prod_univ_four];
    decide +kernel
  rw [lat_idx m3 (Matrix.mulVec_injective_of_det_ne_zero (by rw [H]; decide)), H]; decide

private lemma index_hall :
    (lat hall).toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = 6 := by
  have H : hall.det = 6 := by
    rw [Matrix.det_of_isLowerTriangular hall (by decide +kernel), Fin.prod_univ_four];
    decide +kernel
  rw [lat_idx hall (Matrix.mulVec_injective_of_det_ne_zero (by rw [H]; decide)), H]; decide

private lemma index_kernel :
    (lat kernel).toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = 5400 := by
  have H : kernel.det = 5400 := by
    rw [Matrix.det_of_isLowerTriangular kernel (by decide +kernel), Fin.prod_univ_four];
    decide +kernel
  rw [lat_idx kernel (Matrix.mulVec_injective_of_det_ne_zero (by rw [H]; decide)), H]; decide

private lemma index_b1 :
    (lat b1).toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = 2700 := by
  have H : b1.det = 2700 := by
    rw [Matrix.det_of_isLowerTriangular b1 (by decide +kernel), Fin.prod_univ_four];
    decide +kernel
  rw [lat_idx b1 (Matrix.mulVec_injective_of_det_ne_zero (by rw [H]; decide)), H]; decide

private lemma index_b2 :
    (lat b2).toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = 1800 := by
  have H : b2.det = 1800 := by
    rw [Matrix.det_of_isLowerTriangular b2 (by decide +kernel), Fin.prod_univ_four];
    decide +kernel
  rw [lat_idx b2 (Matrix.mulVec_injective_of_det_ne_zero (by rw [H]; decide)), H]; decide

private lemma index_b3 :
    (lat b3).toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = 1080 := by
  have H : b3.det = 1080 := by
    rw [Matrix.det_of_isLowerTriangular b3 (by decide +kernel), Fin.prod_univ_four];
    decide +kernel
  rw [lat_idx b3 (Matrix.mulVec_injective_of_det_ne_zero (by rw [H]; decide)), H]; decide

private lemma inter_b1 : lat m0 ⊓ lat m1 = lat b1 := by
  apply le_antisymm
  · intro x hx
    obtain ⟨v0, e0⟩ := (lat_mem m0 x).mp hx.1
    obtain ⟨v1, e1⟩ := (lat_mem m1 x).mp hx.2
    have h1 := ev_inj (e1.trans e0.symm)
    rw [← e0]; apply (lat_mem _ _).mpr;
    refine
      ⟨![(v1 0), -13 * (v0 2) + 10 * (v0 3) + 11 * (v1 2) - 10 * (v1 3),
          -(v0 2) + (v0 3) + (v1 2) - (v1 3),
          11 * (v0 2) - 7 * (v0 3) - 9 * (v1 2) + 8 * (v1 3)],
        ?_⟩;
    apply congrArg ev; funext i
    have h10 := congrFun h1 0
    have h11 := congrFun h1 1
    have h12 := congrFun h1 2
    have h13 := congrFun h1 3
    simp [m0, m1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h10 h11 h12 h13
    fin_cases i <;> simp [b1, m0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      linarith only [h10, h11, h12, h13]
  · exact
      le_inf
        (lat_le b1 m0 ![![1, 0, 0, 0], ![0, 3, 0, 0], ![0, -1, 5, 0], ![0, 1, -2, 1]]
          (by decide +kernel))
        (lat_le b1 m1 ![![1, 0, 0, 0], ![0, 3, 0, 0], ![0, -2, 5, 0], ![0, 0, -3, 1]]
          (by decide +kernel))

private lemma inter_b2 : lat m0 ⊓ lat m2 = lat b2 := by
  apply le_antisymm
  · intro x hx
    obtain ⟨v0, e0⟩ := (lat_mem m0 x).mp hx.1
    obtain ⟨v1, e1⟩ := (lat_mem m2 x).mp hx.2
    have h1 := ev_inj (e1.trans e0.symm)
    rw [← e0]; apply (lat_mem _ _).mpr;
    refine
      ⟨![(v1 0), 456 * (v0 2) - 175 * (v0 3) - 246 * (v1 2) + 350 * (v1 3),
          -289 * (v0 2) + 111 * (v0 3) + 156 * (v1 2) - 222 * (v1 3),
          -61 * (v0 2) + 24 * (v0 3) + 33 * (v1 2) - 47 * (v1 3)],
        ?_⟩;
    apply congrArg ev; funext i
    have h10 := congrFun h1 0
    have h11 := congrFun h1 1
    have h12 := congrFun h1 2
    have h13 := congrFun h1 3
    simp [m0, m2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h10 h11 h12 h13
    fin_cases i <;> simp [b2, m0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      linarith only [h10, h11, h12, h13]
  · exact
      le_inf
        (lat_le b2 m0 ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 3, 5, 0], ![0, -1, -2, 2]]
          (by decide +kernel))
        (lat_le b2 m2 ![![1, 0, 0, 0], ![0, 2, 0, 0], ![0, 2, 5, 0], ![0, -3, -4, 1]]
          (by decide +kernel))

private lemma inter_b3 : lat m0 ⊓ lat m3 = lat b3 := by
  apply le_antisymm
  · intro x hx
    obtain ⟨v0, e0⟩ := (lat_mem m0 x).mp hx.1
    obtain ⟨v1, e1⟩ := (lat_mem m3 x).mp hx.2
    have h1 := ev_inj (e1.trans e0.symm)
    rw [← e0]; apply (lat_mem _ _).mpr;
    refine
      ⟨![(v1 0), -10 * (v0 2) + (v0 3) + 10 * (v1 2) - 2 * (v1 3),
          -9 * (v0 2) + (v0 3) + 10 * (v1 2) - 2 * (v1 3), 5 * (v0 2) - 5 * (v1 2) + (v1 3)],
        ?_⟩;
    apply congrArg ev; funext i
    have h10 := congrFun h1 0
    have h11 := congrFun h1 1
    have h12 := congrFun h1 2
    have h13 := congrFun h1 3
    simp [m0, m3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h10 h11 h12 h13
    fin_cases i <;> simp [b3, m0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      linarith only [h10, h11, h12, h13]
  · exact
      le_inf
        (lat_le b3 m0 ![![1, 0, 0, 0], ![0, 3, 0, 0], ![0, -1, 1, 0], ![0, 1, 0, 2]]
          (by decide +kernel))
        (lat_le b3 m3 ![![1, 0, 0, 0], ![0, 6, 0, 0], ![0, -2, 1, 0], ![0, -5, 0, 1]]
          (by decide +kernel))

private lemma inter_kernel : lat m0 ⊓ lat m1 ⊓ lat m2 ⊓ lat m3 = lat kernel := by
  apply le_antisymm
  · intro x hx
    obtain ⟨v0, e0⟩ := (lat_mem m0 x).mp hx.1.1.1
    obtain ⟨v1, e1⟩ := (lat_mem m1 x).mp hx.1.1.2
    have h1 := ev_inj (e1.trans e0.symm)
    obtain ⟨v2, e2⟩ := (lat_mem m2 x).mp hx.1.2
    have h2 := ev_inj (e2.trans e0.symm)
    obtain ⟨v3, e3⟩ := (lat_mem m3 x).mp hx.2
    have h3 := ev_inj (e3.trans e0.symm)
    rw [← e0]; apply (lat_mem _ _).mpr;
    refine
      ⟨![(v3 0), 482 * (v0 2) - 375 * (v0 3) - 418 * (v1 2) + 386 * (v1 3) - 22 * (v2 3),
          44 * (v0 2) - 34 * (v0 3) - 38 * (v1 2) + 35 * (v1 3) - 2 * (v2 3),
          -197 * (v0 2) + 154 * (v0 3) + 171 * (v1 2) - 158 * (v1 3) + 9 * (v2 3)],
        ?_⟩;
    apply congrArg ev; funext i
    have h10 := congrFun h1 0
    have h11 := congrFun h1 1
    have h12 := congrFun h1 2
    have h13 := congrFun h1 3
    have h20 := congrFun h2 0
    have h21 := congrFun h2 1
    have h22 := congrFun h2 2
    have h23 := congrFun h2 3
    have h30 := congrFun h3 0
    have h31 := congrFun h3 1
    have h32 := congrFun h3 2
    have h33 := congrFun h3 3
    simp [m0, m1, m2, m3, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] at h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
    fin_cases i <;> simp [kernel, m0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      linarith only [h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  · exact
      le_inf
        (le_inf
          (le_inf
            (lat_le kernel m0 ![![1, 0, 0, 0], ![0, 3, 0, 0], ![0, -1, 5, 0], ![0, 1, -2, 2]]
              (by decide +kernel))
            (lat_le kernel m1 ![![1, 0, 0, 0], ![0, 3, 0, 0], ![0, -2, 5, 0], ![0, 0, -3, 2]]
              (by decide +kernel)))
          (lat_le kernel m2 ![![1, 0, 0, 0], ![0, 6, 0, 0], ![0, -4, 5, 0], ![0, -1, -4, 1]]
            (by decide +kernel)))
        (lat_le kernel m3 ![![1, 0, 0, 0], ![0, 6, 0, 0], ![0, -2, 5, 0], ![0, -5, -1, 1]]
          (by decide +kernel))

private noncomputable abbrev hull :=
  o0 ⊔ o1 ⊔ o2 ⊔ o3

private lemma lattice_hull : hull.toSubmodule = lat hall := by
  let J : Subalgebra ℤ O :=
    { carrier := ↑(lat hall)
      zero_mem' := (lat hall).zero_mem
      add_mem' := fun a b ↦ (lat hall).add_mem a b
      one_mem' := by
        apply (lat_mem _ _).mpr;
        exact
          ⟨![1, 0, 0, 0], by simp [ev, hall, Matrix.mulVec, dotProduct, Fin.sum_univ_four]⟩
      algebraMap_mem' := fun n ↦
        (lat_mem _ _).mpr
          ⟨![n, 0, 0, 0], by simp [ev, hall, Matrix.mulVec, dotProduct, Fin.sum_univ_four]⟩
      mul_mem' := by
        rintro x y ⟨v, rfl⟩ ⟨s, rfl⟩; apply (lat_mem _ _).mpr;
        refine
          ⟨![(v 0 * s 0) - 6 * (v 1 * s 1) - 12 * (v 1 * s 3) - 4 * (v 2 * s 2) -
                  12 * (v 3 * s 1) -
                18 * (v 3 * s 3),
              (v 0 * s 1) + (v 1 * s 0) - 4 * (v 1 * s 2) - 4 * (v 2 * s 1) -
                  6 * (v 2 * s 3) -
                6 * (v 3 * s 2),
              (v 0 * s 2) - 3 * (v 1 * s 3) + (v 2 * s 0) - 2 * (v 2 * s 2) -
                  3 * (v 3 * s 1) -
                9 * (v 3 * s 3),
              (v 0 * s 3) + 2 * (v 1 * s 2) + 2 * (v 2 * s 1) + 2 * (v 2 * s 3) +
                  (v 3 * s 0) +
                2 * (v 3 * s 2)],
            ?_⟩
        change ev _ = ev (hall.mulVec v) * ev (hall.mulVec s); rw [ev_mul]; apply congrArg ev;
        funext i;
        fin_cases i <;> simp [hall, Matrix.mulVec, dotProduct, Fin.sum_univ_four, vm] <;>
          ring }
  apply le_antisymm
  · change hull ≤ J; refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · change o0.toSubmodule ≤ lat hall; rw [rng0];
      exact
        lat_le _ _ ![![1, 0, 0, 0], ![0, 2, 0, 0], ![0, 1, 3, 0], ![0, -1, 2, 5]]
          (by decide +kernel)
    · change o1.toSubmodule ≤ lat hall; rw [rng1];
      exact
        lat_le _ _ ![![1, 0, 0, 0], ![0, 2, 0, 0], ![0, 2, 3, 0], ![0, 2, 3, 5]]
          (by decide +kernel)
    · change o2.toSubmodule ≤ lat hall; rw [rng2];
      exact
        lat_le _ _ ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 2, 3, 0], ![0, 7, 8, 10]]
          (by decide +kernel)
    · change o3.toSubmodule ≤ lat hall; rw [rng3];
      exact
        lat_le _ _ ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 3, 0], ![0, 9, 2, 10]]
          (by decide +kernel)
  · rintro x ⟨v, rfl⟩
    let s0 : V := ![0, 33 * (v 1) - 6 * (v 2) - 3 * (v 3), 0, 0]
    have L0 : ev (m0.mulVec s0) ∈ (hull : Subalgebra ℤ O) := by
      apply (show o0 ≤ hull from (le_sup_left.trans le_sup_left).trans le_sup_left);
      change ev _ ∈ o0.toSubmodule; rw [rng0]; exact ⟨s0, rfl⟩
    let s1 : V := ![0, -33 * (v 1) + 6 * (v 2) + 3 * (v 3), 0, 0]
    have L1 : ev (m1.mulVec s1) ∈ (hull : Subalgebra ℤ O) := by
      apply (show o1 ≤ hull from (le_sup_right.trans le_sup_left).trans le_sup_left);
      change ev _ ∈ o1.toSubmodule; rw [rng1]; exact ⟨s1, rfl⟩
    let s2 : V := ![0, -(v 1) + (v 2), 11 * (v 1) - 2 * (v 2) - (v 3), 0]
    have L2 : ev (m2.mulVec s2) ∈ (hull : Subalgebra ℤ O) := by
      apply (show o2 ≤ hull from le_sup_right.trans le_sup_left);
      change ev _ ∈ o2.toSubmodule; rw [rng2]; exact ⟨s2, rfl⟩
    let s3 : V := ![(v 0), 2 * (v 1) - (v 2), 0, 0]
    have L3 : ev (m3.mulVec s3) ∈ (hull : Subalgebra ℤ O) := by
      apply (show o3 ≤ hull from le_sup_right); change ev _ ∈ o3.toSubmodule; rw [rng3];
      exact ⟨s3, rfl⟩
    have h : hall.mulVec v = m0.mulVec s0 + m1.mulVec s1 + m2.mulVec s2 + m3.mulVec s3 := by
      funext i;
      fin_cases i <;>
          simp [hall, m0, m1, m2, m3, s0, s1, s2, s3, Matrix.mulVec, dotProduct,
            Fin.sum_univ_four] <;>
        ring
    change eLin (hall.mulVec v) ∈ hull; rw [h, map_add, map_add, map_add];
    exact hull.add_mem (hull.add_mem (hull.add_mem L0 L1) L2) L3

private noncomputable abbrev rts : Fin 4 → O :=
  ![ev a0, ev a1, ev a2, ev a3]

private noncomputable abbrev orbit (g : L ≃ₐ[ℚ] L) :=
  (RingOfIntegers.mapRingHom g.toRingHom) (rts 0)

private noncomputable abbrev ord (g : L ≃ₐ[ℚ] L) :=
  Algebra.adjoin ℤ ({orbit g} : Set O)

private lemma classify (g : L ≃ₐ[ℚ] L) : ∃ i, orbit g = rts i := by
  let f := RingOfIntegers.mapRingHom g.toRingHom
  have U : (f u) ^ 2 = u ^ 2 := by rw [← map_pow, usq, map_ofNat]
  have W : (f w - w) * (f w + 1 + w) = 0 := by
    have Z := congrArg f wsq;
    rw [map_add, map_add, map_one, map_pow, map_zero] at Z; linear_combination Z - wsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp U with A | A <;> rcases mul_eq_zero.mp W with B | B
  · have V := sub_eq_zero.mp B; refine ⟨0, ?_⟩; change f (ev a0) = ev a0; dsimp only [ev];
    simp only [map_add, map_mul, map_intCast, A, V]
  · have V : f w = -1 - w := by linear_combination B
    refine ⟨2, ?_⟩; change f (ev a0) = ev a2; dsimp only [ev];
    simp only [map_add, map_mul, map_intCast, A, V]; norm_num [a0, a2]; ring
  · have V := sub_eq_zero.mp B; refine ⟨1, ?_⟩; change f (ev a0) = ev a1; dsimp only [ev];
    simp only [map_add, map_mul, map_intCast, A, V]; norm_num [a0, a1]; ring
  · have V : f w = -1 - w := by linear_combination B
    refine ⟨3, ?_⟩; change f (ev a0) = ev a3; dsimp only [ev];
    simp only [map_add, map_mul, map_intCast, A, V]; norm_num [a0, a3]; ring

private lemma mapped (f : O →+* O) (a : V) :
    f (ev a) = (a 0 : O) + (a 1 : O) * f u + (a 2 : O) * f w + (a 3 : O) * f u * f w := by
  change f ((a 0 : O) + (a 1 : O) * u + (a 2 : O) * w + (a 3 : O) * u * w) = _;
  simp only [map_add, map_mul, map_intCast]

private lemma realizes (i : Fin 4) : ∃ g : L ≃ₐ[ℚ] L, orbit g = rts i := by
  fin_cases i
  · exact ⟨AlgEquiv.refl, rfl⟩
  · refine ⟨τ 13 (by decide), ?_⟩; change σ 13 _ (ev a0) = ev a1; rw [mapped, u13, w13];
    norm_num [a0, a1, ev]; ring
  · refine ⟨τ 23 (by decide), ?_⟩; change σ 23 _ (ev a0) = ev a2; rw [mapped, u23, w23];
    norm_num [a0, a2, ev]; ring
  · refine ⟨τ 5 (by decide), ?_⟩; change σ 5 _ (ev a0) = ev a3; rw [mapped, u5, w5];
    norm_num [a0, a3, ev]; ring

private noncomputable abbrev kernelO :=
  o0 ⊓ o1 ⊓ o2 ⊓ o3

private lemma ranges : (⨆ g, ord g) = hull ∧ (⨅ g, ord g) = kernelO := by
  have A (i : Fin 4) := realizes i
  have hi (i : Fin 4) : Algebra.adjoin ℤ {rts i} ≤ ⨆ g, ord g := by
    obtain ⟨g, e⟩ := A i;
    rw [← e]; exact le_iSup ord g
  have lo (i : Fin 4) : (⨅ g, ord g) ≤ Algebra.adjoin ℤ {rts i} := by
    obtain ⟨g, e⟩ := A i;
    rw [← e]; exact iInf_le ord g
  constructor
  · apply le_antisymm
    · apply iSup_le; intro g; obtain ⟨i, e⟩ := classify g; unfold ord; rw [e]; fin_cases i
      · exact (le_sup_left.trans le_sup_left).trans le_sup_left
      · exact (le_sup_right.trans le_sup_left).trans le_sup_left
      · exact le_sup_right.trans le_sup_left
      · exact le_sup_right
    · exact sup_le (sup_le (sup_le (hi 0) (hi 1)) (hi 2)) (hi 3)
  · apply le_antisymm
    · exact le_inf (le_inf (le_inf (lo 0) (lo 1)) (lo 2)) (lo 3)
    · apply le_iInf; intro g; obtain ⟨i, e⟩ := classify g; unfold ord; rw [e]; fin_cases i
      · exact inf_le_left.trans (inf_le_left.trans inf_le_left)
      · exact inf_le_left.trans (inf_le_left.trans inf_le_right)
      · exact inf_le_left.trans inf_le_right
      · exact inf_le_right

private lemma min (i : Fin 4) : minpoly ℚ ((rts i) : L) = X ^ 4 + 36 * X + 63 := by
  classical
  let q := minpoly ℚ ((rts 0) : L); have I := ((rts 0).isIntegral_coe).tower_top (A := ℚ);
  have M : q.Monic := minpoly.monic I
  have H (j : Fin 4) : minpoly ℚ ((rts j) : L) = q := by
    obtain ⟨g, e⟩ := realizes j;
    rw [← e]; exact minpoly.algHom_eq g.toAlgHom g.injective _
  have J : Function.Injective (fun j : Fin 4 ↦ ((rts j) : L)) := by
    intro a b eq;
    apply (show Function.Injective (![a0, a1, a2, a3] : Fin 4 → V) by decide +kernel);
    apply ev_inj; have Z := Subtype.ext eq; fin_cases a <;> fin_cases b <;> exact Z
  let S := Finset.univ.image (fun j : Fin 4 ↦ ((rts j) : L));
  have N : S.card = 4 := by rw [Finset.card_image_of_injective _ J]; rfl
  have low :=
    Polynomial.card_le_degree_of_subset_roots (p := q.map (algebraMap ℚ L)) (Z := S)
      (by
        intro x hx; change x ∈ S at hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx;
        rw [mem_roots ((M.map _).ne_zero), IsRoot.def, eval_map, ← aeval_def, ← H j];
        exact minpoly.aeval ℚ _)
  rw [N, M.natDegree_map] at low
  have F : aeval ((rts 0) : L) (X ^ 4 + 36 * X + 63 : ℚ[X]) = 0 := by
    have e := congrArg (algebraMap O L) eq0; change aeval ((ev a0) : L) _ = 0;
    simp only [map_add, map_pow, map_mul, map_ofNat, aeval_X];
    simpa only [map_add, map_pow, map_mul, map_ofNat, map_zero] using e
  rw [H]; symm;
  exact
    eq_of_monic_of_dvd_of_natDegree_le M (by monicity!) (minpoly.dvd _ _ F)
      (by rw [show (X ^ 4 + 36 * X + 63 : ℚ[X]).natDegree = 4 by compute_degree!]; exact low)

end BiquadraticOrderHull
open BiquadraticOrderHull NumberField Polynomial IntermediateField

/-- **The four conjugate power orders of a biquadratic quartic.**

Take a primitive twenty-fourth root of unity. With $u$ the sum of its third and inverse
third powers and $w$ its eighth power, the field generated by $u,w$ has integer basis
$1,u,w,uw$. The element $1+2u+2w+uw$ has minimal polynomial $X^4+36X+63$;
independently conjugating $u$ and $w$ gives all four roots. Each root generates an order
of index $180$. Their bases in the coordinates $1,u,w,uw$ are computed explicitly.

Source: Keith Conrad, [*Galois Groups of Cubics and Quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf#page=8),
Table 5, p. 8, and Table 9, p. 13. The tables supply the quartic and its Galois group;
the roots in these coordinates, the integral basis and the power orders are derived here. -/
public theorem conjugate_biquadratic_quartic_power_orders :
    let L := CyclotomicField 24 ℚ;
    let O := 𝓞 L
    let z : O := by
      let _ : NeZero ((24 : ℕ) : ℚ) := ⟨by norm_num⟩
      let _ : IsCyclotomicExtension { 24 } ℚ L := CyclotomicField.isCyclotomicExtension 24 ℚ
      exact (IsCyclotomicExtension.zeta_spec 24 ℚ L).toInteger
    let u := z ^ 3 + z ^ 21;
    let w := z ^ 8;
    let K := IntermediateField.adjoin ℚ ({(u : L), (w : L)} : Set L)
    let E (v : Fin 4 → ℤ) : O := (v 0 : O) + (v 1 : O) * u + (v 2 : O) * w + (v 3 : O) * u * w
    let A : Fin 4 → O :=
      ![E ![1, 2, 2, 1], E ![1, -2, 2, -1], E ![-1, 1, -2, -1], E ![-1, -1, -2, 1]]
    let T := Algebra.adjoin ℤ ({ u, w } : Set O)
    let B : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
      ![![![1, 0, 0, 0], ![0, 2, 0, 0], ![0, 2, 6, 0], ![0, 1, 6, 15]],
        ![![1, 0, 0, 0], ![0, 2, 0, 0], ![0, 4, 6, 0], ![0, 10, 9, 15]],
        ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 4, 6, 0], ![0, 23, 24, 30]],
        ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 2, 6, 0], ![0, 29, 6, 30]]]
    u ^ 2 = 2 ∧
      w ^ 2 + w + 1 = 0 ∧
        Function.Injective E ∧
          (∀ x : O, (x : L) ∈ K ↔ x ∈ T) ∧
            (∀ x : O, x ∈ T ↔ ∃ v, E v = x) ∧
              (Set.range (fun g : L ≃ₐ[ℚ] L ↦ RingOfIntegers.mapRingHom g.toRingHom (A 0)) =
                  Set.range A) ∧
                ∀ i,
                  let P := Algebra.adjoin ℤ ({A i} : Set O)
                  minpoly ℚ ((A i) : L) = X ^ 4 + 36 * X + 63 ∧
                    (∀ x : O, x ∈ P ↔ ∃ v, E ((B i).mulVec v) = x) ∧
                      P.toSubmodule.toAddSubgroup.relIndex T.toSubmodule.toAddSubgroup =
                        180 := by
  intro L' O' z' u' w' K' E A T B
  refine ⟨usq, wsq, ev_inj, fun x ↦ (field_ints x).trans (io_mem x).symm, io_mem, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨g, rfl⟩; obtain ⟨i, e⟩ := classify g; exact ⟨i, e.symm⟩
    · rintro ⟨i, rfl⟩; exact realizes i
  · intro i P; refine ⟨BiquadraticOrderHull.min i, ?_⟩; fin_cases i
    · have E := rng0; refine ⟨?_, ?_⟩
      · intro x; change x ∈ o0.toSubmodule ↔ _; rw [E]; exact lat_mem m0 x
      · change o0.toSubmodule.toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = _; rw [E];
        exact index_m0
    · have E := rng1; refine ⟨?_, ?_⟩
      · intro x; change x ∈ o1.toSubmodule ↔ _; rw [E]; exact lat_mem m1 x
      · change o1.toSubmodule.toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = _; rw [E];
        exact index_m1
    · have E := rng2; refine ⟨?_, ?_⟩
      · intro x; change x ∈ o2.toSubmodule ↔ _; rw [E]; exact lat_mem m2 x
      · change o2.toSubmodule.toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = _; rw [E];
        exact index_m2
    · have E := rng3; refine ⟨?_, ?_⟩
      · intro x; change x ∈ o3.toSubmodule ↔ _; rw [E]; exact lat_mem m3 x
      · change o3.toSubmodule.toAddSubgroup.relIndex io.toSubmodule.toAddSubgroup = _; rw [E];
        exact index_m3

/-- **The Galois hull and core of the quartic power order.**

For the root $1+2u+2w+uw$ of $X^4+36X+63$, where $u^2=2$ and $w^2+w+1=0$, the least
order containing its power order and all conjugates has basis $(1,u+2uw,2w,3uw)$
and index $6$ in the integer ring. The intersection of all conjugate orders has basis
$(1,6u+12uw,30w,30uw)$ and index $5400$. Intersecting the original order with one
conjugate gives index $2700$ for the sign change of $u$, $1800$ for conjugation of $w$,
and $1080$ for both changes.

Source: Keith Conrad, [*Galois Groups of Cubics and Quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf#page=13),
Table 5, p. 8, and Table 9, p. 13. The stable hull, core and pairwise intersections are
derived here for the polynomial in the tables. -/
public theorem galois_hull_and_core_biquadratic_quartic_orders :
    let L := CyclotomicField 24 ℚ;
    let O := 𝓞 L
    let z : O := by
      let _ : NeZero ((24 : ℕ) : ℚ) := ⟨by norm_num⟩
      let _ : IsCyclotomicExtension { 24 } ℚ L := CyclotomicField.isCyclotomicExtension 24 ℚ
      exact (IsCyclotomicExtension.zeta_spec 24 ℚ L).toInteger
    let u := z ^ 3 + z ^ 21;
    let w := z ^ 8;
    let T := Algebra.adjoin ℤ ({ u, w } : Set O)
    let A (v s : O) := 1 + 2 * v + 2 * s + v * s
    let P (x : O) := Algebra.adjoin ℤ ({ x } : Set O)
    let B (g : L ≃ₐ[ℚ] L) := P (RingOfIntegers.mapRingHom g.toRingHom (A u w))
    let index (S : Subalgebra ℤ O) :=
      S.toSubmodule.toAddSubgroup.relIndex T.toSubmodule.toAddSubgroup
    (∀ x : O,
        x ∈ ⨆ g, B g ↔
          ∃ a b c d : ℤ, x = a + b * (u + 2 * u * w) + c * (2 * w) + d * (3 * u * w)) ∧
      (∀ x : O,
          x ∈ ⨅ g, B g ↔
            ∃ a b c d : ℤ,
              x = a + b * (6 * u + 12 * u * w) + c * (30 * w) + d * (30 * u * w)) ∧
        index (⨆ g, B g) = 6 ∧
          index (⨅ g, B g) = 5400 ∧
            index (P (A u w) ⊓ P (A (-u) w)) = 2700 ∧
              index (P (A u w) ⊓ P (A u (-1 - w))) = 1800 ∧
                index (P (A u w) ⊓ P (A (-u) (-1 - w))) = 1080 := by
  intro L' O' z' u' w' T A P B idx
  have ae : A u' w' = rts 0 := by norm_num [A, rts, ev, a0]; ring
  have a1e : A (-u') w' = rts 1 := by norm_num [A, rts, ev, a1]; ring
  have a2e : A u' (-1 - w') = rts 2 := by norm_num [A, rts, ev, a2]; ring
  have a3e : A (-u') (-1 - w') = rts 3 := by norm_num [A, rts, ev, a3]; ring
  have be : B = ord := by
    funext g;
    change P ((RingOfIntegers.mapRingHom g.toRingHom) (A u' w')) = _; rw [ae]
  rw [be, ranges.1, ranges.2, ae, a1e, a2e, a3e]
  have kern : kernelO.toSubmodule = lat kernel := by
    change o0.toSubmodule ⊓ o1.toSubmodule ⊓ o2.toSubmodule ⊓ o3.toSubmodule = _;
    rw [rng0, rng1, rng2, rng3, inter_kernel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; change x ∈ hull.toSubmodule ↔ _; rw [lattice_hull, lat_mem]; constructor
    · rintro ⟨v, rfl⟩;
      exact
        ⟨v 0, v 1, v 2, v 3, by
          change ev _ = _;
          simp [ev, hall, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring⟩
    · rintro ⟨a, b, c, d, rfl⟩; refine ⟨![a, b, c, d], ?_⟩;
      simp [ev, hall, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  · intro x; change x ∈ kernelO.toSubmodule ↔ _; rw [kern, lat_mem]; constructor
    · rintro ⟨v, rfl⟩;
      exact
        ⟨v 0, v 1, v 2, v 3, by
          change ev _ = _;
          simp [ev, kernel, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring⟩
    · rintro ⟨a, b, c, d, rfl⟩; refine ⟨![a, b, c, d], ?_⟩;
      simp [ev, kernel, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  · change hull.toSubmodule.toAddSubgroup.relIndex _ = _; rw [lattice_hull]; exact index_hall
  · change kernelO.toSubmodule.toAddSubgroup.relIndex _ = _; rw [kern]; exact index_kernel
  · change (o0.toSubmodule ⊓ o1.toSubmodule).toAddSubgroup.relIndex _ = _;
    rw [rng0, rng1, inter_b1]; exact index_b1
  · change (o0.toSubmodule ⊓ o2.toSubmodule).toAddSubgroup.relIndex _ = _;
    rw [rng0, rng2, inter_b2]; exact index_b2
  · change (o0.toSubmodule ⊓ o3.toSubmodule).toAddSubgroup.relIndex _ = _;
    rw [rng0, rng3, inter_b3]; exact index_b3

end MetaMathlibExt
