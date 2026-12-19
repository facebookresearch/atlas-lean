/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Discriminant
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Matrix.Mul
import Mathlib

/-! # The fifth Cayley-transform order -/
namespace MetaMathlibExt
namespace FifthCayleyOrder
noncomputable section
open NumberField IsCyclotomicExtension Matrix Module Finset Polynomial
private abbrev K :=
  CyclotomicField 20 ℚ

private local instance fieldCyclo : IsCyclotomicExtension ({ 20 } : Set ℕ) ℚ K :=
  CyclotomicField.isCyclotomicExtension 20 ℚ

private abbrev O :=
  𝓞 K

private def z : O :=
  (zeta_spec 20 ℚ K).toInteger

private def action : K ≃ₐ[ℚ] K :=
  (autEquivPow K (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 20))).symm
    (ZMod.unitOfCoprime 19 (by decide))

private def act : O →ₐ[ℤ] O :=
  (NumberField.RingOfIntegers.mapRingHom action.toRingHom).toIntAlgHom

private lemma ac : act z = z ^ 19 := by
  apply NumberField.RingOfIntegers.ext; change action (zeta 20 ℚ K) = (zeta 20 ℚ K) ^ 19
  exact
    autEquivPow_symm_apply_zeta K _ (ZMod.unitOfCoprime 19 (by decide : Nat.Coprime 19 20))

private lemma cyc : z ^ 20 = 1 :=
  (zeta_spec 20 ℚ K).toInteger_isPrimitiveRoot.pow_eq_one

private lemma per (i : ℕ) : z ^ i = z ^ (i % 20) := by
  conv_lhs => rw [← Nat.div_add_mod i 20, pow_add, pow_mul, cyc, one_pow, one_mul]

private def b : Module.Basis (Fin 8) ℤ O :=
  let p := (zeta_spec 20 ℚ K).integralPowerBasis
  p.basis.reindex (finCongr ((IsPrimitiveRoot.integralPowerBasis_dim _).trans (by decide)))

private lemma bv (i : Fin 8) : b i = z ^ i.val := by
  simp only [b, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    IsPrimitiveRoot.integralPowerBasis_gen];
  rfl

private abbrev V :=
  Fin 8 → ℤ

private abbrev W :=
  Fin 4 → ℤ

private def enc : V ≃ₗ[ℤ] O :=
  b.equivFun.symm

private lemma encF (v : V) : enc v = ∑ i, (v i : O) * z ^ i.val := by
  rw [enc, Module.Basis.equivFun_symm_apply]; simp only [bv, zsmul_eq_mul]

private lemma matE {k : ℕ} (A : Matrix (Fin 8) (Fin k) ℤ) (v : Fin k → ℤ) :
    enc (A *ᵥ v) = ∑ j, v j • enc (A.col j) := by
  rw [show A *ᵥ v = ∑ j, v j • A.col j by
      ext i;
      simp [Matrix.mulVec, dotProduct, mul_comm, Matrix.col]];
  simp only [map_sum, map_smul]

private def S : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, -1;
    0, 0, 1, 0, 0, 0, -1, 0;
    0, 1, 0, 0, 0, -1, 0, 0;
    0, 0, -1, 0, -1, 0, 0, 0;
    0, -1, 0, -1, 0, 0, 0, 0]

private def M : Matrix (Fin 8) (Fin 4) ℤ :=
  !![1, 0, 3, 0;
    0, 2, 0, 6;
    0, 0, 0, 0;
    0, -1, 0, -2;
    0, 0, 1, 0;
    0, 1, 0, 3;
    0, 0, -1, 0;
    0, -1, 0, -4]

private def P : Matrix (Fin 4) (Fin 8) ℤ :=
  !![1, 0, 0, 0, -3, 0, 0, 0;
    0, 0, 0, -3, 0, -2, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 1, 0, 0]

set_option maxHeartbeats 1600000 in
-- The explicit cyclotomic coordinate calculation uses a finite matrix and polynomial reductions.
private lemma rel : 1 - z ^ 2 + z ^ 4 - z ^ 6 + z ^ 8 = 0 := by
  have H : (z ^ 10 - 1) * (z ^ 10 + 1) = 0 := by linear_combination cyc
  have N : z ^ 10 ≠ 1 :=
    mt ((zeta_spec 20 ℚ K).toInteger_isPrimitiveRoot.pow_eq_one_iff_dvd 10).mp (by decide)
  have h := (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr N);
  have J : (z ^ 2 + 1) ≠ 0 := by
    intro e; have A : z ^ 4 = 1 := by linear_combination (z ^ 2 - 1) * e
    exact
      (by decide : ¬20 ∣ 4)
        (((zeta_spec 20 ℚ K).toInteger_isPrimitiveRoot.pow_eq_one_iff_dvd _).mp A)
  apply mul_left_cancel₀ J; rw [mul_zero]; linear_combination h

private lemma colS (j : Fin 8) : act (b j) = enc (S.col j) := by
  rw [bv, map_pow, ac, ← pow_mul, per, encF]; fin_cases j
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-z + z ^ 9 + z ^ 11) * rel
  · norm_num [S, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-1 + z ^ 8 + z ^ 10) * rel
  · norm_num [S, Matrix.col, Fin.sum_univ_succ] ; linear_combination (z ^ 7 + z ^ 9) * rel
  · norm_num [S, Matrix.col, Fin.sum_univ_succ] ; linear_combination (z ^ 6 + z ^ 8) * rel
  · norm_num [S, Matrix.col, Fin.sum_univ_succ] ; linear_combination (z ^ 5 + z ^ 7) * rel
  · norm_num [S, Matrix.col, Fin.sum_univ_succ] ; linear_combination (z ^ 4 + z ^ 6) * rel
  · norm_num [S, Matrix.col, Fin.sum_univ_succ] ; linear_combination (z ^ 3 + z ^ 5) * rel

private lemma move (v : V) : act (enc v) = enc (S *ᵥ v) := by
  rw [matE, enc, Module.Basis.equivFun_symm_apply, map_sum]; apply sum_congr rfl; intro j _;
  rw [map_zsmul, colS]; rfl

private abbrev F :=
  act.equalizer (AlgHom.id ℤ O)

private lemma leftInv : P * M = 1 := by decide +kernel

private lemma stable : S * M = M := by decide +kernel

private lemma average : M * P * (1 + S) = 1 + S := by decide +kernel

private lemma recover (v : V) (H : S *ᵥ v = v) : M *ᵥ (P *ᵥ v) = v := by
  have V0 : (1 + S) *ᵥ v = 2 • v := by
    simp only [add_mulVec, one_mulVec, H]; ext i; simp; ring
  have E := congrArg (fun B : Matrix (Fin 8) (Fin 8) ℤ ↦ B *ᵥ v) average;
  rw [← mulVec_mulVec, V0, ← mulVec_mulVec] at E; change _ = 2 • v at E;
  rw [← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply, map_nsmul, map_nsmul] at E
  funext i; have K := congrFun E i; change 2 * _ = 2 * _ at K;
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) K

private def emb : W →ₗ[ℤ] F :=
  (enc.toLinearMap.comp M.mulVecLin).codRestrict F.toSubmodule
    (by intro v; change act (enc (M *ᵥ v)) = enc (M *ᵥ v); rw [move, mulVec_mulVec, stable])

private def eqv : W ≃ₗ[ℤ] F :=
  LinearEquiv.ofBijective emb
    (by
      constructor
      · intro a b h;
        have E : M *ᵥ a = M *ᵥ b := enc.injective (congrArg (fun u : F ↦ u.val) h);
        have T := congrArg (fun v : V ↦ P *ᵥ v) E; change P *ᵥ (M *ᵥ a) = P *ᵥ (M *ᵥ b) at T;
        simpa only [mulVec_mulVec, leftInv, one_mulVec] using T
      · intro y; let v := enc.symm y.val;
        have H : S *ᵥ v = v :=
          enc.injective
            ((move v).symm.trans
              (by
                change act (enc (enc.symm y.val)) = enc (enc.symm y.val);
                rw [enc.apply_symm_apply]; exact y.prop));
        exact
          ⟨P *ᵥ v,
            Subtype.ext
              (by
                change enc (M *ᵥ (P *ᵥ v)) = y.val;
                rw [recover v H, enc.apply_symm_apply])⟩)

private def bas : Module.Basis (Fin 4) ℤ F :=
  Module.Basis.ofEquivFun eqv.symm

private def coord : F ≃ₗ[ℤ] W :=
  eqv.symm

private lemma basisV (j : Fin 4) : (bas j).val = enc (M.col j) := by
  rw [bas, Module.Basis.coe_ofEquivFun]; change enc (M *ᵥ Pi.single j 1) = _;
  rw [Matrix.mulVec_single_one]

private lemma reprB (j : Fin 4) : coord (bas j) = Pi.single j 1 := by
  rw [bas, Module.Basis.coe_ofEquivFun]; exact eqv.symm_apply_apply _

private lemma dec (x : F) : ∑ i, coord x i • bas i = x :=
  bas.sum_repr x

private def table (i j : Fin 4) : W :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![-5, 0, 5, 0]],
      ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-5, 0, 5, 0], ![0, -5, 0, 5]],
      ![![0, 0, 0, 1], ![-5, 0, 5, 0], ![0, -5, 0, 5], ![-25, 0, 20, 0]]]
    i j

set_option maxHeartbeats 2400000 in
-- The explicit cyclotomic coordinate calculation uses a finite matrix and polynomial reductions.
private lemma multB (i j : Fin 4) : bas i * bas j = ∑ k, table i j k • bas k := by
  apply Subtype.ext; change F.val (bas i * bas j) = F.val (∑ k, table i j k • bas k);
  simp only [map_mul, map_sum, Subalgebra.val_apply, basisV, encF, zsmul_eq_mul];
  fin_cases i <;> fin_cases j
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ]
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ]
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ]
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ]
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ]
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-3 + z ^ 2 - z ^ 4 + z ^ 6) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-z ^ 3 + z ^ 5) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-10 + 2 * z ^ 2 - 3 * z ^ 4 + 4 * z ^ 6) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ]
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-z ^ 3 + z ^ 5) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-1 - z ^ 2 + z ^ 4) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-2 * z - 3 * z ^ 3 + 4 * z ^ 5) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ]
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-10 + 2 * z ^ 2 - 3 * z ^ 4 + 4 * z ^ 6) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-2 * z - 3 * z ^ 3 + 4 * z ^ 5) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-35 + z ^ 2 - 8 * z ^ 4 + 16 * z ^ 6) * rel

private lemma cm (x y : F) (i : Fin 4) :
    coord (x * y) i = ∑ j, ∑ k, coord x j * coord y k * table j k i := by
  calc
    _ = coord ((∑ a, coord x a • bas a) * (∑ b, coord y b • bas b)) i := by rw [dec, dec]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, multB, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        reprB, Pi.single_apply, smul_eq_mul];
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true];
      rw [Finset.sum_comm]; apply sum_congr rfl; intro a _;
      apply sum_congr rfl; intro b _; ring

private lemma cone : coord (1 : F) = ![1, 0, 0, 0] := by
  apply eqv.injective;
  rw [coord, LinearEquiv.apply_symm_apply]; apply Subtype.ext;
  change (1 : O) = enc (M *ᵥ ![1, 0, 0, 0]); rw [encF];
  norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private def y : F :=
  (4 : ℤ) • bas 1 - bas 3

private def U : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 15, 0; 0, 4, 0, 40; 0, 0, -4, 0; 0, -1, 0, -11]

private lemma byC : coord y = ![0, 4, 0, -1] := by
  change coord ((4 : ℤ) • bas 1 - bas 3) = _;
  rw [map_sub, map_smul, reprB, reprB]; decide +kernel

private lemma ccols (j : Fin 5) :
    coord (y ^ j.val) =
      ![![1, 0, 0, 0], ![0, 4, 0, -1], ![15, 0, -4, 0], ![0, 40, 0, -11], ![145, 0, -40, 0]]
        j := by
  have step (k : ℕ) (v : W) (H : coord (y ^ k) = v) :
    coord (y ^ (k + 1)) = fun i ↦ ∑ a, ∑ b, v a * ![0, 4, 0, -1] b * table a b i := by
    ext i;
    rw [pow_succ, cm, H, byC]
  have a0 : coord (y ^ 0) = ![1, 0, 0, 0] := by rw [pow_zero, cone]
  have a1 : coord (y ^ 1) = ![0, 4, 0, -1] := (step 0 _ a0).trans (by decide +kernel)
  have a2 : coord (y ^ 2) = ![15, 0, -4, 0] := (step 1 _ a1).trans (by decide +kernel)
  have a3 : coord (y ^ 3) = ![0, 40, 0, -11] := (step 2 _ a2).trans (by decide +kernel)
  have a4 : coord (y ^ 4) = ![145, 0, -40, 0] := (step 3 _ a3).trans (by decide +kernel)
  fin_cases j <;>
    first
    | exact a0
    | exact a1
    | exact a2
    | exact a3
    | exact a4

private lemma yrel :
    y ^ 4 = (-5 : F) * 1 + (0 : F) * y + (10 : F) * y ^ 2 + (0 : F) * y ^ 3 := by
  apply coord.injective; have A := ccols 4; have B := ccols 3; have C := ccols 2;
  change coord (y ^ 4) = _ at A; change coord (y ^ 3) = _ at B; change coord (y ^ 2) = _ at C;
  rw [show
      (-5 : F) * 1 + (0 : F) * y + (10 : F) * y ^ 2 + (0 : F) * y ^ 3 =
        (-5 : ℤ) • (1 : F) + (0 : ℤ) • y + (10 : ℤ) • (y ^ 2) + (0 : ℤ) • (y ^ 3)
      by simp [zsmul_eq_mul],
    map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, A, B, C, byC,
    cone];
  decide +kernel

private def pack (v : W) : F :=
  ∑ i, v i • y ^ i.val

private lemma packC (v : W) : coord (pack v) = U *ᵥ v := by
  funext j; unfold pack; rw [map_sum];
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have H (i : Fin 4) : coord (y ^ i.val) = U.col i :=
    (ccols i.castSucc).trans
      ((by decide +kernel :
          ∀ i : Fin 4,
            ![![1, 0, 0, 0], ![0, 4, 0, -1], ![15, 0, -4, 0], ![0, 40, 0, -11],
                  ![145, 0, -40, 0]]
                i.castSucc =
              U.col i)
        i)
  simp_rw [H]; simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]

private lemma addP (v w : W) : pack (v + w) = pack v + pack w := by
  simp [pack, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma smulP (i : ℤ) (v : W) : pack (i • v) = i • pack v := by
  simp only [pack, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private lemma shift (v : W) : ∃ t, pack t = y * pack v := by
  refine ⟨![-5 * v 3, v 0 + (0) * v 3, v 1 + (10) * v 3, v 2 + (0) * v 3], ?_⟩;
  simp [pack, Fin.sum_univ_succ, zsmul_eq_mul]; linear_combination -(v 3 : F) * yrel

private lemma powerP (k : ℕ) : ∃ v, pack v = y ^ k := by
  induction k with
  | zero => exact ⟨![1, 0, 0, 0], by simp [pack, Fin.sum_univ_succ]⟩
  | succ k ih =>
    obtain ⟨v, V⟩ := ih; obtain ⟨t, T⟩ := shift v
    exact ⟨t, by rw [T, V, pow_succ, mul_comm]⟩

private lemma packed : (Algebra.adjoin ℤ { y } : Set F) = Set.range pack := by
  ext z; constructor
  · intro h; change z ∈ Algebra.adjoin ℤ { y } at h;
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h; obtain ⟨f, rfl⟩ := h;
    induction f using Polynomial.induction_on' with
    | add f g F G =>
      obtain ⟨v, V⟩ := F; obtain ⟨w, W⟩ := G
      exact ⟨v + w, by rw [addP, V, W, map_add]⟩
    | monomial k c =>
      obtain ⟨v, V⟩ := powerP k
      exact
        ⟨c • v, by
          rw [smulP, V];
          change c • y ^ k = Polynomial.aeval y (Polynomial.monomial k c);
          rw [Polynomial.aeval_monomial]; simp [zsmul_eq_mul]⟩
  · rintro ⟨v, rfl⟩; apply Subalgebra.sum_mem; intro i _;
    exact
      Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ y) _) _

private lemma ordChar (x : F) : x ∈ Algebra.adjoin ℤ { y } ↔ 4 ∣ coord x 1 ∧ 4 ∣ coord x 2 := by
  change x ∈ (Algebra.adjoin ℤ { y } : Set F) ↔ _; rw [packed]; constructor
  · rintro ⟨v, rfl⟩; rw [packC]; simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; omega
  · intro H; let v := coord x; change 4 ∣ v 1 ∧ 4 ∣ v 2 at H;
    use
      ![(4 * v 0 + 15 * v 2) / 4, (11 * v 1 + 40 * v 3) / 4, (-1 * v 2) / 4,
        (-1 * v 1 + -4 * v 3) / 4];
    apply coord.injective; rw [packC]; change U *ᵥ _ = v; funext i;
    fin_cases i <;> simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> omega

private def modPair : F →+ ZMod 4 × ZMod 4
    where
  toFun x := ((coord x 1 : ZMod 4), (coord x 2 : ZMod 4))
  map_zero' := by simp
  map_add' x y := by simp

private lemma idxsur : Function.Surjective modPair := by
  rintro ⟨u, v⟩;
  use eqv ![0, u.val, v.val, 0];
  change (((eqv.symm _) 1 : ZMod 4), ((eqv.symm _) 2 : ZMod 4)) = _;
  simp [eqv.symm_apply_apply]

private lemma kerP : (Algebra.adjoin ℤ { y }).toSubring.toAddSubgroup = modPair.ker := by
  ext x; rw [AddMonoidHom.mem_ker];
  change x ∈ Algebra.adjoin ℤ { y } ↔ ((coord x 1 : ZMod 4), (coord x 2 : ZMod 4)) = (0, 0);
  rw [ordChar, Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd];
  rfl

private lemma conductor (x : F) : (∀ w : F, x * w ∈ Algebra.adjoin ℤ { y }) ↔ (4 : F) ∣ x := by
  constructor
  · intro h; have H := (ordChar _).mp (h 1); rw [mul_one] at H;
    have L := (ordChar _).mp (h (bas 1)); rw [cm, cm, reprB] at L;
    have LL : 4 ∣ coord x 0 ∧ 4 ∣ coord x 1 + 5 * coord x 3 := by
      simpa [table, Fin.sum_univ_succ, Pi.single_apply, mul_comm] using L
    have D (i : Fin 4) : 4 ∣ coord x i := by
      fin_cases i <;>
        first
        | exact H.1
        | exact H.2
        | (change 4 ∣ coord x 0; omega)
        | (change 4 ∣ coord x 3; omega)
    choose a A using D; use eqv a;
    rw [show (4 : F) * eqv a = (4 : ℤ) • eqv a by simp [zsmul_eq_mul]]; apply coord.injective;
    rw [map_smul]; funext i; change _ = 4 * (eqv.symm (eqv a)) i; rw [eqv.symm_apply_apply];
    exact A i
  · rintro ⟨w, rfl⟩ v;
    rw [ordChar, mul_assoc, show (4 : F) * (w * v) = (4 : ℤ) • (w * v) by simp [zsmul_eq_mul],
      map_smul];
    constructor <;> exact dvd_mul_right ..

private lemma tpow (j : Fin 4) : bas j = bas 1 ^ j.val := by
  apply coord.injective; fin_cases j
  · change coord (bas 0) = coord (bas 1 ^ 0); rw [pow_zero, reprB, cone]; decide +kernel
  · simp
  · change coord (bas 2) = coord (bas 1 ^ 2); funext i; rw [pow_two, cm, reprB, reprB];
    exact
      (by decide +kernel :
          ∀ i : Fin 4,
            ((Pi.single (M := fun _ : Fin 4 ↦ ℤ) (2 : Fin 4) 1)) i =
              ∑ a,
                ∑ b,
                  (Pi.single (M := fun _ : Fin 4 ↦ ℤ) (1 : Fin 4) 1) a *
                      (Pi.single (M := fun _ : Fin 4 ↦ ℤ) (1 : Fin 4) 1) b *
                    table a b i)
        i
  · change coord (bas 3) = coord (bas 1 ^ 3);
    have E : bas 1 ^ 2 = bas 2 := by
      apply coord.injective; funext i;
      rw [pow_two, cm, reprB, reprB];
      exact
        (by decide +kernel :
            ∀ i : Fin 4,
              ∑ a,
                  ∑ b,
                    (Pi.single (M := fun _ : Fin 4 ↦ ℤ) (1 : Fin 4) 1) a *
                        (Pi.single (M := fun _ : Fin 4 ↦ ℤ) (1 : Fin 4) 1) b *
                      table a b i =
                (Pi.single (M := fun _ : Fin 4 ↦ ℤ) (2 : Fin 4) 1) i)
          i
    rw [show bas 1 ^ 3 = bas 1 ^ 2 * bas 1 by ring, E]; funext i;
    rw [cm, reprB, reprB, reprB];
    exact
      (by decide +kernel :
          ∀ i : Fin 4,
            ((Pi.single (M := fun _ : Fin 4 ↦ ℤ) (3 : Fin 4) 1)) i =
              ∑ a,
                ∑ b,
                  (Pi.single (M := fun _ : Fin 4 ↦ ℤ) (2 : Fin 4) 1) a *
                      (Pi.single (M := fun _ : Fin 4 ↦ ℤ) (1 : Fin 4) 1) b *
                    table a b i)
        i

private lemma gen : Algebra.adjoin ℤ {bas 1} = ⊤ := by
  apply top_unique; intro x _;
  rw [← dec x]; apply Subalgebra.sum_mem; intro i _; rw [tpow i];
  exact
    Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ _) _) _

private lemma tPoly : (bas 1) ^ 4 - 5 * (bas 1) ^ 2 + 5 = 0 := by
  have H := multB 3 1; rw [tpow 3] at H; change bas 1 ^ 3 * bas 1 = _ at H;
  have L : bas 1 ^ 3 * bas 1 = -5 * bas 0 + 5 * bas 2 := by
    simpa [table, Fin.sum_univ_succ, zsmul_eq_mul] using H
  have C : bas 0 = 1 := by simpa using tpow 0
  have B : bas 2 = bas 1 ^ 2 := tpow 2; rw [B, C] at L; linear_combination L

private lemma cayleyEq :
    (z ^ 4 + 1) * (4 * (bas 1).val - (bas 1).val ^ 3) = -z ^ 5 * (z ^ 4 - 1) := by
  rw [basisV, encF]; norm_num [M, Matrix.col, Fin.sum_univ_succ];
  linear_combination
    (8 * z - 4 * z ^ 3 + 11 * z ^ 5 - 11 * z ^ 7 + 8 * z ^ 9 - 9 * z ^ 11 + 4 * z ^ 13 -
          2 * z ^ 15 +
        z ^ 17) *
      rel

private lemma tVal : (bas 1).val = z + z ^ 19 := by
  rw [basisV, encF];
  norm_num [M, Matrix.col, Fin.sum_univ_succ]; linear_combination (z - z ^ 9 - z ^ 11) * rel

private def poly : ℤ[X] :=
  X ^ 4 - 10 * X ^ 2 + 5

private lemma pmin : minpoly ℤ y = poly := by
  apply minpoly.eq_of_linearIndependent ℤ y (n := 4)
  · unfold poly; monicity <;> decide
  · simp only [poly, map_add, map_sub, map_pow, map_mul, map_ofNat, aeval_X];
    linear_combination yrel
  · unfold poly; compute_degree <;> decide
  · apply Fintype.linearIndependent_iff.mpr; intro a H i; change pack a = 0 at H;
    have E := congrArg coord H; rw [packC, map_zero] at E;
    have J : U.det ≠ 0 := by
      rw [Matrix.det_succ_row_zero];
      norm_num [U, Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix,
          Fin.succAbove]
    have A := Matrix.mulVec_injective_of_det_ne_zero J (E.trans (Matrix.mulVec_zero U).symm);
    exact congrFun A i

private def quint {L : Type*} [CommRing L] (x : L) :=
  x ^ 4 - 10 * x ^ 2 + 5

private def revT {L : Type*} [Field L] (x : L) :=
  (11 * x - x ^ 3) / 4

private lemma torsion {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharP L q] [IsAlgClosed L]
    (Q : q ≠ 2) (P : q ≠ 5) (x : L) (X : quint x = 0) :
    ∃ v : L, IsPrimitiveRoot v 20 ∧ v + v⁻¹ = revT x ∧ x = 4 * revT x - (revT x) ^ 3 := by
  have N2 : (2 : L) ≠ 0 := by
    have N : ¬q ∣ 2 := fun h ↦ Q ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h);
    exact_mod_cast mt (CharP.cast_eq_zero_iff L q 2).mp N
  have N5 : (5 : L) ≠ 0 := by
    have N : ¬q ∣ 5 := fun h ↦ P ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp h);
    exact_mod_cast mt (CharP.cast_eq_zero_iff L q 5).mp N
  have N4 : (4 : L) ≠ 0 := by convert mul_ne_zero N2 N2 using 1; norm_num
  let t := revT x; unfold quint at X;
  have T : t ^ 4 - 5 * t ^ 2 + 5 = 0 := by
    dsimp [t, revT]; field_simp;
    linear_combination (256 - 1424 * x ^ 2 + 381 * x ^ 4 - 34 * x ^ 6 + x ^ 8) * X
  have R : x = 4 * t - t ^ 3 := by
    dsimp [t, revT]; field_simp;
    linear_combination (-128 * x + 23 * x ^ 3 - x ^ 5) * X
  let f : Polynomial L := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1;
  have deg : f.degree = 2 := by dsimp [f]; compute_degree <;> norm_num
  obtain ⟨v, V0⟩ := IsAlgClosed.exists_root f (deg ▸ (by decide))
  have V : v ^ 2 - t * v + 1 = 0 := by simpa [Polynomial.IsRoot, f] using V0
  have vn : v ≠ 0 := by rintro rfl; simp at V
  have val : v + v⁻¹ = t := by field_simp; linear_combination V
  have phi : v ^ 8 - v ^ 6 + v ^ 4 - v ^ 2 + 1 = 0 := by
    rw [← val] at T; field_simp at T;
    linear_combination T
  have D : v ^ 10 + 1 = 0 := by linear_combination (v ^ 2 + 1) * phi
  have C : v ^ 20 = 1 := by linear_combination (v ^ 10 - 1) * D
  have J : v ^ 4 ≠ 1 := by
    intro j; have H : (v ^ 2 - 1) * (v ^ 2 + 1) = 0 := by linear_combination j
    rcases mul_eq_zero.mp H with H | H
    · have A := sub_eq_zero.mp H;
      rw [show v ^ 8 = (v ^ 2) ^ 4 by ring, show v ^ 6 = (v ^ 2) ^ 3 by ring,
        show v ^ 4 = (v ^ 2) ^ 2 by ring, A] at phi;
      norm_num at phi
    · have A := eq_neg_of_add_eq_zero_left H;
      rw [show v ^ 8 = (v ^ 2) ^ 4 by ring, show v ^ 6 = (v ^ 2) ^ 3 by ring,
        show v ^ 4 = (v ^ 2) ^ 2 by ring, A] at phi;
      norm_num at phi; exact N5 phi
  have g := orderOf_dvd_of_pow_eq_one C;
  have d : ¬orderOf v ∣ 10 := by
    intro h; rw [orderOf_dvd_iff_pow_eq_one.mp h] at D;
    exact N2 (by linear_combination D)
  have j : ¬orderOf v ∣ 4 := mt orderOf_dvd_iff_pow_eq_one.mp J;
  let i : Fin 21 := ⟨orderOf v, by have := Nat.le_of_dvd (by decide : 0 < 20) g; omega⟩;
  have O : orderOf v = 20 :=
    (by decide +kernel : ∀ i : Fin 21, i.val ∣ 20 → ¬i.val ∣ 10 → ¬i.val ∣ 4 → i.val = 20) i g
      d j
  exact ⟨v, IsPrimitiveRoot.iff_orderOf.mpr O, val, R⟩

private def sig (v : ZMod 20) : ZMod 5 :=
  if v.val % 4 = 1 then v.val else -(v.val : ZMod 5)

private lemma sigP (v : (ZMod 20)ˣ) (n : ℕ) : sig (v.val ^ n) = (sig v.val) ^ n := by
  induction n with
  | zero => simp only [pow_zero]; decide
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact
      (by decide +kernel : ∀ a b : (ZMod 20)ˣ, sig (a.val * b.val) = sig a.val * sig b.val)
        (v ^ n) v

private lemma fold {n : ℕ} {L : Type*} [Field L] {v : L} (V : IsPrimitiveRoot v 20) :
    v ^ n = v ^ (n % 20) := by
  conv_lhs => rw [← Nat.div_add_mod n 20, pow_add, pow_mul, V.pow_eq_one, one_pow, one_mul]

private lemma fixed {L : Type*} [Field L] (q k : ℕ) [Fact q.Prime] [CharP L q] {x v : L}
    (V : IsPrimitiveRoot v 20) (T : v + v⁻¹ = revT x) (Y : x = 4 * revT x - (revT x) ^ 3) :
    x ^ (q ^ k) = x ↔ q ^ k % 20 = 1 ∨ q ^ k % 20 = 19 := by
  let h := iterateFrobenius L q k; have N : v ≠ 0 := V.ne_zero (by decide);
  have W : v⁻¹ = v ^ 19 := by apply inv_eq_of_mul_eq_one_right; rw [← pow_succ', V.pow_eq_one]
  have A : h x = x ↔ h (revT x) = revT x := by
    constructor
    · intro H; simp only [revT, map_div₀, map_sub, map_mul, map_pow, map_ofNat, H]
    · intro H
      calc
        h x = h (4 * revT x - (revT x) ^ 3) := congrArg h Y
        _ = x := by rw [map_sub, map_mul, map_ofNat, map_pow, H, ← Y]
  have B : h (revT x) = revT x ↔ h v = v ∨ h v = v⁻¹ := by
    rw [← T, map_add, map_inv₀]; constructor
    · intro E;
      have M : (h v - v) * (h v - v⁻¹) = 0 := by
        field_simp [N, (map_ne_zero h).mpr N] at E ⊢;
        linear_combination E
      exact (mul_eq_zero.mp M).imp sub_eq_zero.mp sub_eq_zero.mp
    · rintro (E | E) <;> simp [E, add_comm]
  change h x = x ↔ _; rw [A, B]; change v ^ (q ^ k) = v ∨ v ^ (q ^ k) = v⁻¹ ↔ _;
  rw [fold (n := q ^ k) V, W];
  have H (i j : Fin 20) : v ^ i.val = v ^ j.val ↔ i.val = j.val :=
    ⟨V.pow_inj i.isLt j.isLt, fun e ↦ congrArg _ e⟩;
  let a : Fin 20 := ⟨q ^ k % 20, Nat.mod_lt _ (by decide)⟩;
  convert or_congr (H a 1) (H a 19) using 2 <;> simp [a]

private lemma factorDegree (q : ℕ) [Fact q.Prime] (Q : q ≠ 2) (P : q ≠ 5) (g : (ZMod q)[X])
    (G : Irreducible g) (M : g.Monic) (D : g ∣ X ^ 4 - 10 * X ^ 2 + 5) :
    g.natDegree = orderOf (if q % 4 = 1 then (q : ZMod 5) else -(q : ZMod 5)) := by
  let L := AlgebraicClosure (ZMod q); let gm := g.map (algebraMap (ZMod q) L);
  obtain ⟨x, A⟩ :=
    IsAlgClosed.exists_root gm
      (by
        rw [Polynomial.degree_map];
        exact ne_of_gt (Polynomial.degree_pos_of_irreducible G));
  have X : g.aeval x = 0 := by
    simpa [gm, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using A
  have E := minpoly.eq_of_irreducible_of_monic G X M;
  have F : quint x = 0 := by
    obtain ⟨b, B⟩ := D; have H := congrArg (Polynomial.aeval x) B;
    simp only [map_sub, map_add, map_pow, Polynomial.aeval_X, map_ofNat, map_mul, X,
      zero_mul] at H;
    exact H
  obtain ⟨v, V, T, Y⟩ := torsion Q P x F
  have J : q.Coprime 20 := by
    apply (Fact.out : Nat.Prime q).coprime_iff_not_dvd.mpr; intro H;
    have Z : q ∣ 2 * 2 * 5 := H; rcases (Fact.out : Nat.Prime q).dvd_mul.mp Z with A | A
    · rcases (Fact.out : Nat.Prime q).dvd_mul.mp A with A | A <;>
        exact Q ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp A)
    · exact P ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp A)
  let a := (ZMod.unitOfCoprime q J : (ZMod 20)ˣ);
  have sc : sig a.val = (if q % 4 = 1 then (q : ZMod 5) else -(q : ZMod 5)) := by
    dsimp [a, sig]; rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 20)];
    have H : ((q % 20 : ℕ) : ZMod 5) = (q : ZMod 5) := by
      rw [← ZMod.natCast_mod (q % 20) 5, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 20),
        ZMod.natCast_mod]
    rw [H]
  rw [← sc];
  have K (k : ℕ) : g.natDegree ∣ k ↔ orderOf (sig a.val) ∣ k := by
    rw [G.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_zmod, E, minpoly.dvd_iff];
    simp only [map_sub, map_pow, aeval_X, sub_eq_zero];
    rw [fixed q k V T Y, orderOf_dvd_iff_pow_eq_one, ← sigP]
    have Z :=
      (by decide +kernel : ∀ b : (ZMod 20)ˣ, sig b.val = 1 ↔ b.val.val = 1 ∨ b.val.val = 19)
        (a ^ k);
    have C : ((a ^ k).val).val = q ^ k % 20 := by
      change (((q : ZMod 20) ^ k).val) = _;
      rw [← Nat.cast_pow, ZMod.val_natCast]
    rw [C] at Z; exact Z.symm
  exact Nat.dvd_antisymm ((K _).mpr dvd_rfl) ((K _).mp dvd_rfl)

private def ff (q : ℕ) : (ZMod q)[X] :=
  X ^ 4 - 10 * X ^ 2 + 5

private lemma fullGood (q : ℕ) [Fact q.Prime] (Q : q ≠ 2) (P : q ≠ 5) :
    let f := ff q;
    let d := orderOf (if q % 4 = 1 then (q : ZMod 5) else -(q : ZMod 5));
    let a := UniqueFactorizationMonoid.normalizedFactors f;
    a.Nodup ∧ (∀ g ∈ a, g.natDegree = d) ∧ a.card * d = 4 := by
  intro f d a;
  have N2 : (2 : ZMod q) ≠ 0 := by
    have N : ¬q ∣ 2 := fun h ↦ Q ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h);
    exact_mod_cast mt (CharP.cast_eq_zero_iff (ZMod q) q 2).mp N
  have N5 : (5 : ZMod q) ≠ 0 := by
    have N : ¬q ∣ 5 := fun h ↦ P ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp h);
    exact_mod_cast mt (CharP.cast_eq_zero_iff (ZMod q) q 5).mp N
  have N : (80 : ZMod q) ≠ 0 := by convert mul_ne_zero (pow_ne_zero 4 N2) N5 using 1; norm_num
  have sep : f.Separable := by
    rw [Polynomial.separable_def]; let c := Polynomial.C ((80 : ZMod q)⁻¹);
    refine ⟨c * (16 - 4 * X ^ 2), c * (X ^ 3 - 9 * X), ?_⟩;
    have E : (16 - 4 * X ^ 2) * f + (X ^ 3 - 9 * X) * Polynomial.derivative f = 80 := by
      dsimp [f, ff];
      simp [Polynomial.derivative_sub, Polynomial.derivative_add,
        Polynomial.derivative_mul, Polynomial.C_ofNat];
      ring
    rw [mul_assoc, mul_assoc, ← mul_add, E];
    change Polynomial.C _ * Polynomial.C (80 : ZMod q) = 1;
    rw [← map_mul, inv_mul_cancel₀ N, map_one]
  have deg : f.natDegree = 4 := by
    dsimp [f, ff];
    compute_degree <;>
      first
      | exact one_ne_zero
      | decide
  have allD (g) (H : g ∈ a) : g.natDegree = d := by
    have G := UniqueFactorizationMonoid.irreducible_of_normalized_factor _ H;
    have Z := UniqueFactorizationMonoid.normalize_normalized_factor _ H;
    exact
      factorDegree q Q P g G (Z ▸ Polynomial.monic_normalize G.ne_zero)
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors H)
  refine
    ⟨UniqueFactorizationMonoid.normalizedFactors_nodup sep.squarefree.isRadical, allD, ?_⟩;
  have A :=
    (Multiset.eq_replicate_of_mem (s := a.map natDegree) (a := d)
      (by intro b B; obtain ⟨g, G, rfl⟩ := Multiset.mem_map.mp B; exact allD _ G));
  have S := Polynomial.sum_natDegree_normalizedFactors f;
  change (a.map natDegree).sum = _ at S;
  rw [A, Multiset.card_map, Multiset.sum_replicate, deg] at S; exact S

private abbrev H4 :=
  QuadraticAlgebra (ZMod 2) 1 1

private local instance irreQ : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) :=
  ⟨by decide⟩

private abbrev u : H4 :=
  QuadraticAlgebra.omega

private def rb : Fin 4 → H4 :=
  ![1, u, u + 1, 1]

private def ev (v : W) : H4 :=
  ∑ j, (v j : H4) * rb j

private def res : F →+* H4 where
  toFun x := ev (coord x)
  map_zero' := by simp [ev]
  map_one' := by rw [cone]; decide +kernel
  map_add' x y := by simp [ev, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_mul' x
    y := by
    have A : ∀ i j, rb i * rb j = ev (table i j) := by decide +kernel
    change (∑ i, (coord (x * y) i : H4) * rb i) = _; simp_rw [cm]; push_cast; unfold ev;
    rw [Finset.sum_mul_sum]; simp only [Finset.sum_mul]; rw [Finset.sum_comm];
    apply sum_congr rfl; intro j _; rw [Finset.sum_comm]; apply sum_congr rfl; intro k _;
    rw [show
        (coord x j : H4) * rb j * ((coord y k : H4) * rb k) =
          (coord x j : H4) * (coord y k : H4) * (rb j * rb k)
        by ring,
      A, ev, Finset.mul_sum];
    apply sum_congr rfl; intro i _; ring

private lemma rbas (i : Fin 4) : res (bas i) = rb i := by
  change ev (coord (bas i)) = _;
  rw [reprB]; simp [ev, Pi.single_apply, ite_mul]

private lemma rsur : Function.Surjective res := by
  rintro ⟨a, b⟩;
  use eqv ![a.val, b.val, 0, 0]; change ev (eqv.symm (eqv _)) = _; rw [eqv.symm_apply_apply];
  exact
    (by decide +kernel : ∀ i j : ZMod 2, ev ![(i.val : ℤ), j.val, 0, 0] = (⟨i, j⟩ : H4)) a b

private def gen2 : F :=
  (bas 1) ^ 2 + bas 1 + 1

private lemma rg : res gen2 = 0 := by
  simp only [gen2, map_add, map_pow, map_one, rbas];
  decide +kernel

private lemma principal : RingHom.ker res = Ideal.span ({ 2, gen2 } : Set F) := by
  apply le_antisymm
  · intro x H; change ev (coord x) = 0 at H; let v := coord x; change ev v = 0 at H;
    have R : (v 0 + v 2 + v 3 : ℤ) % 2 = 0 ∧ (v 1 + v 2 : ℤ) % 2 = 0 := by
      have E : ev v = ⟨((v 0 + v 2 + v 3 : ℤ) : ZMod 2), ((v 1 + v 2 : ℤ) : ZMod 2)⟩ := by
        apply QuadraticAlgebra.ext <;>
            simp [ev, rb, Fin.sum_univ_succ, u, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
              show (1 : H4).re = 1 by rfl, show (1 : H4).im = 0 by rfl] ;
          ring
      rw [E] at H;
      exact
        ⟨Int.emod_eq_zero_of_dvd
            ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrArg QuadraticAlgebra.re H)),
          Int.emod_eq_zero_of_dvd
            ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrArg QuadraticAlgebra.im H))⟩
    apply Ideal.mem_span_pair.mpr;
    use eqv ![(v 0 - v 2 + v 3) / 2, (v 1 - v 2) / 2, 0, 0],
      (v 2 - v 3 : ℤ) • (1 : F) + (v 3 : ℤ) • bas 1;
    apply coord.injective; have b2 : bas 1 ^ 2 = bas 2 := (tpow 2).symm;
    have b3 : bas 1 ^ 3 = bas 3 := (tpow 3).symm
    have A : coord gen2 = ![1, 1, 1, 0] := by
      rw [gen2, b2, map_add, map_add, reprB, reprB, cone]; decide +kernel
    have B : coord (bas 1 * gen2) = ![0, 1, 1, 1] := by
      have E : bas 1 * gen2 = bas 1 ^ 3 + bas 1 ^ 2 + bas 1 := by unfold gen2; ring
      rw [E, b2, b3, map_add, map_add, reprB, reprB, reprB]; decide +kernel
    rw [show ∀ z : F, z * 2 = (2 : ℤ) • z by intro z; simp [zsmul_eq_mul, mul_comm]];
    simp only [add_mul, Algebra.smul_mul_assoc, one_mul, map_add, map_smul, A, B]; funext i;
    change _ = v i; rw [show ∀ w : W, coord (eqv w) = w from eqv.symm_apply_apply];
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fin_cases i <;> simp <;> omega
  · apply Ideal.span_le.mpr; rintro x (rfl | rfl); · change res 2 = 0; rw [map_ofNat]; decide
    exact rg

private lemma ram : RingHom.ker res ^ 2 = Ideal.span ({ 2 } : Set F) := by
  let t := bas 1;
  have G : gen2 ^ 2 = 2 * (t ^ 3 + 4 * t ^ 2 + t - 2) := by
    dsimp [gen2, t];
    linear_combination tPoly
  have T : t * gen2 ^ 2 - 4 * (3 * t ^ 2 - 3 + 2 * t ^ 3 - t) = 2 := by
    rw [G]; dsimp [t];
    linear_combination 2 * tPoly
  let P := RingHom.ker res; have g : gen2 ∈ P := rg;
  have p : (2 : F) ∈ P := by change res 2 = 0; rw [map_ofNat]; decide
  apply le_antisymm
  · rw [principal, pow_two, Ideal.span_pair_mul_span_pair]; apply Ideal.span_le.mpr;
    rintro v (rfl | rfl | rfl | rfl) <;> apply Ideal.mem_span_singleton.mpr <;>
      first
      | exact dvd_mul_right ..
      | exact dvd_mul_left ..
      | exact ⟨_, by rw [← sq, G]⟩
  · apply Ideal.span_le.mpr; rintro x rfl; rw [← T]; apply Ideal.sub_mem;
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow g 2)
    apply Ideal.mul_mem_right;
    convert Ideal.mul_mem_mul p p using 1 <;> ring

private lemma onlyP (I : Ideal F) (H : I.IsPrime) (B : (2 : F) ∈ I) : I = RingHom.ker res :=
  by
  apply Eq.symm; apply (RingHom.ker_isMaximal_of_surjective res rsur).eq_of_le H.ne_top;
  intro x X; apply H.mem_of_pow_mem 2; have K := Ideal.pow_mem_pow X 2; rw [ram] at K;
  exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr B)) K

private lemma sqI : y ^ 2 = 15 - 4 * (bas 1) ^ 2 ∧ y ^ 3 = 40 * bas 1 - 11 * (bas 1) ^ 3 := by
  have B : bas 1 ^ 2 = bas 2 := (tpow 2).symm; have D : bas 1 ^ 3 = bas 3 := (tpow 3).symm;
  rw [B, D]; constructor
  · apply coord.injective; have H := ccols 2; change coord (y ^ 2) = _ at H;
    rw [H,
      show (15 : F) - 4 * bas 2 = (15 : ℤ) • (1 : F) - (4 : ℤ) • bas 2 by simp [zsmul_eq_mul],
      map_sub, map_smul, map_smul, cone, reprB];
    decide +kernel
  · apply coord.injective; have H := ccols 3; change coord (y ^ 3) = _ at H;
    rw [H,
      show (40 : F) * bas 1 - 11 * bas 3 = (40 : ℤ) • bas 1 - (11 : ℤ) • bas 3 by
        simp [zsmul_eq_mul],
      map_sub, map_smul, map_smul, reprB, reprB];
    decide +kernel

private def fullPoly : ℤ[X] :=
  X ^ 4 - 5 * X ^ 2 + 5

private lemma eisen : fullPoly.IsEisensteinAt (Ideal.span ({ 5 } : Set ℤ)) := by
  have M : fullPoly.Monic := by unfold fullPoly; monicity <;> decide
  have D : fullPoly.natDegree = 4 := by unfold fullPoly; compute_degree <;> decide
  rw [Polynomial.isEisensteinAt_iff, Ideal.span_singleton_pow, M.leadingCoeff, D];
  refine ⟨by rw [Ideal.mem_span_singleton]; decide, ?_, ?_⟩
  · intro i I; rw [Ideal.mem_span_singleton];
    interval_cases i <;>
      norm_num [fullPoly, Polynomial.coeff_X_pow, ← Polynomial.C_ofNat, Polynomial.coeff_C]
  · rw [Ideal.mem_span_singleton]; norm_num [fullPoly]

private lemma red2 :
    fullPoly.map (Int.castRingHom (ZMod 2)) = (X ^ 2 + X + 1) ^ 2 ∧ ff 2 = (X + 1) ^ 4 := by
  have H : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [Polynomial.C_ofNat, map_zero] using
      congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) (by decide : (2 : ZMod 2) = 0)
  constructor
  · simp only [fullPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_ofNat];
    linear_combination (-X ^ 3 - 4 * X ^ 2 - X + 2) * H
  · unfold ff; linear_combination (-2 * X ^ 3 - 8 * X ^ 2 - 2 * X + 2) * H

end
end FifthCayleyOrder
open FifthCayleyOrder NumberField Polynomial

/-- **The fifth Cayley-transform order in the real twentieth cyclotomic field.**

Take a primitive twentieth root of unity $z$ and put $t=z+z^{-1}$. In the integer ring
fixed by inversion, $1,t,t^2,t^3$ form an integral basis. The reciprocal Cayley parameter
$y=-z^5(z^4-1)/(z^4+1)$ equals $4t-t^3$ and has minimal polynomial $X^4-10X^2+5$.
Its power order consists of elements whose coefficients of $t$ and $t^2$ are multiples
of four. The additive quotient is two cyclic groups of order four; the conductor is
four times the full integer ring.

For a prime $q$ other than two and five, all irreducible factors have degree equal to
the order modulo five of $q$ times the sign character modulo four. The factors are
distinct and their degrees sum to four. At two there is one prime with ramification
index and residue degree both two. The power polynomial instead reduces to a fourth
power of a linear factor. The polynomial of $t$ is Eisenstein at five.

Source: Paul Pollack, [Not Always Buried Deep](https://www.pollack-math.net/NABDofficial.pdf#page=51),
Chapter 1, Exercises 16 and 20, pp. 38–39. The Cayley change of variables and a
cyclotomic splitting criterion are posed as exercises. The order, conductor and local
calculations for the fifth case are derived here. -/
public theorem fifth_cayley_transform_order_in_the_real_twentieth_cyclotomic_field :
    let O := 𝓞 (CyclotomicField 20 ℚ)
    ∃ z : O,
      IsPrimitiveRoot z 20 ∧
        ∃ s : O →ₐ[ℤ] O,
          s z = z ^ 19 ∧
            let F := s.equalizer (AlgHom.id ℤ O)
            ∃ b : Module.Basis (Fin 4) ℤ F,
              let t := b 1;
              let y := 4 * t - t ^ 3;
              let L := Algebra.adjoin ℤ { y }
              t.val = z + z ^ 19 ∧
                (z ^ 4 + 1) * y.val = -z ^ 5 * (z ^ 4 - 1) ∧
                  (∀ j : Fin 4, b j = t ^ j.val) ∧
                    Algebra.adjoin ℤ { t } = ⊤ ∧
                      t ^ 4 - 5 * t ^ 2 + 5 = 0 ∧
                        minpoly ℤ y = X ^ 4 - 10 * X ^ 2 + 5 ∧
                          y ^ 2 = 15 - 4 * t ^ 2 ∧
                            y ^ 3 = 40 * t - 11 * t ^ 3 ∧
                              (∀ x : F, x ∈ L ↔ 4 ∣ b.repr x 1 ∧ 4 ∣ b.repr x 2) ∧
                                Nonempty
                                    ((F ⧸ L.toSubring.toAddSubgroup) ≃+ ZMod 4 × ZMod 4) ∧
                                  (∀ x : F, (∀ w : F, x * w ∈ L) ↔ (4 : F) ∣ x) ∧
                                    (∀ q : ℕ,
                                        ∀ [Fact q.Prime],
                                          q ≠ 2 →
                                            q ≠ 5 →
                                              let d :=
                                                orderOf
                                                  (if q % 4 = 1 then (q : ZMod 5)
                                                  else -(q : ZMod 5));
                                              let f : Polynomial (ZMod q) :=
                                                (Polynomial.X (R := ZMod q)) ^ 4 -
                                                    10 * (Polynomial.X (R := ZMod q)) ^ 2 +
                                                  5;
                                              let a : Multiset (Polynomial (ZMod q)) :=
                                                UniqueFactorizationMonoid.normalizedFactors f;
                                              a.Nodup ∧
                                                (∀ g ∈ a, g.natDegree = d) ∧ a.card * d = 4) ∧
                                      let fp : ℤ[X] := X ^ 4 - 5 * X ^ 2 + 5;
                                      let P := Ideal.span ({2, t ^ 2 + t + 1} : Set F)
                                      fp.IsEisensteinAt (Ideal.span ({ 5 } : Set ℤ)) ∧
                                        fp.map (Int.castRingHom (ZMod 2)) =
                                            (X ^ 2 + X + 1) ^ 2 ∧
                                          (X ^ 4 - 10 * X ^ 2 + 5 : (ZMod 2)[X]) =
                                              (X + 1) ^ 4 ∧
                                            P.IsMaximal ∧
                                              P ^ 2 = Ideal.span ({ 2 } : Set F) ∧
                                                (∀ I : Ideal F,
                                                    I.IsPrime → (2 : F) ∈ I → I = P) ∧
                                                  Nat.card (F ⧸ P) = 4 := by
  intro O; let cycloPublic := FifthCayleyOrder.fieldCyclo;
  let residuePublic := FifthCayleyOrder.irreQ;
  refine
    ⟨z, (IsCyclotomicExtension.zeta_spec 20 ℚ K).toInteger_isPrimitiveRoot, act, ac, bas, ?_⟩;
  dsimp only;
  have E : 4 * bas 1 - (bas 1) ^ 3 = y := by
    rw [show (bas 1) ^ 3 = bas 3 from (tpow 3).symm];
    simp [y, zsmul_eq_mul]
  have PI : Ideal.span ({2, bas 1 ^ 2 + bas 1 + 1} : Set F) = RingHom.ker res :=
    principal.symm
  rw [E];
  refine
    ⟨tVal, ?_, tpow, gen, tPoly, pmin, sqI.1, sqI.2, ordChar,
      ⟨(QuotientAddGroup.quotientAddEquivOfEq kerP).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective modPair idxsur)⟩,
      conductor, fun q _ A B ↦ fullGood q A B, eisen, red2.1, red2.2, ?_, ?_, ?_, ?_⟩
  · rw [← E]; change (z ^ 4 + 1) * F.val (4 * bas 1 - (bas 1) ^ 3) = _;
    rw [map_sub, map_mul, map_ofNat, map_pow]; exact cayleyEq
  · rw [PI]; exact RingHom.ker_isMaximal_of_surjective res rsur
  · rw [PI]; exact ram
  · rw [PI]; exact onlyP
  · rw [PI, Nat.card_congr (RingHom.quotientKerEquivOfSurjective rsur).toEquiv,
      Nat.card_congr (QuadraticAlgebra.equivProd _ _), Nat.card_prod, Nat.card_zmod]

end MetaMathlibExt
