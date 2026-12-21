/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Differentiating the Moore–Penrose inverse along a constant-rank path

A fixed family of column combinations spans the moving range near the base point. Its Gram
inverse gives a continuous full-rank factorization there. An exact two-matrix difference
identity then allows us to take difference quotients without differentiating singular vectors.
-/

public section

open Filter Topology Module
open scoped Matrix Matrix.Norms.Elementwise

namespace Matrix
namespace GolubPereyra

variable {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]

omit [Fintype M] in
private lemma probe (A : Matrix M N ℝ) : ∃ D : Matrix N (Fin A.rank) ℝ,
    Function.Injective (A * D).mulVec := by
  classical
  let S := LinearMap.range A.mulVecLin
  let b := finBasis ℝ S
  choose d hd using fun j : Fin A.rank ↦ (b j).prop
  let D : Matrix N (Fin A.rank) ℝ := of fun i j ↦ d j i
  refine ⟨D, mulVec_injective_iff.mpr ?_⟩
  have eq : (A * D).col = S.subtype ∘ b := funext hd
  rw [eq]; exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr S.injective_subtype)

private lemma gram_unit {B : Matrix M K ℝ} [DecidableEq K] (inj : Function.Injective B.mulVec) :
    IsUnit (Bᵀ * B).det := by
  have h : (Bᵀ * B).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self B inj
  exact (isUnit_iff_isUnit_det _).mp h.isUnit

private lemma inj_of_left {B : Matrix M K ℝ} {L : Matrix K M ℝ} [DecidableEq K] (h : L * B = 1) :
    Function.Injective B.mulVec := by
  intro u v eq
  have := congrArg (fun y ↦ L *ᵥ y) eq
  simpa only [mulVec_mulVec, h, one_mulVec] using this

omit [Fintype M] [Fintype N] in
private lemma tendsto_mul {ι : Type*} {l : Filter ι} {A : ι → Matrix M K ℝ} {B : ι → Matrix K N ℝ}
    {a : Matrix M K ℝ} {b : Matrix K N ℝ} (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b)) :
    Tendsto (fun y ↦ A y * B y) l (𝓝 (a * b)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (ha.prodMk_nhds hb)

omit [Fintype M] [Fintype N] in
private lemma tendsto_tr {ι : Type*} {l : Filter ι} {A : ι → Matrix M N ℝ} {a : Matrix M N ℝ}
    (ha : Tendsto A l (𝓝 a)) : Tendsto (fun y ↦ (A y)ᵀ) l (𝓝 aᵀ) :=
  continuous_id.matrix_transpose.continuousAt.tendsto.comp ha

private lemma tendsto_inv {ι : Type*} {l : Filter ι} [DecidableEq K] {F : ι → Matrix K K ℝ}
    {a : Matrix K K ℝ} (hf : Tendsto F l (𝓝 a)) (hu : IsUnit a.det) :
    Tendsto (fun y ↦ (F y)⁻¹) l (𝓝 a⁻¹) :=
  (continuousAt_matrix_inv a (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hu))).tendsto.comp hf

private lemma continuous_pinv {A : ℝ → Matrix M N ℝ} {x : ℝ} (ha : ContinuousAt A x)
    (hr : ∀ᶠ y in 𝓝 x, (A y).rank = (A x).rank) : ContinuousAt (fun y ↦ (A y).moorePenrose) x := by
  classical
  obtain ⟨D, inj⟩ := probe (A x)
  let F (y : ℝ) := A y * D
  let G (y : ℝ) := (F y)ᵀ * F y
  let L (y : ℝ) := (G y)⁻¹ * (F y)ᵀ
  let C (y : ℝ) := L y * A y
  let H (y : ℝ) := C y * (C y)ᵀ
  let R (y : ℝ) := (C y)ᵀ * (H y)⁻¹
  have f : ContinuousAt F x := tendsto_mul ha tendsto_const_nhds
  have g : ContinuousAt G x := tendsto_mul (tendsto_tr f) f
  have ux : IsUnit (G x).det := gram_unit inj
  have l : ContinuousAt L x := tendsto_mul (tendsto_inv g ux) (tendsto_tr f)
  have c : ContinuousAt C x := tendsto_mul l ha
  have h : ContinuousAt H x := tendsto_mul c (tendsto_tr c)
  have left (y) (uy : IsUnit (G y).det) : L y * F y = 1 := by
    simpa only [L, Matrix.mul_assoc] using nonsing_inv_mul (G y) uy
  have right (y) (uy : IsUnit (G y).det) : C y * D = 1 := by
    simpa only [C, Matrix.mul_assoc, F] using left y uy
  have hu (y) (uy : IsUnit (G y).det) : IsUnit (H y).det := by
    have injT : Function.Injective ((C y)ᵀ).mulVec := inj_of_left (L := Dᵀ) (by
      simpa only [transpose_mul, transpose_one] using congrArg Matrix.transpose (right y uy))
    simpa only [transpose_transpose, H] using gram_unit injT
  have r : ContinuousAt R x := tendsto_mul (tendsto_tr c) (tendsto_inv h (hu x ux))
  apply (show ContinuousAt (fun y ↦ R y * L y) x from tendsto_mul r l).congr
  have gu : ∀ᶠ y in 𝓝 x, IsUnit (G y).det := by
    simpa only [isUnit_iff_ne_zero, Function.comp_apply, id_eq] using
      (continuous_id.matrix_det.continuousAt.comp g).eventually_ne (isUnit_iff_ne_zero.mp ux)
  filter_upwards [gu, hr] with y uy hy
  have lf := left y uy
  have cr : C y * R y = 1 := by
    simpa only [R, H, ← Matrix.mul_assoc] using mul_nonsing_inv (H y) (hu y uy)
  have same : LinearMap.range (F y).mulVecLin = LinearMap.range (A y).mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · change LinearMap.range (A y * D).mulVecLin ≤ _
      rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range ..
    · change (A y).rank ≤ _; rw [hy, LinearMap.finrank_range_of_inj (inj_of_left lf)]
      simp
  have fc : F y * C y = A y := by
    ext i j; have mem : (A y).col j ∈ LinearMap.range (F y).mulVecLin := by
      rw [same, range_mulVecLin]; exact Submodule.subset_span (Set.mem_range_self j)
    obtain ⟨v, hv⟩ := mem
    change ((F y) *ᵥ ((L y) *ᵥ (A y).col j)) i = (A y).col j i
    change F y *ᵥ v = _ at hv; rw [← hv, mulVec_mulVec v, lf, one_mulVec]
  have ax : A y * (R y * L y) = F y * L y := by
    calc
      _ = (F y * C y) * (R y * L y) := by rw [fc]
      _ = F y * ((C y * R y) * L y) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [cr, Matrix.one_mul]
  have xa : (R y * L y) * A y = R y * C y := Matrix.mul_assoc ..
  apply IsMoorePenroseInverse.eq_moorePenrose
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ax, Matrix.mul_assoc]; exact fc
  · rw [xa]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (C y) (R y), cr, Matrix.one_mul]
  · rw [ax]; simp only [L, G, transpose_mul, transpose_nonsing_inv, transpose_transpose,
      Matrix.mul_assoc]
  · rw [xa]; simp only [R, H, transpose_mul, transpose_nonsing_inv, transpose_transpose,
      Matrix.mul_assoc]

-- Wedin’s difference identity (Koliha, Theorem 1.2, p. 155) uses different base points. It
-- contains no small-error remainder and does not need a rank assumption.
private lemma difference [DecidableEq M] [DecidableEq N] (A B : Matrix M N ℝ) :
    let X := A.moorePenrose
    let Y := B.moorePenrose
    Y - X = -(Y * (B - A) * X) + Y * Yᵀ * (B - A)ᵀ * (1 - A * X) +
      (1 - Y * B) * (B - A)ᵀ * Xᵀ * X := by
  intro X Y
  obtain ⟨axa, xax, axsym, xasym⟩ := isMoorePenroseInverse_moorePenrose A
  obtain ⟨byb, yby, bysym, ybsym⟩ := isMoorePenroseInverse_moorePenrose B
  change A * X * A = A at axa; change X * A * X = X at xax
  change B * Y * B = B at byb; change Y * B * Y = Y at yby
  change (A * X)ᵀ = A * X at axsym; change (X * A)ᵀ = X * A at xasym
  change (B * Y)ᵀ = B * Y at bysym; change (Y * B)ᵀ = Y * B at ybsym
  have a0 : Aᵀ * (1 - A * X) = 0 := by
    have e := congrArg Matrix.transpose axa
    rw [transpose_mul, axsym] at e; rw [Matrix.mul_sub, Matrix.mul_one, e, sub_self]
  have b0 : (1 - Y * B) * Bᵀ = 0 := by
    have e := congrArg Matrix.transpose byb
    rw [Matrix.mul_assoc, transpose_mul, ybsym] at e
    rw [Matrix.sub_mul, Matrix.one_mul, e, sub_self]
  have yId : Y * Yᵀ * Bᵀ = Y := by
    rw [Matrix.mul_assoc, ← transpose_mul, bysym, ← Matrix.mul_assoc, yby]
  have xId : Aᵀ * Xᵀ * X = X := by
    rw [← transpose_mul, xasym, xax]
  have first : Y * Yᵀ * (B - A)ᵀ * (1 - A * X) = Y * (1 - A * X) := by
    rw [transpose_sub, Matrix.mul_sub _ Bᵀ Aᵀ, Matrix.sub_mul, yId,
      Matrix.mul_assoc _ Aᵀ, a0, Matrix.mul_zero, sub_zero]
  have last : (1 - Y * B) * (B - A)ᵀ * Xᵀ * X = -((1 - Y * B) * X) := by
    rw [transpose_sub, Matrix.mul_sub, b0, zero_sub, Matrix.neg_mul, Matrix.neg_mul]
    simp only [Matrix.mul_assoc, xId]
  rw [first, last]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc]; abel

end GolubPereyra

open GolubPereyra in
/-- **Golub–Pereyra derivative of the Moore–Penrose inverse.** Let a real rectangular matrix
path have derivative $E$ at $x$ and constant rank on a neighborhood of $x$.
Write $A=A(x)$, $X=A^+$, and $E=A'(x)$. The derivative of the pseudoinverse path at $x$ is
$-XEX+XX^{\mathsf T}E^{\mathsf T}(I-AX)+(I-XA)E^{\mathsf T}X^{\mathsf T}X$.

Source: J. J. Koliha, *Continuity and differentiability of the Moore-Penrose inverse in
$C^*$-algebras*, Math. Scand. 88 (2001), 154–160, DOI 10.7146/math.scand.a-14320,
[publisher PDF](https://journals.msp.org/mscand/article/download/885/884/916),
Theorem 2.1 (2.1), p. 158, and Corollary 2.3, p. 159, attributing the finite matrix result
to Golub and Pereyra, Theorem 4.3. The corollary treats nonzero square matrices; the
rectangular and zero-rank cases are derived here. -/
theorem hasDerivAt_moorePenrose_of_locallyConstant_rank {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] {A : ℝ → Matrix M N ℝ} {E : Matrix M N ℝ} {x : ℝ}
    (ha : HasDerivAt A E x) (hr : ∀ᶠ y in 𝓝 x, (A y).rank = (A x).rank) :
    let B := A x
    let X := B.moorePenrose
    HasDerivAt (fun y ↦ (A y).moorePenrose)
      (-(X * E * X) + X * Xᵀ * Eᵀ * (1 - B * X) + (1 - X * B) * Eᵀ * Xᵀ * X) x := by
  intro B X
  let P (y) := (A y).moorePenrose
  have hp : Tendsto P (𝓝[≠] x) (𝓝 X) := (continuous_pinv ha.continuousAt hr).tendsto.mono_left
    nhdsWithin_le_nhds
  have hn := ha.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  have e := ha.tendsto_slope
  apply hasDerivAt_iff_tendsto_slope.mpr
  have one := tendsto_const_nhds (x := (1 : Matrix N N ℝ)) (f := 𝓝[≠] x)
  have lim := ((tendsto_mul (tendsto_mul hp e) (tendsto_const_nhds (x := X))).neg.add
    (tendsto_mul (tendsto_mul (tendsto_mul hp (tendsto_tr hp)) (tendsto_tr e))
      (tendsto_const_nhds (x := 1 - B * X)))).add
    (tendsto_mul (tendsto_mul (tendsto_mul (one.sub (tendsto_mul hp hn))
      (tendsto_tr e)) (tendsto_const_nhds (x := Xᵀ))) (tendsto_const_nhds (x := X)))
  apply lim.congr'; filter_upwards with y
  simp only [slope_def_module, transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, ← smul_neg, ← smul_add]
  exact congrArg ((y - x)⁻¹ • ·) (difference B (A y)).symm

end Matrix
