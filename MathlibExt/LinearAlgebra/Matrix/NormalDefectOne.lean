/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral

/-!
# Normal defect one

A one-coordinate normal completion constrains the self-commutator to two eigendirections.
The projected equation tests whether the remaining entries of the border can be chosen.
-/

namespace Matrix.NormalDefect

open Matrix Complex

variable {ι : Type*} [Fintype ι]

private abbrev V (ι : Type*) := ι → ℂ
private abbrev M (ι : Type*) := Matrix ι ι ℂ
private abbrev ip (u v : V ι) := star u ⬝ᵥ v
private abbrev outer (u : V ι) := vecMulVec u (star u)
private abbrev commutator (A : M ι) := Aᴴ * A - A * Aᴴ
private abbrev J (u v : V ι) [DecidableEq ι] := (1 : M ι) - outer u - outer v

/-- **Normal defect one.** The matrix is not normal, but it is the leading principal block of a
normal matrix obtained by adding one row and one column.

Source: D. S. Kaliuzhnyi-Verbovetskyi, I. M. Spitkovsky and H. J. Woerdeman, *Matrices with
normal defect one*, Operators and Matrices 3 (2009), no. 3, 401–438,
[DOI](https://doi.org/10.7153/oam-03-24), read in
[arXiv:0903.0090v1, p. 1](https://arxiv.org/pdf/0903.0090v1#page=1). -/
@[expose] public def HasNormalDefectOne (A : Matrix ι ι ℂ) : Prop :=
  Aᴴ * A ≠ A * Aᴴ ∧ ∃ B : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ,
    B.toBlocks₁₁ = A ∧ Bᴴ * B = B * Bᴴ

private lemma ip_star (u v : V ι) : ip u v = star (ip v u) := star_dotProduct _ _
private lemma ip_adjoint (A : M ι) (u v : V ι) : ip u (Aᴴ *ᵥ v) = star (ip v (A *ᵥ u)) := by
  unfold ip; rw [dotProduct_mulVec, vecMul_conjTranspose, star_star, star_dotProduct]

private lemma border (A : M ι) : HasNormalDefectOne A ↔ commutator A ≠ 0 ∧
    ∃ x y : V ι, ∃ z : ℂ, commutator A = outer x - outer y ∧
      Aᴴ *ᵥ x - A *ᵥ y = star z • x - z • y := by
  classical
  let C (x : V ι) : Matrix ι Unit ℂ := of fun i _ ↦ x i
  let T (z : ℂ) : Matrix Unit Unit ℂ := of fun _ _ ↦ z
  have eq (x y : V ι) (z : ℂ) : let B := fromBlocks A (C x) (C y)ᴴ (T z)
      Bᴴ * B = B * Bᴴ ↔ commutator A = outer x - outer y ∧
        Aᴴ *ᵥ x - A *ᵥ y = star z • x - z • y := by
    dsimp only; rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
      conjTranspose_conjTranspose, fromBlocks_inj]
    have prod (v : V ι) : C v * (C v)ᴴ = outer v := by
      ext i j; simp [C, Matrix.mul_apply, vecMulVec_apply]
    rw [prod, prod]
    constructor
    · rintro ⟨diag, off, -, -⟩
      refine ⟨sub_eq_sub_iff_add_eq_add.mpr (diag.trans (add_comm ..)), ?_⟩
      ext i; have e := congrFun (congrFun off i) ()
      change (Aᴴ *ᵥ x) i - (A *ᵥ y) i = star z * x i - z * y i
      simp [C, T, Matrix.mul_apply, mulVec, dotProduct, mul_comm] at e ⊢; linear_combination e
    · rintro ⟨d, off⟩; have diag : Aᴴ * A + outer y = A * Aᴴ + outer x := by
        exact (sub_eq_sub_iff_add_eq_add.mp d).trans (add_comm ..)
      have tr := congrArg trace d
      simp only [trace_sub, trace_mul_comm Aᴴ A, sub_self, trace_vecMulVec] at tr
      have top : Aᴴ * C x + C y * T z = A * C y + C x * (T z)ᴴ := by
        ext i k; have e := congrFun off i
        simp [C, T, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul, mulVec,
          dotProduct, mul_comm] at e ⊢
        linear_combination e
      refine ⟨diag, top, ?_, ?_⟩
      · simpa [conjTranspose_add, conjTranspose_mul, add_comm] using congrArg conjTranspose top
      · ext i j; simp [C, T, Matrix.mul_apply, mul_comm, dotProduct] at tr ⊢; linear_combination -tr
  constructor
  · rintro ⟨hn, B, hA, hB⟩
    let x (i : ι) := B (Sum.inl i) (Sum.inr ())
    let y (i : ι) := star (B (Sum.inr ()) (Sum.inl i))
    let z := B (Sum.inr ()) (Sum.inr ())
    have BE : B = fromBlocks A (C x) (C y)ᴴ (T z) := by
      ext (i|i) (j|j)
      · exact congrFun (congrFun hA i) j
      · rfl
      · simp [C, y]
      · rfl
    rw [BE] at hB; exact ⟨sub_ne_zero.mpr hn, x, y, z, (eq x y z).mp hB⟩
  · rintro ⟨hn, x, y, z, d, off⟩
    exact ⟨sub_ne_zero.mp hn, fromBlocks A (C x) (C y)ᴴ (T z), rfl, (eq x y z).mpr ⟨d, off⟩⟩

private lemma abs_prod (a : ℂ) : a * star a = (‖a‖ ^ 2 : ℝ) := by
  rw [Complex.sq_norm]; exact Complex.mul_conj a

-- In the two-dimensional eigenspace, the second border column is a phase times the
-- swapped conjugate of the first. The positive gap makes the divisions below legitimate.
private lemma swap_phase (a b c e : ℂ) (d : ℝ) (hd : 0 < d)
    (h₁ : ‖a‖ ^ 2 - ‖c‖ ^ 2 = d) (h₂ : ‖e‖ ^ 2 - ‖b‖ ^ 2 = d)
    (h₃ : a * star b = c * star e) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ c = η * star b ∧ e = η * star a ∧ ‖a‖ ^ 2 - ‖b‖ ^ 2 = d := by
  have h := congrArg norm h₃; simp only [norm_mul, norm_star] at h
  have sq := congrArg (· ^ 2) h; simp only [mul_pow] at sq
  have diff : d * (‖c‖ ^ 2 - ‖b‖ ^ 2) = 0 := by linear_combination -sq + ‖b‖ ^ 2 * h₁ - ‖c‖ ^ 2 * h₂
  have cb := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left hd.ne')
  have ea : ‖e‖ = ‖a‖ := by nlinarith [norm_nonneg e, norm_nonneg a]
  have an : a ≠ 0 := by intro h; subst a; simp at h₁; nlinarith [sq_nonneg ‖c‖]
  have en : e ≠ 0 := by intro h; rw [h, norm_zero] at ea; exact an (norm_eq_zero.mp ea.symm)
  let η := e / star a
  have hn : ‖η‖ = 1 := by simp [η, ea, norm_ne_zero_iff.mpr an]
  have e' : e = η * star a := by exact (div_mul_cancel₀ _ (star_ne_zero.mpr an)).symm
  have c' : c = η * star b := by
    apply (mul_right_cancel₀ (star_ne_zero.mpr en)); rw [← h₃]
    rw [mul_assoc, mul_comm (star b), ← mul_assoc]; congr 1
    change a = (e / star a) * star e
    rw [div_mul_eq_mul_div, eq_div_iff (star_ne_zero.mpr an), abs_prod, abs_prod, ea]
  exact ⟨η, hn, c', e', by linarith⟩

private lemma hcomm (A : M ι) : (commutator A).IsHermitian := by
  change (_ - _)ᴴ = _; simp

private lemma trcomm (A : M ι) : (commutator A).trace = 0 := by
  rw [trace_sub, trace_mul_comm, sub_self]

-- A traceless nonzero Hermitian matrix cannot have rank one.
private lemma rank_two (A : M ι) (h : HasNormalDefectOne A) : (commutator A).rank = 2 := by
  classical
  obtain ⟨hn, x, y, z, dec, -⟩ := (border A).mp h
  have up : (commutator A).rank ≤ 2 := by
    rw [dec]
    exact (rank_sub_le _ _).trans (Nat.add_le_add (rank_vecMulVec_le ..) (rank_vecMulVec_le ..))
  let ls := (hcomm A).eigenvalues
  let s := Finset.univ.filter fun i ↦ ls i ≠ 0
  have card : s.card = (commutator A).rank := by
    rw [(hcomm A).rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have sum : ∑ i ∈ s, ls i = 0 := by
    have h : ∑ i, ls i = 0 := by
      have h := (hcomm A).trace_eq_sum_eigenvalues.symm.trans (trcomm A)
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h)
    simpa only [s, Finset.sum_filter_ne_zero] using h
  by_contra ne
  have le : s.card ≤ 1 := by omega
  have mem (i) (hi : ls i ≠ 0) : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  apply hn; apply (hcomm A).eigenvalues_eq_zero_iff.mp; funext i; by_contra hi
  have si : s = {i} := by ext j; simp only [Finset.mem_singleton]; exact ⟨fun hj ↦
      Finset.card_le_one.mp le j hj i (mem i hi), fun e ↦ e ▸ mem i hi⟩
  rw [si, Finset.sum_singleton] at sum; exact hi sum

-- A spectral frame describes the two unit eigenvectors of the self-commutator. The criterion
-- below is established for each such frame, not just one choice of phases.
private structure Frame (A : M ι) (d : ℝ) (u v : V ι) : Prop where
  pos : 0 < d
  uu : ip u u = 1
  vv : ip v v = 1
  uv : ip u v = 0
  dec : commutator A = (d : ℂ) • (outer u - outer v)

private lemma spectral (A : M ι) (rank : (commutator A).rank = 2) :
    ∃ d u v, Frame A d u v := by
  classical
  let H := hcomm A
  let l := H.eigenvalues
  let s := Finset.univ.filter fun i ↦ l i ≠ 0
  have card : s.card = 2 := by
    rw [← rank, H.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  obtain ⟨a, b, ne, hs⟩ := Finset.card_eq_two.mp card
  have nz (j) : l j ≠ 0 ↔ j = a ∨ j = b := by
    have := Finset.ext_iff.mp hs j; simpa [s] using this
  have sum : ∑ i, l i = 0 := by
    have h := H.trace_eq_sum_eigenvalues.symm.trans (trcomm A)
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h)
  have pair : ∀ j, l j = (if j = a then l a else 0) + (if j = b then l b else 0) := by
    intro j; by_cases ha : j = a
    · subst j; simp [ne]
    by_cases hb : j = b
    · subst j; simp [ne.symm]
    simp [ha, hb, show l j = 0 from not_not.mp (fun h ↦ ((nz j).mp h).elim ha hb)]
  have lb : l b = -l a := by
    conv_lhs at sum => arg 2; ext i; rw [pair i]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at sum
    linarith
  let U := H.eigenvectorUnitary.val
  let u := U.col a
  let v := U.col b
  have on (i j) : ip (U.col i) (U.col j) = if i = j then 1 else 0 := by
    have e := congrFun (congrFun (Unitary.coe_star_mul_self H.eigenvectorUnitary) i) j
    simpa only [ip, U, Matrix.col, Matrix.transpose_apply, dotProduct, Pi.star_apply,
      Matrix.star_eq_conjTranspose, conjTranspose_apply, Matrix.mul_apply, Matrix.one_apply] using e
  have dec : commutator A = (l a : ℂ) • (outer u - outer v) := by
    rw [H.spectral_theorem, Unitary.conjStarAlgAut_apply]; ext i j
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, Function.comp_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul, Pi.star_apply]
    have es (k) : U i k * (l k : ℂ) * star (U j k) =
        (if k = a then U i a * (l a : ℂ) * star (U j a) else 0) +
        (if k = b then U i b * (l b : ℂ) * star (U j b) else 0) := by
      by_cases ha : k = a
      · subst k; simp [ne]
      by_cases hb : k = b
      · subst k; simp [ne.symm]
      simp [ha, hb, show l k = 0 from not_not.mp (fun h ↦ ((nz k).mp h).elim ha hb)]
    change (∑ k, U i k * (l k : ℂ) * star (U j k)) = _
    conv_lhs => arg 2; ext k; rw [es k]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change _ = (l a : ℂ) * (U i a * star (U j a) - U i b * star (U j b))
    rw [lb]; push_cast; ring
  have ha := (nz a).mpr (Or.inl rfl)
  rcases lt_or_gt_of_ne ha with h | h
  · refine ⟨-l a, v, u, neg_pos.mpr h, by simp [v, on], by simp [u, on],
      by simp [v, u, on, ne.symm], ?_⟩
    rw [dec]; push_cast; module
  · exact ⟨_, u, v, h, by simp [u, on], by simp [v, on], by simp [u, v, on, ne], dec⟩

private lemma ip_right_add (u x y : V ι) : ip u (x + y) = ip u x + ip u y := dotProduct_add ..
private lemma ip_right_sub (u x y : V ι) : ip u (x - y) = ip u x - ip u y := dotProduct_sub ..
private lemma ip_right_smul (u x : V ι) (c : ℂ) : ip u (c • x) = c * ip u x := by
  unfold ip; rw [dotProduct_smul, smul_eq_mul]
private lemma ip_left_smul (u x : V ι) (c : ℂ) : ip (c • u) x = star c * ip u x := by
  rw [ip_star, ip_right_smul, star_mul', ← ip_star]
private lemma ip_left_add (u x y : V ι) : ip (u + x) y = ip u y + ip x y := by
  rw [ip_star, ip_right_add, star_add, ← ip_star, ← ip_star]
private lemma outer_apply (u x : V ι) : outer u *ᵥ x = ip u x • u := by
  simpa only [op_smul_eq_smul] using vecMulVec_mulVec u (star u) x
private lemma J_apply [DecidableEq ι] (u v x : V ι) :
    J u v *ᵥ x = x - ip u x • u - ip v x • v := by
  simp only [J, sub_mulVec, one_mulVec, outer_apply]
private lemma Frame.vu {A : M ι} {d u v} (f : Frame A d u v) : ip v u = 0 := by
  rw [ip_star, f.uv, star_zero]
private lemma Frame.kerJ [DecidableEq ι] {A : M ι} {d u v} (f : Frame A d u v) :
    J u v *ᵥ u = 0 ∧ J u v *ᵥ v = 0 := by simp [J_apply, f.uu, f.vv, f.uv, f.vu]

private lemma Frame.diag {A : M ι} {d u v} (f : Frame A d u v) : ip u (A *ᵥ u) = ip v (A *ᵥ v) := by
  have e : (A * commutator A).trace = 0 := by
    rw [mul_sub, trace_sub, trace_mul_cycle' A Aᴴ A, sub_self]
  rw [f.dec, Matrix.mul_smul, trace_smul, mul_sub, trace_sub, mul_vecMulVec, mul_vecMulVec,
    trace_vecMulVec, trace_vecMulVec] at e
  change (d : ℂ) * ((A *ᵥ u) ⬝ᵥ star u - (A *ᵥ v) ⬝ᵥ star v) = 0 at e
  rw [dotProduct_comm (A *ᵥ u), dotProduct_comm (A *ᵥ v)] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by exact_mod_cast f.pos.ne'))

-- If D has rank two and D=xx*−yy*, its range is exactly span{x,y}.
private lemma in_range {D : M ι} (rank : D.rank = 2) (x y : V ι) (h : D = outer x - outer y) :
    x ∈ LinearMap.range D.mulVecLin ∧ y ∈ LinearMap.range D.mulVecLin := by
  classical
  let S := Submodule.span ℂ ({x, y} : Set (V ι))
  have xs : x ∈ S := Submodule.subset_span (by simp)
  have ys : y ∈ S := Submodule.subset_span (by simp)
  have eq : LinearMap.range D.mulVecLin = S := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨w, rfl⟩; rw [mulVecLin_apply, h, sub_mulVec, outer_apply, outer_apply]
      exact S.sub_mem (S.smul_mem _ xs) (S.smul_mem _ ys)
    · change Module.finrank ℂ S ≤ D.rank; rw [rank]
      have bound := finrank_span_le_ncard (R := ℂ) ({x, y} : Set (V ι)) (by simp)
      exact bound.trans (by simpa using Set.ncard_insert_le x ({y} : Set _))
  rw [eq]; exact ⟨xs, ys⟩

private lemma necessary [DecidableEq ι] {A : M ι} {d u v} (f : Frame A d u v)
    (hn : HasNormalDefectOne A) : ∃ a b : ℂ, ‖a‖ ^ 2 - ‖b‖ ^ 2 = d ∧
      J u v *ᵥ (Aᴴ *ᵥ (a • u + b • v)) = J u v *ᵥ (A *ᵥ (star b • u + star a • v)) := by
  have rk := rank_two A hn
  obtain ⟨-, x, y, z, dec, off⟩ := (border A).mp hn
  have range := in_range rk x y dec
  have decomp (w : V ι) (hw : w ∈ LinearMap.range (commutator A).mulVecLin) :
      w = ip u w • u + ip v w • v := by
    suffices h : J u v *ᵥ w = 0 by rw [J_apply, sub_sub, sub_eq_zero] at h; exact h
    obtain ⟨k, rfl⟩ := hw
    have e : (commutator A) *ᵥ k = (d : ℂ) • (ip u k • u - ip v k • v) := by
      rw [f.dec, smul_mulVec, sub_mulVec, outer_apply, outer_apply]
    simp only [mulVecLin_apply, e, mulVec_smul, mulVec_sub, f.kerJ.1, f.kerJ.2, smul_zero, sub_zero]
  let a := ip u x; let b := ip v x; let c := ip u y; let e := ip v y
  have dx : x = a • u + b • v := decomp _ range.1
  have dy : y = c • u + e • v := decomp _ range.2
  have coef (i j : V ι) := congrArg (fun D : M ι ↦ ip i (D *ᵥ j)) (f.dec.symm.trans dec)
  have co (i j : V ι) : (d : ℂ) * (ip u j * ip i u - ip v j * ip i v) =
      star (ip j x) * ip i x - star (ip j y) * ip i y := by
    have h := coef i j
    simp only [smul_mulVec, sub_mulVec, outer_apply, ip_right_smul, ip_right_sub] at h
    rw [← ip_star x j, ← ip_star y j]; exact h
  have h₁ : ‖a‖ ^ 2 - ‖c‖ ^ 2 = d := by
    have h := co u u
    simp only [f.uu, f.vu, f.uv, zero_mul, sub_zero, mul_one] at h
    change (d : ℂ) = star a * a - star c * c at h
    rw [mul_comm (star a), mul_comm (star c), abs_prod, abs_prod] at h; exact_mod_cast h.symm
  have h₂ : ‖e‖ ^ 2 - ‖b‖ ^ 2 = d := by
    have h := co v v
    simp only [f.vv, f.uv, f.vu, zero_mul, zero_sub, mul_neg, mul_one] at h
    change -(d : ℂ) = star b * b - star e * e at h
    rw [mul_comm (star b), mul_comm (star e), abs_prod, abs_prod] at h
    have h' : -d = ‖b‖ ^ 2 - ‖e‖ ^ 2 := by exact_mod_cast h
    linarith
  have cross : a * star b = c * star e := by
    have h := co u v; simp only [f.uu, f.uv, f.vv, zero_mul, mul_zero, sub_self] at h
    exact (mul_comm ..).trans ((sub_eq_zero.mp h.symm).trans (mul_comm ..))
  obtain ⟨η, hη, hc, he, diff⟩ := swap_phase a b c e d f.pos h₁ h₂ cross
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (star η) (n := 2) (by decide)
  have tnorm : ‖t‖ = 1 := by
    have h := congrArg norm ht; simp only [norm_pow, norm_star, hη] at h; nlinarith [norm_nonneg t]
  have te : t * η = star t := by
    apply mul_left_cancel₀ (show t ≠ 0 by intro h; simp [h] at tnorm)
    rw [← mul_assoc, ← sq, ht, mul_comm (star η), abs_prod, abs_prod, tnorm, hη]
  have x0 : J u v *ᵥ x = 0 := by
    rw [dx, mulVec_add, mulVec_smul, mulVec_smul, f.kerJ.1, f.kerJ.2]; simp
  have y0 : J u v *ᵥ y = 0 := by
    rw [dy, mulVec_add, mulVec_smul, mulVec_smul, f.kerJ.1, f.kerJ.2]; simp
  have pr := congrArg (fun w ↦ J u v *ᵥ w) off
  simp only [mulVec_sub, mulVec_smul, x0, y0, smul_zero, sub_zero, sub_eq_zero] at pr
  refine ⟨t * a, t * b, by simpa [norm_mul, tnorm] using diff, ?_⟩
  have tx : t • x = (t * a) • u + (t * b) • v := by rw [dx, smul_add, smul_smul, smul_smul]
  have ty : t • y = star (t * b) • u + star (t * a) • v := by
    rw [dy, hc, he, smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, te,
      star_mul', star_mul']
  rw [← tx, ← ty, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, pr]

private lemma sufficient [DecidableEq ι] {A : M ι} {d u v} (f : Frame A d u v)
    (rk : (commutator A).rank = 2) {a b : ℂ} (diff : ‖a‖ ^ 2 - ‖b‖ ^ 2 = d)
    (pr : J u v *ᵥ (Aᴴ *ᵥ (a • u + b • v)) = J u v *ᵥ (A *ᵥ (star b • u + star a • v))) :
    HasNormalDefectOne A := by
  let x := a • u + b • v
  let y := star b • u + star a • v
  have ab : a * star a - b * star b = (d : ℂ) := by rw [abs_prod, abs_prod]; exact_mod_cast diff
  apply (border A).mpr; refine ⟨fun h ↦ by rw [h, rank_zero] at rk; omega, x, y, ?_⟩
  let w := Aᴴ *ᵥ x - A *ᵥ y
  let c := ip u w
  let z := (b * c + a * star c) / (d : ℂ)
  have dz : (d : ℂ) ≠ 0 := by exact_mod_cast f.pos.ne'
  have first : c = star z * a - z * star b := by
    dsimp only [z]; simp only [star_div₀, star_add, star_mul', star_star,
      show star (d : ℂ) = d from Complex.conj_ofReal _]; field_simp [dz]; linear_combination -c * ab
  have second : ip v w = -star c := by
    dsimp only [w, c, x, y]
    simp only [ip_right_sub, mulVec_add, mulVec_smul, ip_right_add, ip_right_smul, ip_adjoint,
      star_sub, star_add, star_mul', star_star, f.diag]; ring
  refine ⟨z, ?_, ?_⟩
  · rw [f.dec]; ext i j
    simp only [outer, vecMulVec_apply, Matrix.sub_apply, Matrix.smul_apply, Pi.star_apply,
      smul_eq_mul, x, y, Pi.add_apply, Pi.smul_apply, star_add, star_mul', star_star]
    linear_combination -(u i * star (u j) - v i * star (v j)) * ab
  · change w = _
    have h : J u v *ᵥ w = 0 := by
      change J u v *ᵥ (Aᴴ *ᵥ x - A *ᵥ y) = 0; rw [mulVec_sub, sub_eq_zero]; exact pr
    rw [J_apply, sub_sub, sub_eq_zero] at h
    have snd : -star c = star z * b - z * star a := by rw [first]; simp [star_mul']
    calc w = c • u + (-star c) • v := by simpa only [second] using h
         _ = _ := by rw [snd, first]; dsimp [x, y]; module

private lemma frame_of_eigen {A : M ι} {d : ℝ} {u v : V ι} (rk : (commutator A).rank = 2)
    (hd : 0 < d) (hu : ip u u = 1) (hv : ip v v = 1)
    (eu : commutator A *ᵥ u = (d : ℂ) • u) (ev : commutator A *ᵥ v = -(d : ℂ) • v) :
    Frame A d u v := by
  classical
  let D := commutator A
  have herm : Dᴴ = D := hcomm A
  have sym (i j : V ι) : ip i (D *ᵥ j) = ip (D *ᵥ i) j := by
    rw [← herm, ip_adjoint, ← ip_star, herm]
  have dn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have uv : ip u v = 0 := by
    have h := sym u v; change ip u (commutator A *ᵥ v) = ip (commutator A *ᵥ u) v at h
    rw [eu, ev, ip_left_smul, ip_right_smul, show star (d : ℂ) = d from Complex.conj_ofReal _] at h
    apply (mul_eq_zero.mp (show (d : ℂ) * ip u v = 0 by linear_combination -h / 2)).resolve_left dn
  have vu : ip v u = 0 := by rw [ip_star, uv, star_zero]
  let S := Submodule.span ℂ ({u, v} : Set (V ι))
  have mem (t : ℂ) (w : V ι) (ht : t ≠ 0) (he : D *ᵥ w = t • w) : w ∈ LinearMap.range D.mulVecLin :=
    ⟨t⁻¹ • w, by rw [mulVecLin_apply, mulVec_smul, he, inv_smul_smul₀ ht]⟩
  have eq : S = LinearMap.range D.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr; rintro w (rfl | h)
      · exact mem _ _ dn eu
      · obtain rfl := Set.mem_singleton_iff.mp h; exact mem _ _ (neg_ne_zero.mpr dn) ev
    · change D.rank ≤ Module.finrank ℂ S; rw [show D.rank = 2 from rk]
      have li : LinearIndependent ℂ ![u, v] := by
        apply linearIndependent_fin2.mpr; change v ≠ 0 ∧ ∀ a : ℂ, a • v ≠ u
        constructor
        · intro h; rw [h] at hv; simp [ip] at hv
        · intro a h; have g := congrArg (ip u) h
          rw [ip_right_smul, uv, hu, mul_zero] at g; exact zero_ne_one g
      have e := finrank_span_eq_card li
      have pair : Set.range ![u, v] = ({u, v} : Set (V ι)) := Matrix.range_cons_cons_empty ..
      rw [pair, Fintype.card_fin] at e; exact e.ge
  refine ⟨hd, hu, hv, uv, ?_⟩
  apply Matrix.ext_iff_mulVec.mpr; intro w
  have hw : D *ᵥ w ∈ S := eq ▸ (show D *ᵥ w ∈ LinearMap.range D.mulVecLin from ⟨_, rfl⟩)
  obtain ⟨a, b, rep⟩ := Submodule.mem_span_pair.mp hw
  have ac := congrArg (ip u) rep; have bc := congrArg (ip v) rep
  simp only [ip_right_add, ip_right_smul, hu, hv, uv, vu, mul_zero, mul_one,
    zero_add, add_zero] at ac bc
  rw [sym, eu, ip_left_smul, show star (d : ℂ) = d from Complex.conj_ofReal _] at ac
  rw [sym, ev, ip_left_smul, star_neg, show star (d : ℂ) = d from Complex.conj_ofReal _] at bc
  rw [← rep, ac, bc, smul_mulVec, sub_mulVec, outer_apply, outer_apply]; module

/-- **Normal defect one: projected vector criterion.** A finite complex matrix has a normal
completion by one new coordinate, but is not itself normal, precisely under the following
conditions. Let $D=A^*A-AA^*$. Then $D$ has rank two, and for every choice of unit eigenvectors
$u,v$ at $d,-d$, with $d>0$, there are $a,b\in\mathbb C$ such that $|a|^2-|b|^2=d$ and
$PA^*(au+bv)=PA(\overline b\,u+\overline a\,v)$, where $P=I-uu^*-vv^*$.

Source: D. S. Kaliuzhnyi-Verbovetskyi, I. M. Spitkovsky and H. J. Woerdeman, *Matrices with
normal defect one*, Operators and Matrices 3 (2009), no. 3, 401–438,
[DOI](https://doi.org/10.7153/oam-03-24),
read in [arXiv:0903.0090v1, Theorem 2.3(i), p. 5](https://arxiv.org/pdf/0903.0090v1#page=5),
equations (2.11)–(2.13). No parametrization of all completions is asserted. -/
public theorem hasNormalDefectOne_iff_projected [DecidableEq ι] (A : Matrix ι ι ℂ) :
    HasNormalDefectOne A ↔ (Aᴴ * A - A * Aᴴ).rank = 2 ∧
      ∀ (d : ℝ) (u v : ι → ℂ), 0 < d → star u ⬝ᵥ u = 1 → star v ⬝ᵥ v = 1 →
        (Aᴴ * A - A * Aᴴ) *ᵥ u = (d : ℂ) • u → (Aᴴ * A - A * Aᴴ) *ᵥ v = -(d : ℂ) • v →
        ∃ a b : ℂ, ‖a‖ ^ 2 - ‖b‖ ^ 2 = d ∧
          let P := 1 - vecMulVec u (star u) - vecMulVec v (star v)
          P *ᵥ (Aᴴ *ᵥ (a • u + b • v)) = P *ᵥ (A *ᵥ (star b • u + star a • v)) := by
  constructor
  · intro h; exact ⟨rank_two A h, fun _ _ _ hd hu hv eu ev ↦
      necessary (frame_of_eigen (rank_two A h) hd hu hv eu ev) h⟩
  · rintro ⟨rk, sol⟩; obtain ⟨d, u, v, f⟩ := spectral A rk
    have eu : commutator A *ᵥ u = (d : ℂ) • u := by
      rw [f.dec, smul_mulVec, sub_mulVec, outer_apply, outer_apply, f.uu, f.vu]; simp
    have ev : commutator A *ᵥ v = -(d : ℂ) • v := by
      rw [f.dec, smul_mulVec, sub_mulVec, outer_apply, outer_apply, f.uv, f.vv]; simp
    obtain ⟨a, b, diff, pr⟩ := sol d u v f.pos f.uu f.vv eu ev
    exact sufficient f rk diff pr

end Matrix.NormalDefect
