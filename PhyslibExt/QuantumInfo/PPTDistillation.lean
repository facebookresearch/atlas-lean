/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Channels.Dual

/-!
# Fidelity of one-shot PPT distillation

## i. The channel and effect problems

Bob's partial transpose is taken in the computational basis on the input and on the output. A
PPT operation is trace preserving and completely positive before and after this conjugation.

## ii. Attainment

The dual of an admissible channel gives a feasible effect. In the opposite direction the effect
can be realized by preparing the maximally entangled state or its normalized orthogonal
complement. The singleton target is treated separately.
-/

noncomputable section
open Matrix Set
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace PhyslibExt.QuantumInfo.PPTDistillation

/-- Complex square matrices. -/
private abbrev M (i : Type*) := Matrix i i ℂ
/-- Hermitian matrices in the Loewner order. -/
private abbrev H (i : Type*) := HermitianMat i ℂ
variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
/-- Bob's partial transpose, as a complex-linear map. -/
private def pt (A B : Type*) : MatrixMap (A × B) (A × B) ℂ where
  toFun X := of fun i j ↦ X (i.1, j.2) (j.1, i.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private lemma pt_apply (X : M (A × B)) (a c : A) (b d : B) :
    pt A B X (a, b) (c, d) = X (a, d) (c, b) := rfl
private lemma pt_kron : MatrixMap.kron (MatrixMap.id A ℂ)
    (Matrix.transposeLinearEquiv B B ℂ ℂ).toLinearMap = pt A B := by
  ext X ⟨a, b⟩ ⟨c, d⟩; rw [MatrixMap.kron_def]
  simp [pt_apply, MatrixMap.id, Matrix.single, Matrix.transposeLinearEquiv, ite_and]
omit [Fintype A] [Fintype B] in
private lemma pt_one : pt A B (1 : M (A × B)) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩; by_cases e : a = c <;> by_cases f : b = d <;>
    simp [pt_apply, Matrix.one_apply, Prod.mk.injEq, e, f, eq_comm]
omit [DecidableEq A] [DecidableEq B] in
private lemma pt_trace (X : M (A × B)) : (pt A B X).trace = X.trace := rfl
omit [DecidableEq A] [DecidableEq B] in
private lemma pt_pair (X Y : M (A × B)) : ((pt A B X) * Y).trace = (X * (pt A B Y)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, pt_apply]
  apply Finset.sum_congr rfl; intro a _
  conv_lhs => rw [Finset.sum_comm]; enter [2, c]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private lemma pt_star (X : M (A × B)) : (pt A B X)ᴴ = pt A B Xᴴ := rfl
/-- Entry permutation on the real vector space of Hermitian matrices. -/
private def hpt : H (A × B) →ₗ[ℝ] H (A × B) where
  toFun F := ⟨pt A B F.mat, by change (pt A B F.mat)ᴴ = _; rw [pt_star, F.H.eq]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- A channel's conjugate by the two partial transposes. -/
private abbrev twist (L : MatrixMap (A × B) (C × D) ℂ) : MatrixMap (A × B) (C × D) ℂ :=
  (pt C D).comp (L.comp (pt A B))
omit [DecidableEq C] [DecidableEq D] in
private lemma twist_TP (L : CPTPMap (A × B) (C × D)) : (twist L.map).IsTracePreserving :=
  fun X ↦ (pt_trace _).trans ((L.TP _).trans (pt_trace X))
private lemma twist_dual (L : MatrixMap (A × B) (C × D) ℂ) : (twist L).dual = twist L.dual := by
  apply MatrixMap.dual_unique; intro X Y
  change ((pt C D (L (pt A B X))) * Y).trace = (X * pt A B (L.dual (pt C D Y))).trace
  rw [pt_pair, MatrixMap.Dual.trace_eq, pt_pair]

/-- **Completely PPT-preserving channels.** A physical channel is admitted if conjugating it by
partial transposition on Bob's input and output still gives a completely positive map.

Source: E. M. Rains, *A semidefinite program for distillable entanglement*, read in
[arXiv:quant-ph/0008047v2, p. 4, class $C_\Gamma$](https://arxiv.org/pdf/quant-ph/0008047v2#page=4).
-/
@[expose] public def IsCompletelyPPT (Λ : CPTPMap (A × B) (C × D)) : Prop :=
  let gi := MatrixMap.kron (MatrixMap.id A ℂ) (Matrix.transposeLinearEquiv B B ℂ ℂ).toLinearMap
  let go := MatrixMap.kron (MatrixMap.id C ℂ) (Matrix.transposeLinearEquiv D D ℂ ℂ).toLinearMap
  MatrixMap.IsCompletelyPositive (go.comp (Λ.map.comp gi))
private lemma ppt_iff (Λ : CPTPMap (A × B) (C × D)) : IsCompletelyPPT Λ ↔
    (twist Λ.map).IsCompletelyPositive := by unfold IsCompletelyPPT; simp only [pt_kron]

variable (K : ℕ) [NeZero K]
/-- Joint output basis. -/
private abbrev out := Fin K × Fin K
/-- Normalized maximally entangled projector on the two target factors. -/
private abbrev bell := (MState.pure (Ket.MES (Fin K))).m
/-- Swap on the two target factors. -/
private def swap : M (out K) := of fun i j ↦ if i = j.swap then 1 else 0
private lemma bell_pt : pt (Fin K) (Fin K) (bell K) = (K : ℂ)⁻¹ • swap K := by
  ext ⟨a, b⟩ ⟨c, d⟩; change (MState.pure (Ket.MES (Fin K))).m (a, d) (c, b) = _
  rw [MState.pure_apply]; simp only [Ket.MES, Ket.apply]; split_ifs <;>
    simp_all [swap, Matrix.smul_apply, Prod.mk.injEq, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt, eq_comm]
omit [NeZero K] in
private lemma swap_sq : swap K * swap K = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [swap, Matrix.mul_apply, Matrix.one_apply, Prod.mk.injEq, ite_and]
omit [NeZero K] in
private lemma swap_H : (swap K).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [swap, conjTranspose_apply, Prod.mk.injEq, eq_comm, and_comm]
omit [NeZero K] in
private lemma swap_sign_pos : (1 + swap K).PosSemidef ∧ (1 - swap K).PosSemidef := by
  have one (S : M (out K)) (hs : S.IsHermitian) (sq : S * S = 1) : (1 + S).PosSemidef := by
    have z := posSemidef_conjTranspose_mul_self (1 + S)
    have eq : (1 / 2 : ℝ) • ((1 + S)ᴴ * (1 + S)) = 1 + S := by
      simp only [conjTranspose_add, conjTranspose_one, hs.eq, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, sq]; ext i j; simp [Complex.real_smul]; ring
    rw [← eq]; exact z.smul (by norm_num : 0 ≤ (1 / 2 : ℝ))
  constructor
  · exact one _ (swap_H K) (swap_sq K)
  · simpa only [sub_eq_add_neg] using one (-(swap K)) (swap_H K).neg (by simp [swap_sq])
private lemma bell_bounds :
    -((K : ℝ)⁻¹ • (1 : H (out K))) ≤ hpt (MState.pure (Ket.MES (Fin K))).M ∧
    hpt (MState.pure (Ket.MES (Fin K))).M ≤ (K : ℝ)⁻¹ • (1 : H (out K)) := by
  have pos := swap_sign_pos K
  have e : (hpt (MState.pure (Ket.MES (Fin K))).M).mat = (K : ℝ)⁻¹ • swap K := by
    change pt _ _ (bell K) = _; rw [bell_pt]; ext i j; simp [Complex.real_smul]
  have t : 0 ≤ (K : ℝ)⁻¹ := by positivity
  constructor
  · apply sub_nonneg.mp; apply HermitianMat.zero_le_iff.mpr
    rw [HermitianMat.mat_sub, e, HermitianMat.mat_neg, HermitianMat.mat_smul, HermitianMat.mat_one,
      sub_neg_eq_add, ← smul_add, add_comm]; exact pos.1.smul t
  · apply sub_nonneg.mp; apply HermitianMat.zero_le_iff.mpr
    rw [HermitianMat.mat_sub, e, HermitianMat.mat_smul, HermitianMat.mat_one, ← smul_sub]
    exact pos.2.smul t

/-- The four operator inequalities on the distillation effect. -/
private def feasible (K : ℕ) (F : H (A × B)) :=
  0 ≤ F ∧ F ≤ 1 ∧ -((K : ℝ)⁻¹ • (1 : H (A × B))) ≤ hpt F ∧ hpt F ≤ (K : ℝ)⁻¹ • 1
private lemma upper (Λ : CPTPMap (A × B) (out K)) (ok : IsCompletelyPPT Λ) (ρ : MState (A × B)) :
    ∃ F : H (A × B), feasible K F ∧ ((Λ ρ).m * bell K).trace.re = (ρ.m * F.mat).trace.re := by
  let phi := (MState.pure (Ket.MES (Fin K))).M
  let F := Λ.dual phi
  let Ξ : CPTPMap (A × B) (out K) :=
    {toLinearMap := twist Λ.map, cp := (ppt_iff Λ).mp ok, TP := twist_TP Λ}
  have eq : hpt F = Ξ.dual (hpt phi) := by
    apply HermitianMat.ext
    change pt A B (Λ.map.dual (bell K)) = (twist Λ.map).dual (pt _ _ (bell K)); rw [twist_dual]; rfl
  have f01 := CPTPMap.dual.PTP_POVM Λ
    ⟨(MState.pure (Ket.MES (Fin K))).nonneg, (MState.pure (Ket.MES (Fin K))).le_one⟩
  have bounds := bell_bounds K; have l := ContinuousOrderHomClass.map_monotone Ξ.dual bounds.1
  have u := ContinuousOrderHomClass.map_monotone Ξ.dual bounds.2
  -- A positive unital adjoint preserves the scalar endpoints of the swap interval.
  have one : Ξ.dual ((K : ℝ)⁻¹ • (1 : H (out K))) = (K : ℝ)⁻¹ • (1 : H (A × B)) := by
    apply HermitianMat.ext; change Ξ.map.dual ((K : ℝ)⁻¹ • (1 : M (out K))) = _
    have un : Ξ.map.dual 1 = 1 := Ξ.TP.dual
    simp [un]
  refine ⟨F, ⟨f01.1, f01.2, ?_, ?_⟩,
    congrArg Complex.re (MatrixMap.Dual.trace_eq Λ.map ρ.m (bell K))⟩
  · rw [eq]; simpa [one] using l
  · rw [eq]; simpa [one] using u

/-- The complex-linear measure-and-prepare summand $X\mapsto\operatorname{tr}(XF)P$. -/
private def mp (F : M A) (P : M B) : MatrixMap A B ℂ where
  toFun X := (X * F).trace • P
  map_add' _ _ := by rw [Matrix.add_mul, Matrix.trace_add, add_smul]
  map_smul' _ _ := by rw [Matrix.smul_mul, Matrix.trace_smul, smul_smul]; rfl
omit [Fintype B] [DecidableEq B] in
private lemma mp_choi (F : M A) (P : M B) : (mp F P).choi_matrix = P ⊗ₖ Fᵀ := by
  ext ⟨a, i⟩ ⟨b, j⟩; change ((single i j (1 : ℂ) * F).trace • P) a b = _
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single, kroneckerMap_apply, ite_and, mul_comm]
omit [DecidableEq B] in
private lemma mp_cp (F : M A) (P : M B) (hf : F.PosSemidef) (hp : P.PosSemidef) :
    (mp F P).IsCompletelyPositive := by
  classical
  apply (MatrixMap.choi_PSD_iff_CP_map _).mpr; rw [mp_choi]
  exact hp.PosSemidef_kronecker hf.transpose
omit [DecidableEq B] in
private lemma cp_add {L R : MatrixMap A B ℂ} (hl : L.IsCompletelyPositive)
    (hr : R.IsCompletelyPositive) :
    MatrixMap.IsCompletelyPositive (L + R) := by
  apply (MatrixMap.choi_PSD_iff_CP_map _).mpr
  exact ((MatrixMap.choi_PSD_iff_CP_map _).mp hl).add ((MatrixMap.choi_PSD_iff_CP_map _).mp hr)
omit [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
private lemma twist_mp (F : M (A × B)) (P : M (C × D)) :
    twist (mp F P) = mp (pt A B F) (pt C D P) := by
  apply LinearMap.ext; intro X; change pt C D (((pt A B X) * F).trace • P) = _
  rw [map_smul, pt_pair]; rfl
omit [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
private lemma twist_add (L R : MatrixMap (A × B) (C × D) ℂ) :
    twist (L + R) = twist L + twist R := by
  apply LinearMap.ext; intro X; exact map_add (pt C D) _ _
omit [DecidableEq B] in
private lemma prep_tp (F : M A) (P Q : M B) (hp : P.trace = 1) (hq : Q.trace = 1) :
    MatrixMap.IsTracePreserving (mp F P + mp (1 - F) Q) := by
  intro X; change ((X * F).trace • P + (X * (1 - F)).trace • Q).trace = X.trace
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hp, hq, Matrix.mul_sub,
    Matrix.mul_one, Matrix.trace_sub]; simp

/-- Normalized orthogonal complement of the maximally entangled direction, for $K>1$. -/
private def rest : M (out K) := (((K : ℂ) ^ 2 - 1)⁻¹) • (1 - bell K)
omit [NeZero K] in
private lemma inv_rest_pos (hk : 1 < K) : 0 ≤ ((K : ℂ) ^ 2 - 1)⁻¹ := by
  have h : (1 : ℝ) < K := by exact_mod_cast hk
  have e := Complex.zero_le_real.mpr (inv_nonneg.mpr (show 0 ≤ (K : ℝ) ^ 2 - 1 by nlinarith))
  push_cast at e; exact e
private lemma rest_pos (hk : 1 < K) : (rest K).PosSemidef :=
  (HermitianMat.zero_le_iff.mp (sub_nonneg.mpr (MState.pure (Ket.MES (Fin K))).le_one)).smul
    (inv_rest_pos K hk)
private lemma rest_tr (hk : 1 < K) : (rest K).trace = 1 := by
  have h : (1 : ℝ) < K := by exact_mod_cast hk
  have hsq : (K : ℝ) ^ 2 - 1 > 0 := by nlinarith
  have e : ((K : ℂ) ^ 2 - 1) ≠ 0 := by
    have he := Complex.ofReal_ne_zero.mpr hsq.ne'; push_cast at he; exact he
  rw [rest, Matrix.trace_smul, Matrix.trace_sub, (MState.pure (Ket.MES (Fin K))).tr',
    Matrix.trace_one]
  rw [show Fintype.card (out K) = K ^ 2 by simp [out, pow_two]]; push_cast; exact inv_mul_cancel₀ e
private lemma bell_idem : bell K * bell K = bell K := MState.pure_mul_self _
private lemma rest_bell : rest K * bell K = 0 := by
  rw [rest, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, bell_idem, sub_self, smul_zero]

private lemma scalar_split (hk : 1 < K) (t z : ℂ) (S : M (out K)) :
    z • ((K : ℂ)⁻¹ • S) + ((t - z) / ((K : ℂ) ^ 2 - 1)) • (1 - (K : ℂ)⁻¹ • S) =
    ((t / K + z) / (K + 1)) • ((1 / 2 : ℂ) • (1 + S)) +
      ((t / K - z) / (K - 1)) • ((1 / 2 : ℂ) • (1 - S)) := by
  have k0 : (K : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne K
  have k1 : (K : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hk))
  have kp : (K : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero K)
  have k2 : (K : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show (K : ℂ) ^ 2 - 1 = (K - 1) * (K + 1) by ring]; exact mul_ne_zero k1 kp
  ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp; ring

private lemma realize (hk : 1 < K) (F : H (A × B)) (hf : feasible K F) (ρ : MState (A × B)) :
    ∃ Λ : CPTPMap (A × B) (out K), IsCompletelyPPT Λ ∧
      ((Λ ρ).m * bell K).trace.re = (ρ.m * F.mat).trace.re := by
  let Z := pt A B F.mat; let r : ℂ := (K : ℂ)⁻¹
  let L : MatrixMap (A × B) (out K) ℂ := mp F.mat (bell K) + mp (1 - F.mat) (rest K)
  have cp : L.IsCompletelyPositive := cp_add
     (mp_cp _ _ (HermitianMat.zero_le_iff.mp hf.1) (MState.pure _).psd)
    (mp_cp _ _ (HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hf.2.1)) (rest_pos K hk))
  let Λ : CPTPMap (A × B) (out K) :=
    {toLinearMap := L, cp := cp, TP := prep_tp _ _ _ (MState.pure _).tr' (rest_tr K hk)}
  have scalar : (K : ℝ)⁻¹ • (1 : M (A × B)) = r • 1 := by ext i j; simp [r, Complex.real_smul]
  have a : (r • (1 : M (A × B)) + Z).PosSemidef := by
    have h := HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hf.2.2.1)
    change (Z - -((K : ℝ)⁻¹ • (1 : M (A × B)))).PosSemidef at h
    rwa [sub_neg_eq_add, scalar, add_comm] at h
  have b : (r • (1 : M (A × B)) - Z).PosSemidef := by
    have h := HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hf.2.2.2)
    change ((K : ℝ)⁻¹ • (1 : M (A × B)) - Z).PosSemidef at h; rwa [scalar] at h
  -- These are the input weights of the symmetric and antisymmetric output blocks.
  let U := ((K : ℂ) + 1)⁻¹ • (r • (1 : M (A × B)) + Z)
  let V := ((K : ℂ) - 1)⁻¹ • (r • (1 : M (A × B)) - Z)
  let P := (1 / 2 : ℂ) • (1 + swap K); let Q := (1 / 2 : ℂ) • (1 - swap K)
  have hp : 0 ≤ ((K : ℂ) + 1)⁻¹ := by
    have h := Complex.zero_le_real.mpr (show 0 ≤ ((K : ℝ) + 1)⁻¹ by positivity)
    push_cast at h; exact h
  have hm : 0 ≤ ((K : ℂ) - 1)⁻¹ := by
    have h := Complex.zero_le_real.mpr
      (inv_nonneg.mpr (sub_nonneg.mpr (show (1 : ℝ) ≤ K by exact_mod_cast hk.le)))
    push_cast at h; exact h
  have half : 0 ≤ (1 / 2 : ℂ) := by
    have h := Complex.zero_le_real.mpr (show 0 ≤ (1 / 2 : ℝ) by norm_num); push_cast at h; exact h
  have up : U.PosSemidef := a.smul hp; have vp : V.PosSemidef := b.smul hm
  have pp : P.PosSemidef := (swap_sign_pos K).1.smul half
  have qp : Q.PosSemidef := (swap_sign_pos K).2.smul half
  -- Each summand is completely positive, not just positive on PPT states.
  have eq : twist L = mp U P + mp V Q := by
    dsimp only [L]; rw [twist_add, twist_mp, twist_mp, bell_pt]
    apply LinearMap.ext; intro X
    change (X * Z).trace • (r • swap K) + (X * pt A B (1 - F.mat)).trace • pt _ _ (rest K) =
      (X * U).trace • P + (X * V).trace • Q
    rw [map_sub, pt_one]; unfold rest; rw [map_smul, map_sub, pt_one, bell_pt]
    dsimp only [U, V, P, Q, r, Z]; simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.mul_one, smul_smul, smul_eq_mul]
    ext i j; have e := congrFun₂ (scalar_split K hk X.trace (X * pt A B F.mat).trace (swap K)) i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at e ⊢
    linear_combination e
  refine ⟨Λ, (ppt_iff Λ).mpr (show (twist L).IsCompletelyPositive by
    rw [eq]; exact cp_add (mp_cp _ _ up pp) (mp_cp _ _ vp qp)), ?_⟩
  change (((ρ.m * F.mat).trace • bell K + (ρ.m * (1 - F.mat)).trace • rest K) * bell K).trace.re = _
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, rest_bell, smul_zero, add_zero, bell_idem,
    Matrix.trace_smul, (MState.pure (Ket.MES (Fin K))).tr']; simp

private lemma single_target (ρ : MState (A × B)) : ∃ Λ : CPTPMap (A × B) (out 1),
    IsCompletelyPPT Λ ∧ ((Λ ρ).m * bell 1).trace.re = 1 := by
  let L := mp (1 : M (A × B)) (bell 1)
  have cp : L.IsCompletelyPositive := mp_cp _ _ .one (MState.pure _).psd
  have tp : L.IsTracePreserving := by
    intro X; change ((X * 1).trace • bell 1).trace = X.trace
    rw [Matrix.trace_smul, Matrix.mul_one, (MState.pure (Ket.MES (Fin 1))).tr']; simp
  let Λ : CPTPMap (A × B) (out 1) := {toLinearMap := L, cp := cp, TP := tp}
  have only : pt (Fin 1) (Fin 1) (bell 1) = bell 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩; rw [pt_apply]; rw [Subsingleton.elim b d]
  refine ⟨Λ, (ppt_iff _).mpr (show (twist L).IsCompletelyPositive by
    dsimp only [L]; rw [twist_mp, pt_one, only]; exact cp), ?_⟩
  change (((ρ.m * 1).trace • bell 1) * bell 1).trace.re = 1
  rw [Matrix.mul_one, ρ.tr', one_smul, bell_idem, (MState.pure (Ket.MES (Fin 1))).tr']; rfl

omit [NeZero K] [Fintype A] [Fintype B] in
private lemma compact_feasible [Finite A] [Finite B] :
    IsCompact {F : H (A × B) | feasible K F} := by
  let := Fintype.ofFinite A; let := Fintype.ofFinite B
  let t := (K : ℝ)⁻¹ • (1 : H (A × B))
  have e : {F : H (A × B) | feasible K F}=Set.Icc 0 1 ∩ hpt ⁻¹' Set.Icc (-t) t := by
    ext F; change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _); tauto
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_Icc.preimage hpt.continuous_of_finiteDimensional)
omit [NeZero K] [Fintype A] [Fintype B] in
private lemma zero_feasible : feasible K (0 : H (A × B)) := by
  have h : 0 ≤ (K : ℝ)⁻¹ • (1 : H (A × B)) := smul_nonneg (by positivity) zero_le_one
  exact ⟨le_rfl, zero_le_one, by simpa using neg_nonpos.mpr h, by simpa using h⟩

/-- **One-shot PPT distillation, as an attained effect optimization.** The greatest overlap with
$\Phi_K$ obtainable from a bipartite state by a completely PPT-preserving channel equals the
maximum of $\operatorname{tr}(F\rho)$ over effects $0\le F\le I$ with
$-I/K\le F^\Gamma\le I/K$. The target is the normalized maximally entangled projector. All
positive integer target dimensions, including one, are allowed.

Source: E. M. Rains, *A semidefinite program for distillable entanglement*, read in
[arXiv:quant-ph/0008047v2, (3.1)–(3.3), p. 4](https://arxiv.org/pdf/quant-ph/0008047v2#page=4),
[Theorem 3.1, (3.4)–(3.5), (3.11)–(3.14), p. 5](https://arxiv.org/pdf/quant-ph/0008047v2#page=5),
and (3.15), p. 6. -/
public theorem exists_optimal_distillation (ρ : MState (A × B)) :
    let g := MatrixMap.kron (MatrixMap.id A ℂ) (Matrix.transposeLinearEquiv B B ℂ ℂ).toLinearMap
    let r := (K : ℝ)⁻¹ • (1 : Matrix (A × B) (A × B) ℂ)
    let phi := (MState.pure (Ket.MES (Fin K))).m
    ∃ t : ℝ, IsGreatest {v | ∃ Λ : CPTPMap (A × B) (Fin K × Fin K),
      IsCompletelyPPT Λ ∧ v = ((Λ ρ).m * phi).trace.re} t ∧
      IsGreatest {v | ∃ F : HermitianMat (A × B) ℂ, 0 ≤ F ∧ F ≤ 1 ∧ -r ≤ g F.mat ∧ g F.mat ≤ r ∧
        v = (ρ.m * F.mat).trace.re} t := by
  intro g r phi
  have feas (F : H (A × B)) : feasible K F ↔ 0 ≤ F ∧ F ≤ 1 ∧ -r ≤ g F.mat ∧ g F.mat ≤ r := by
    dsimp only [g]; rw [pt_kron]; rfl
  let f (F : H (A × B)) := inner ℝ ρ.M F
  obtain ⟨F, hF, best⟩ := (compact_feasible (A := A) (B := B) K).exists_isMaxOn
    (f := f) ⟨_, zero_feasible K⟩ (continuous_const.inner continuous_id).continuousOn
  let t := f F
  have least (Y : H (A × B)) (hy : feasible K Y) : (ρ.m * Y.mat).trace.re ≤ t := best hy
  have ub (Λ : CPTPMap (A × B) (out K)) (h : IsCompletelyPPT Λ) : ((Λ ρ).m * phi).trace.re ≤ t := by
    obtain ⟨Y, hy, e⟩ := upper K Λ h ρ; exact e.le.trans (least Y hy)
  obtain ⟨hp, hI, hl, hu⟩ := (feas F).mp hF
  refine ⟨t, ⟨?_, ?_⟩, ⟨⟨F, hp, hI, hl, hu, rfl⟩, ?_⟩⟩
  · by_cases k1 : K = 1
    · subst K; obtain ⟨Λ, hΛ, eq⟩ := single_target ρ
      have ft : t ≤ 1 := by
        change inner ℝ ρ.M F ≤ 1; exact (HermitianMat.inner_mono ρ.nonneg hF.2.1).trans_eq (by simp)
      exact ⟨Λ, hΛ, le_antisymm (ft.trans_eq eq.symm) (ub Λ hΛ)⟩
    · obtain ⟨Λ, hΛ, eq⟩ := realize K (by have := NeZero.ne K; omega) F hF ρ; exact ⟨Λ, hΛ, eq.symm⟩
  · rintro v ⟨Λ, h, rfl⟩; exact ub Λ h
  · rintro v ⟨Y, h₀, h₁, l, u, rfl⟩; exact least Y ((feas Y).mpr ⟨h₀, h₁, l, u⟩)

end PhyslibExt.QuantumInfo.PPTDistillation
