/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Matrix.Order

/-!
# Minimal dimension of a finite unitary power dilation

A unitary dilation through power $N$ recovers the first $N$ powers of a contraction after
compression to the original space. Each additional power requires another copy of the defect
space, and a truncated shift attains precisely that cost.

## Main results

* `LinearMap.isLeast_unitaryPowerDilation_dimension`: the attained minimum ambient dimension.
-/

public section

open Module WithLp
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace LinearMap

variable {E F K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- **Unitary dilation through finitely many powers.** Under the isometric embedding $J$, the
compression of $U^k$ to the embedded signal space equals $T^k$ for every $0\leq k\leq N$.

Source: E. Levy and O. M. Shalit, *Dilation theory in finite dimensions: the possible, the
impossible and the unknown*, Rocky Mountain J. Math. 44 (2014), 203–221,
[DOI](https://doi.org/10.1216/rmj-2014-44-1-203); read in
[arXiv:1012.4514v2](https://arxiv.org/pdf/1012.4514v2), Definition 1.2, p. 2. The source studies
finite-dimensional Hilbert spaces. The inner-product formulation for isometrically embedded
spaces, without finite-dimensionality or completeness, is derived here. -/
@[expose] def IsUnitaryPowerDilation (T : End ℂ E) (N : ℕ) (J : E →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K) :
    Prop := ∀ k ≤ N, ∀ x y, inner ℂ (J x) ((U.toLinearEquiv.toLinearMap ^ k) (J y)) =
      inner ℂ x ((T ^ k) y)

private theorem defect_factor [FiniteDimensional ℂ E] (T : End ℂ E)
    (ht : ∀ x, ‖T x‖ ≤ ‖x‖) : ∃ D : End ℂ E,
    (∀ x, ‖D x‖ ^ 2 = ‖x‖ ^ 2 - ‖T x‖ ^ 2) ∧
    finrank ℂ D.range = finrank ℂ (1 - T.adjoint ∘ₗ T).range := by
  classical
  let P := (1 : End ℂ E) - T.adjoint ∘ₗ T
  have he (x) : RCLike.re (inner ℂ (P x) x) = ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by
    simp [P, inner_sub_left, adjoint_inner_left, ← Complex.ofReal_pow]
  have hs : P.IsSymmetric := (LinearMap.isPositive_one (𝕜 := ℂ) (E := E)).isSymmetric.sub
    (isPositive_adjoint_comp_self T).isSymmetric
  have hp : P.IsPositive := ⟨hs, fun x ↦ (he x).symm ▸
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (ht x) 2)⟩
  let b := stdOrthonormalBasis ℂ E
  let M := toMatrixOrthonormal b
  have hM : (M P).PosSemidef := (posSemidef_toMatrix_iff b).mpr hp
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  let D := M.symm S
  have hD : P = D.adjoint ∘ₗ D := by
    apply M.injective; change M P = M (star D * D)
    simpa only [D, map_mul, map_star, M.apply_symm_apply] using hS
  refine ⟨D, fun x ↦ ?_, ?_⟩
  · rw [← he, hD, comp_apply, adjoint_inner_left, inner_self_eq_norm_sq]
  · change _ = finrank ℂ P.range
    rw [hD, range_adjoint_comp_self, finrank_range_adjoint]

-- At the kth step, the discrepancy between the next iterate and its one-step prediction is
-- orthogonal to all the first k+1 copies of E. Its kernel is the kernel of the defect factor.
private theorem dimension_lower [FiniteDimensional ℂ E] [FiniteDimensional ℂ K]
    (T D : End ℂ E) (hD : ∀ x, ‖D x‖ ^ 2 = ‖x‖ ^ 2 - ‖T x‖ ^ 2)
    (N : ℕ) (J : E →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K) (hd : T.IsUnitaryPowerDilation N J U) :
    finrank ℂ E + N * finrank ℂ D.range ≤ finrank ℂ K := by
  let V := U.toLinearEquiv.toLinearMap
  let P (k : ℕ) := (V ^ k) ∘ₗ J.toLinearMap
  let W (k : ℕ) := P (k + 1) - (P k) ∘ₗ T
  let S (k : ℕ) := ⨆ j : ℕ, ⨆ (_ : j ≤ k), (P j).range
  have incl {j k : ℕ} (hj : j ≤ k) : (P j).range ≤ S k :=
    le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  have normP (k : ℕ) (x : E) : ‖P k x‖ = ‖x‖ := by
    induction k with
    | zero => exact J.norm_map x
    | succ k ih => simpa only [P, pow_succ', comp_apply, mul_apply_eq_comp, show ∀ y, ‖V y‖ = ‖y‖
                     from U.norm_map] using ih
  have cancel (j l : ℕ) (x y : K) : inner ℂ ((V ^ j) x) ((V ^ (j + l)) y) =
      inner ℂ x ((V ^ l) y) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_add, pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
                   exact (U.inner_map_map _ _).trans ih
  have orth (k : ℕ) (hk : k < N) (j : ℕ) (hj : j ≤ k) (x y : E) :
      inner ℂ (P j x) (W k y) = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
    change inner ℂ ((V ^ j) (J x)) ((V ^ (j + l + 1)) (J y) - (V ^ (j+l)) (J (T y))) = 0
    rw [inner_sub_right, Nat.add_assoc, cancel, cancel, hd _ (by omega), hd _ (by omega),
      pow_succ, mul_apply_eq_comp, sub_self]
  have bound (k : ℕ) (hk : k ≤ N) : finrank ℂ E + k * finrank ℂ D.range ≤ finrank ℂ (S k) := by
    induction k with
    | zero =>
      have hJ : finrank ℂ (P 0).range = finrank ℂ E := finrank_range_of_inj (f := P 0) J.injective
      simpa only [Nat.zero_mul, add_zero, ← hJ] using
        (Submodule.finrank_mono (incl (le_refl 0)))
    | succ k ih =>
      have ho : S k ≤ (W k).rangeᗮ := by
        refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        exact inner_eq_zero_symm.mp (orth k hk j hj x y)
      have hdis := (W k).range.orthogonal_disjoint.symm.mono_left ho
      have hn (x) : ‖W k x‖ ^ 2 = ‖D x‖ ^ 2 := by
        have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
          (orth k hk k le_rfl (T x) x)
        have hadd : P k (T x) + W k x = P (k+1) x := add_sub_cancel _ _
        rw [hadd, normP, normP] at he
        nlinarith [hD x]
      have hker : (W k).ker = D.ker := by
        ext x
        have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hn x)
        change W k x = 0 ↔ D x = 0
        rw [← norm_eq_zero (E := K), he, norm_eq_zero]
      have hrank : finrank ℂ (W k).range = finrank ℂ D.range := by
        have h₁ := (W k).finrank_range_add_finrank_ker
        rw [hker] at h₁
        exact Nat.add_right_cancel (h₁.trans D.finrank_range_add_finrank_ker.symm)
      have hle : S k ⊔ (W k).range ≤ S (k+1) := by
        refine sup_le (iSup_le fun j ↦ iSup_le fun hj ↦ incl (by omega)) ?_
        rintro _ ⟨x, rfl⟩
        exact (S _).sub_mem (incl le_rfl (mem_range_self (P (k+1)) x))
          (incl (Nat.le_succ k) (mem_range_self (P k) (T x)))
      have he := Submodule.finrank_sup_add_finrank_inf_eq (S k) (W k).range
      rw [hdis.eq_bot, finrank_bot, add_zero, hrank] at he
      have hs := Submodule.finrank_mono hle
      have hi := ih (by omega)
      rw [Nat.succ_mul]; omega
  exact (bound N le_rfl).trans (Submodule.finrank_le _)

-- The partial shift is isometric on vectors with an empty last register. An isometric extension
-- to the whole finite space is automatically onto. Its arbitrary last column is not used during
-- the first N steps from a signal with all registers initially empty.
private theorem dilation_model [FiniteDimensional ℂ E] (T D : End ℂ E)
    (hD : ∀ x, ‖D x‖ ^ 2 = ‖x‖ ^ 2 - ‖T x‖ ^ 2) (n : ℕ) :
    let F := D.range
    let Z := PiLp 2 (fun _ : Fin (n + 1) ↦ ↥F)
    let K := WithLp 2 (E × Z)
    ∃ (J : E →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K), T.IsUnitaryPowerDilation (n + 1) J U := by
  classical
  intro F Z K
  let J : E →ₗᵢ[ℂ] K :=
    { toFun := fun x ↦ toLp 2 (x, (0 : Z))
      map_add' := by intro x y; apply (ofLp_injective 2); exact Prod.ext rfl (zero_add _).symm
      map_smul' := by intro a x; apply (ofLp_injective 2); exact Prod.ext rfl (smul_zero a).symm
      norm_map' := fun x ↦ WithLp.norm_toLp_fst 2 E Z x }
  let C : K →ₗ[ℂ] F := (PiLp.projₗ 2 (fun _ : Fin (n + 1) ↦ ↥F) (Fin.last n)).comp
    (WithLp.sndL 2 ℂ E Z).toLinearMap
  let B : K →ₗ[ℂ] K :=
    { toFun := fun w ↦ toLp 2 (T w.fst, (toLp 2 (Fin.cons (D.rangeRestrict w.fst)
        (fun i : Fin n ↦ w.snd i.castSucc)) : Z))
      map_add' := by
        intro x y; apply (ofLp_injective 2); apply Prod.ext
        · exact map_add T _ _
        · apply PiLp.ext; intro i; cases i using Fin.cases with
          | zero => exact D.rangeRestrict.map_add x.fst y.fst
          | succ i => rfl
      map_smul' := by
        intro a x; apply (ofLp_injective 2); apply Prod.ext
        · exact map_smul T _ _
        · apply PiLp.ext; intro i; cases i using Fin.cases with
          | zero => exact D.rangeRestrict.map_smul a x.fst
          | succ i => rfl }
  have hm (w : C.ker) : ‖B w.val‖ = ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖B w.val‖ ^ 2 = ‖w.val‖ ^ 2
    rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i ↦ ‖w.val.snd i‖ ^ 2)]
    change ‖T w.val.fst‖ ^ 2 + (‖D w.val.fst‖ ^ 2 + ∑ i : Fin n, ‖w.val.snd i.castSucc‖ ^ 2) = _
    have hz : w.val.snd (Fin.last n) = 0 := w.property
    rw [hz, norm_zero, zero_pow (by decide), add_zero, hD]; ring
  let L : C.ker →ₗᵢ[ℂ] K := { B.comp C.ker.subtype with norm_map' := hm }
  let U := LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.surjective_of_injective (f := L.extend.toLinearMap) L.extend.injective)
  let V := U.toLinearEquiv.toLinearMap
  have step (w : K) (hw : w.snd (Fin.last n) = 0) : V w = B w :=
    L.extend_apply ⟨w, hw⟩
  have orbit (k : ℕ) (hk : k ≤ n + 1) (y : E) :
      ((V ^ k) (J y)).fst = (T ^ k) y ∧
        ∀ i : Fin (n + 1), k ≤ i.val → ((V ^ k) (J y)).snd i = 0 := by
    induction k with
    | zero => exact ⟨rfl, fun _ _ ↦ rfl⟩
    | succ k ih =>
      obtain ⟨hfst, htail⟩ := ih (by omega)
      have hlast := htail (Fin.last n) (by change k ≤ n; omega)
      rw [pow_succ' V, mul_apply_eq_comp, step _ hlast, pow_succ' T, mul_apply_eq_comp]
      refine ⟨congrArg T hfst, ?_⟩
      intro i hi; cases i using Fin.cases with
      | zero => exact (Nat.not_succ_le_zero k hi).elim
      | succ j => exact htail j.castSucc (Nat.le_of_succ_le_succ hi)
  refine ⟨J, U, fun k hk x y ↦ ?_⟩
  change inner ℂ (toLp 2 (x, (0 : Z))) ((V ^ k) (J y)) = _
  rw [WithLp.prod_inner_apply]
  simp only [inner_zero_left, add_zero]
  change inner ℂ x ((V ^ k) (J y)).fst = _
  exact congrArg (inner ℂ x) (orbit k hk y).1

private theorem transport_dilation (T : End ℂ E) (N : ℕ) (J : E →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K)
    (hd : T.IsUnitaryPowerDilation N J U) (e : K ≃ₗᵢ[ℂ] F) :
    ∃ (J' : E →ₗᵢ[ℂ] F) (U' : F ≃ₗᵢ[ℂ] F), T.IsUnitaryPowerDilation N J' U' := by
  let V := (e.symm.trans U).trans e
  refine ⟨e.toLinearIsometry.comp J, V, fun k hk x y ↦ ?_⟩
  have iter (j : ℕ) (z : K) : (V.toLinearEquiv.toLinearMap ^ j) (e z) =
      e ((U.toLinearEquiv.toLinearMap ^ j) z) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      change e (U (e.symm (e _))) = _
      rw [e.symm_apply_apply]; rfl
  change inner ℂ (e (J x)) ((V.toLinearEquiv.toLinearMap ^ k) (e (J y))) = _
  rw [iter, e.inner_map_map, hd k hk]

/-- **Least dimension of a finite unitary power dilation.** Let $T$ be a contraction on a
finite-dimensional complex Hilbert space $H$, and $N\geq1$. Among the finite-dimensional spaces
admitting a unitary whose first $N$ powers compress to the corresponding powers of $T$, the
least dimension is $\dim H+N\operatorname{rank}(I-T^*T)$.

Source: E. Levy and O. M. Shalit, *Dilation theory in finite dimensions: the possible, the
impossible and the unknown*, Rocky Mountain J. Math. 44 (2014), 203–221,
[DOI](https://doi.org/10.1216/rmj-2014-44-1-203); read in
[arXiv:1012.4514v2](https://arxiv.org/pdf/1012.4514v2), Theorem 1.3, p. 2,
and Corollary 2.2, p. 4. The rank of $I-T^*T$ equals the dimension of the range of its positive
square root, the source's defect dimension. -/
theorem isLeast_unitaryPowerDilation_dimension [FiniteDimensional ℂ E] (T : End ℂ E)
    (ht : ∀ x, ‖T x‖ ≤ ‖x‖) (N : ℕ) (hN : 0 < N) :
    IsLeast {m : ℕ | ∃ (J : E →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m))
      (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)),
      T.IsUnitaryPowerDilation N J U} (finrank ℂ E + N * finrank ℂ (1 - T.adjoint ∘ₗ T).range) := by
  classical
  obtain ⟨D, he, hr⟩ := defect_factor T ht
  constructor
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    obtain ⟨J, U, hd⟩ := dilation_model T D he n
    let F := D.range
    let Z := PiLp 2 (fun _ : Fin (n+1) ↦ ↥F)
    let K := WithLp 2 (E × Z)
    have hdim : finrank ℂ K = finrank ℂ E + (n+1) * finrank ℂ (1 - T.adjoint ∘ₗ T).range := by
      rw [(WithLp.linearEquiv 2 ℂ (E × Z)).finrank_eq, Module.finrank_prod,
        (WithLp.linearEquiv 2 ℂ (Fin (n+1) → ↥F)).finrank_eq, Module.finrank_pi_fintype]
      simp [F, hr]
    let b := (stdOrthonormalBasis ℂ K).reindex (finCongr hdim)
    exact transport_dilation T _ J U hd b.repr
  · rintro m ⟨J, U, hd⟩
    have h := dimension_lower T D he N J U hd
    rwa [hr, finrank_euclideanSpace_fin] at h

end LinearMap
