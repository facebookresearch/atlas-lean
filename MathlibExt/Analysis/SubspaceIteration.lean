/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import MathlibExt.LinearAlgebra.Matrix.SpectralProjectors
import Mathlib.Analysis.InnerProductSpace.Continuous
import MathlibExt.Analysis.SubspaceIteration.SpectralDecay
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Data.Fintype.Fin

/-!
# Subspace iteration

The spectral projectors in the starting condition are algebraic projectors. In particular,
they are not in general the orthogonal projectors onto the Schur flags.
-/

@[expose] public section

namespace WantedExt.Analysis.SubspaceIterationWanted

open Filter InnerProductSpace Submodule
open scoped BigOperators Topology ComplexInnerProductSpace

/-- For a square complex matrix `A`, write each vector `v` as the sum of its components in the
maximal generalized eigenspaces of `A`. The spectral projector at `μ` is the matrix sending `v`
to its `μ`-component, or to zero if `μ` is not an eigenvalue.

Sources: Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition,
SIAM, 2011, §1.8.2, equations (1.16)–(1.19). -/
noncomputable def spectralProjector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    Matrix (Fin n) (Fin n) ℂ := by
  classical
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' A
  let h : DirectSum.IsInternal f.maxGenEigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      f.independent_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top f)
  exact Matrix.toLinAlgEquiv'.symm
    (MathlibExt.LinearAlgebra.SpectralProjectors.projector f id h μ)

section Flags

variable {E : Type*} [instNorm : NormedAddCommGroup E] [instInner : InnerProductSpace ℂ E]
variable {m : ℕ}

private theorem tendsto_gramSchmidt {v : ℕ → Fin m → E} {w : Fin m → E}
    (hv : ∀ j, Tendsto (fun k ↦ v k j) atTop (𝓝 (w j))) (hw : LinearIndependent ℂ w)
    (j : Fin m) : Tendsto (fun k ↦ gramSchmidt ℂ (v k) j) atTop (𝓝 (gramSchmidt ℂ w j)) := by
  classical
  apply wellFounded_lt.induction j
  intro j ih
  simp only [gramSchmidt_def ℂ _ j, starProjection_singleton]
  refine (hv j).sub (tendsto_finsetSum _ fun i hi ↦ ?_)
  have hg := ih i (Finset.mem_Iio.mp hi)
  have hne := gramSchmidt_ne_zero i hw
  exact ((hg.inner (hv j)).div (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hg.norm.pow 2)) (by simpa using hne)).smul hg

private theorem tendsto_gramSchmidtNormed {v : ℕ → Fin m → E} {w : Fin m → E}
    (hv : ∀ j, Tendsto (fun k ↦ v k j) atTop (𝓝 (w j))) (hw : LinearIndependent ℂ w)
    (j : Fin m) : Tendsto (fun k ↦ gramSchmidtNormed ℂ (v k) j) atTop
      (𝓝 (gramSchmidtNormed ℂ w j)) := by
  have hg := tendsto_gramSchmidt hv hw j
  exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hg.norm).inv₀
    (by simpa using gramSchmidt_ne_zero j hw)).smul hg

private theorem phase_of_prefix {u : Fin m → E} (hu : Orthonormal ℂ u) {j : Fin m}
    {v : E} (hv : v ∈ span ℂ (u '' Set.Iic j)) (hn : ‖v‖ = 1)
    (ho : ∀ i < j, ⟪u i, v⟫_ℂ = 0) : ∃ c : ℂ, ‖c‖ = 1 ∧ c • u j = v := by
  classical
  let c := ⟪u j, v⟫_ℂ
  let d := v - c • u j
  have hd : d ∈ span ℂ (u '' Set.Iic j) :=
    sub_mem hv (smul_mem _ _ (subset_span (Set.mem_image_of_mem u Set.self_mem_Iic)))
  have hle : span ℂ (u '' Set.Iic j) ≤ (ℂ ∙ d)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    apply mem_orthogonal_singleton_iff_inner_left.mpr
    change ⟪u i, v - c • u j⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, orthonormal_iff_ite.mp hu]
    rcases eq_or_lt_of_le (Set.mem_Iic.mp hi) with rfl | hij
    · simp [c]
    · simp [hij.ne, ho i hij]
  have hz : d = 0 := inner_self_eq_zero.mp (mem_orthogonal_singleton_iff_inner_left.mp (hle hd))
  have he : c • u j = v := (sub_eq_zero.mp hz).symm
  refine ⟨c, ?_, he⟩
  simpa only [norm_smul, hu.norm_eq_one, mul_one, hn] using congrArg norm he

private theorem image_span_eq_of_le {u v : Fin m → E} (s : Set (Fin m))
    (hv : LinearIndependent ℂ v) (hle : span ℂ (v '' s) ≤ span ℂ (u '' s)) :
    span ℂ (v '' s) = span ℂ (u '' s) := by
  classical
  have hr (w : Fin m → E) : Set.range (fun j : s ↦ w j) = w '' s := by
    ext x
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, j.property, hj⟩, fun ⟨j, hj, he⟩ ↦ ⟨⟨j, hj⟩, he⟩⟩
  let instFiniteSpan : FiniteDimensional ℂ (span ℂ (u '' s)) :=
    FiniteDimensional.span_of_finite ℂ ((Set.toFinite s).image u)
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [← hr u, ← hr v]
  have hdim := finrank_span_eq_card (hv.comp (fun j : s ↦ (j : Fin m)) Subtype.val_injective)
  exact (finrank_range_le_card (R := ℂ) (fun j : s ↦ u j)).trans_eq hdim.symm

private theorem adapted_phase {x y : Fin m → E} (hy : LinearIndependent ℂ y)
    (ha : ∀ j, y j ∈ span ℂ (x '' Set.Iic j)) (j : Fin m) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c • gramSchmidtNormed ℂ x j = gramSchmidtNormed ℂ y j := by
  classical
  have hs (s : Set (Fin m)) (hlo : IsLowerSet s) : span ℂ (y '' s) = span ℂ (x '' s) := by
    apply image_span_eq_of_le s hy (span_le.mpr ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact span_mono (Set.image_mono (fun _ h ↦ hlo h hi)) (ha i)
  have ht := hs Set.univ isLowerSet_univ
  simp only [Set.image_univ] at ht
  have hx : LinearIndependent ℂ x := linearIndependent_iff_card_eq_finrank_span.mpr (by
    change _ = Module.finrank ℂ (span ℂ (Set.range x))
    rw [← ht]; exact (finrank_span_eq_card hy).symm)
  let u := gramSchmidtNormed ℂ x
  let v := gramSchmidtNormed ℂ y
  have hu : Orthonormal ℂ u := gramSchmidtNormed_orthonormal hx
  have hv : Orthonormal ℂ v := gramSchmidtNormed_orthonormal hy
  have he : span ℂ (v '' Set.Iic j) = span ℂ (u '' Set.Iic j) := by
    simpa only [u, v, span_gramSchmidtNormed, span_gramSchmidt_Iic] using hs _ (IsLowerSet.Iic j)
  have hj : v j ∈ span ℂ (u '' Set.Iic j) := by
    rw [← he]
    exact subset_span (Set.mem_image_of_mem v Set.self_mem_Iic)
  apply phase_of_prefix hu hj (hv.norm_eq_one j)
  intro i hi
  have he' : span ℂ (v '' Set.Iio j) = span ℂ (u '' Set.Iio j) := by
    simpa only [u, v, span_gramSchmidtNormed, span_gramSchmidt_Iio] using hs _ (IsLowerSet.Iio j)
  have hu' : u i ∈ span ℂ (v '' Set.Iio j) := by
    rw [he']
    exact subset_span (Set.mem_image_of_mem u hi)
  have hle : span ℂ (v '' Set.Iio j) ≤ (ℂ ∙ v j)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨r, hr, rfl⟩
    exact mem_orthogonal_singleton_iff_inner_left.mpr (hv.inner_eq_zero (ne_of_lt hr))
  exact mem_orthogonal_singleton_iff_inner_left.mp (hle hu')

private theorem phase_limit_of_adapted {x y : ℕ → Fin m → E} {v q : Fin m → E}
    (hq : Orthonormal ℂ q) (hv : LinearIndependent ℂ v)
    (hlim : ∀ j, Tendsto (fun k ↦ y k j) atTop (𝓝 (v j)))
    (hy : ∀ k j, y k j ∈ span ℂ (x k '' Set.Iic j))
    (hvq : ∀ j, v j ∈ span ℂ (q '' Set.Iic j)) (j : Fin m) :
    ∃ c : ℕ → ℂ, (∀ k, ‖c k‖ = 1) ∧
      Tendsto (fun k ↦ c k • gramSchmidtNormed ℂ (x k) j) atTop (𝓝 (q j)) := by
  classical
  have hqg : gramSchmidtNormed ℂ q = q := by
    funext i
    simp [gramSchmidtNormed, gramSchmidt_of_orthogonal ℂ hq.2, hq.norm_eq_one]
  obtain ⟨a, ha, hav⟩ := adapted_phase hv hvq j
  rw [hqg] at hav
  have hli : ∀ᶠ k in atTop, LinearIndependent ℂ (y k) :=
    (tendsto_pi_nhds.mpr hlim).eventually hv.eventually
  let c (k : ℕ) := if h : LinearIndependent ℂ (y k) then (adapted_phase h (hy k) j).choose else 1
  have hc (k : ℕ) : ‖c k‖ = 1 := by
    by_cases h : LinearIndependent ℂ (y k)
    · simpa only [c, dite_eq_left h] using (adapted_phase h (hy k) j).choose_spec.1
    · simp [c, h]
  refine ⟨fun k ↦ a⁻¹ * c k, fun k ↦ by simp [ha, hc], ?_⟩
  have h := (tendsto_gramSchmidtNormed hlim hv j).const_smul a⁻¹
  rw [← hav, inv_smul_smul₀ (norm_ne_zero_iff.mp (ha ▸ one_ne_zero))] at h
  refine h.congr' ?_
  filter_upwards [hli] with k hk
  rw [mul_smul, show c k • gramSchmidtNormed ℂ (x k) j = gramSchmidtNormed ℂ (y k) j by
    simpa only [c, dite_eq_left hk] using (adapted_phase hk (hy k) j).choose_spec.2]

end Flags

section Schur

open Matrix
open scoped Matrix

private theorem exists_schur_eigenvector {n p : ℕ} (hp : p ≤ n)
    {A Q T : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hT : T.IsUpperTriangular) (hA : A = Q * T * star Q) (j : Fin p) :
    ∃ v ∈ span ℂ (Set.range (fun r : Fin p ↦ Q.col (Fin.castLE hp r))),
      Module.End.HasEigenvector (Matrix.toLinAlgEquiv' A)
        (T (Fin.castLE hp j) (Fin.castLE hp j)) v := by
  classical
  let e := Fin.castLE hp
  let B := T.submatrix e e
  let C := Q.submatrix id e
  have hej : Function.Injective e := Fin.castLE_injective hp
  have htri : B.IsUpperTriangular := fun i j h ↦ hT (show e j < e i from h)
  have hAQ : A * Q = Q * T := by
    rw [hA, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hQ, mul_one]
  have hAC : A * C = C * B := by
    ext r t
    change (A * Q) r (e t) = _
    rw [hAQ, Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective e hej (fun i ↦ C r i * B i t)
      (fun i ↦ Q r i * T i (e t)) ?_ (fun _ ↦ rfl)
    intro i hi
    have hn : p ≤ i.val := by
      by_contra! h
      exact hi ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    have hz : T i (e t) = 0 := hT (Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le t.isLt hn) : e t < i)
    exact mul_eq_zero_of_right _ hz
  have hr : Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' B) (B j j) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, show (Matrix.toLinAlgEquiv' B).charpoly =
      B.charpoly from Matrix.charpoly_toLin' B, B.charpoly_of_isUpperTriangular htri,
      Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  obtain ⟨w, hw⟩ := hr.exists_hasEigenvector
  have hC : Function.Injective C.mulVec := Matrix.mulVec_injective_iff.mpr <|
    (Matrix.linearIndependent_cols_of_isUnit ((Unitary.toUnits
      (⟨Q, hQ⟩ : Matrix.unitaryGroup (Fin n) ℂ)).isUnit)).comp e hej
  have hm : C *ᵥ w ∈ LinearMap.range C.mulVecLin := ⟨w, rfl⟩
  rw [Matrix.range_mulVecLin] at hm
  refine ⟨C *ᵥ w, hm, Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · change A *ᵥ (C *ᵥ w) = (B j j) • (C *ᵥ w)
    rw [Matrix.mulVec_mulVec, hAC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    exact congrArg C.mulVec hw.apply_eq_smul
  · intro h
    exact hw.2 (hC (h.trans (Matrix.mulVec_zero _).symm))

private theorem unitary_cols_orthonormal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    Orthonormal ℂ (fun j ↦ WithLp.toLp 2 (Q.col j)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ ↦ B i j)
    (Matrix.mem_unitaryGroup_iff'.mp hQ)
  simpa only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.star_apply,
    Matrix.one_apply, Matrix.col_apply, WithLp.ofLp_toLp, starRingEnd_apply, mul_comm] using he

end Schur

section ProjectedIteration

open Matrix MathlibExt.LinearAlgebra.SpectralProjectors
open scoped Matrix

private noncomputable abbrev cutProject {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (μ : Fin n → ℂ) (p : ℕ) :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < p), spectralProjector A (μ r)

private theorem component_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ν : ℂ) (w : Fin n → ℂ) :
    spectralProjector A ν *ᵥ w ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' A) ν := by
  classical
  rw [← Matrix.toLinAlgEquiv'_apply, spectralProjector, AlgEquiv.apply_symm_apply]
  exact projector_apply_mem _ id _ ν w

private theorem component_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u ν : ℂ) {w : Fin n → ℂ}
    (hw : w ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' A) ν) :
    spectralProjector A u *ᵥ w = if u = ν then w else 0 := by
  classical
  rw [← Matrix.toLinAlgEquiv'_apply, spectralProjector, AlgEquiv.apply_symm_apply]
  split_ifs with h
  · subst u
    exact projector_eq_self_of_mem _ id _ hw
  · exact projector_eq_zero_of_mem _ id _ (Ne.symm h) hw

private theorem cut_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ) (p : ℕ)
    (w : Fin n → ℂ) : cutProject A μ p *ᵥ w =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < p), spectralProjector A (μ r) *ᵥ w := by
  classical
  simp only [cutProject, ← Matrix.toLinAlgEquiv'_apply, map_sum, LinearMap.sum_apply]

private theorem unique_dominant {n m : ℕ} {μ : Fin n → ℂ}
    (hstrict : ∀ a b : Fin n, a.val < m → a < b → ‖μ b‖ < ‖μ a‖)
    {a : Fin n} (ha : a.val < m) (b : Fin n) : μ b = μ a ↔ b = a := by
  constructor
  · intro h
    rcases lt_trichotomy b a with hba | hba | hab
    · have hn := hstrict b a (lt_trans hba ha) hba
      simp [h] at hn
    · exact hba
    · have hn := hstrict a b ha hab
      simp [h] at hn
  · rintro rfl
    rfl

private theorem simple_dimension {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (hsp : (List.ofFn μ : Multiset ℂ) = A.charpoly.roots)
    (hstrict : ∀ a b : Fin n, a.val < m → a < b → ‖μ b‖ < ‖μ a‖) (a : Fin n) (ha : a.val < m) :
    Module.finrank ℂ (Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' A) (μ a)) = 1 := by
  classical
  have hc : (Matrix.toLinAlgEquiv' A).charpoly = A.charpoly := Matrix.charpoly_toLin' A
  rw [LinearMap.finrank_maxGenEigenspace_eq, hc, ← Polynomial.count_roots, ← hsp,
    Multiset.coe_count, List.count_ofFn]
  have he : Finset.univ.filter (fun b ↦ μ b = μ a) = {a} := by
    ext b
    simp [unique_dominant hstrict ha]
  rw [he, Finset.card_singleton]

private theorem cut_on_summand {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (hstrict : ∀ a b : Fin n, a.val < m → a < b → ‖μ b‖ < ‖μ a‖)
    {p : ℕ} (hp : p ≤ m) (r : Fin n) {w : Fin n → ℂ}
    (hw : w ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' A) (μ r)) :
    cutProject A μ p *ᵥ w = if r.val < p then w else 0 := by
  classical
  rw [cut_apply]
  by_cases hr : r.val < p
  · rw [ite_eq_left hr, Finset.sum_eq_single_of_mem r (by simp [hr]), component_apply A _ _ hw,
      ite_eq_left rfl]
    intro b hb hbr
    rw [component_apply A _ _ hw, ite_eq_right]
    exact fun h ↦ hbr ((unique_dominant hstrict (lt_of_lt_of_le hr hp) b).mp h)
  · rw [ite_eq_right hr]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    rw [component_apply A _ _ hw, ite_eq_right]
    intro h
    have he := (unique_dominant hstrict (lt_of_lt_of_le hb' hp) r).mp h.symm
    exact hr (he ▸ hb')

private theorem scaled_residual {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (hsp : (List.ofFn μ : Multiset ℂ) = A.charpoly.roots)
    (hstrict : ∀ a b : Fin n, a.val < m → a < b → ‖μ b‖ < ‖μ a‖) (a : Fin n) (ha : a.val < m)
    (x : Fin n → ℂ) :
    Tendsto (fun k : ℕ ↦ (μ a)⁻¹ ^ k • (A ^ k *ᵥ (x - cutProject A μ (a.val + 1) *ᵥ x)))
      atTop (𝓝 0) := by
  classical
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' A
  have hx : x ∈ ⨆ ν, f.maxGenEigenspace ν := by rw [f.iSup_maxGenEigenspace_eq_top]; trivial
  refine Submodule.iSup_induction f.maxGenEigenspace (motive := fun w ↦
    Tendsto (fun k : ℕ ↦ (μ a)⁻¹ ^ k • (A ^ k *ᵥ (w - cutProject A μ (a.val + 1) *ᵥ w)))
      atTop (𝓝 0)) hx ?_ ?_ ?_
  · intro ν w hw
    by_cases hz : w = 0
    · simp [hz]
    have hv : f.HasEigenvalue ν := Module.End.HasUnifEigenvalue.lt (by simp)
      (show f.HasUnifEigenvalue ν ⊤ from fun h ↦ hz (by simpa [h] using hw))
    have hroot := (f.hasEigenvalue_iff_isRoot_charpoly ν).mp hv
    rw [show f.charpoly = A.charpoly from Matrix.charpoly_toLin' A] at hroot
    have hm := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hroot
    rw [← hsp, Multiset.mem_coe, List.mem_ofFn'] at hm
    obtain ⟨r, rfl⟩ := hm
    rw [cut_on_summand A μ hstrict ha r hw]
    split_ifs with hr
    · simp
    · simpa only [sub_zero, ← Matrix.toLinAlgEquiv'_apply, map_pow, f] using
        f.tendsto_scaled_pow_of_mem_maxGenEigenspace (hstrict a r ha (by omega)) hw
  · simp
  · intro u v hu hv
    simpa only [Matrix.mulVec_add, add_sub_add_comm u v, smul_add, add_zero] using hu.add hv

private theorem projected_lift {n m : ℕ} (hm : m < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (μ : Fin n → ℂ) (v : Fin m → Fin n → ℂ)
    (hline : ∀ r : Fin m, Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' A)
      (μ (Fin.castLE hm.le r)) = ℂ ∙ v r)
    (X₀ : Matrix (Fin n) (Fin m) ℂ) (j : Fin m)
    (hrank : ∀ (p : ℕ) (h : p ≤ m), (cutProject A μ p * X₀.submatrix id (Fin.castLE h)).rank = p) :
    ∃ x ∈ span ℂ (X₀.col '' Set.Iic j), cutProject A μ (j.val + 1) *ᵥ x = v j := by
  classical
  let p := j.val + 1
  have hp : p ≤ m := j.isLt
  let X := X₀.submatrix id (Fin.castLE hp)
  let P := cutProject A μ p
  let S := span ℂ (Set.range (fun t : Fin p ↦ v (Fin.castLE hp t)))
  have him : LinearMap.range ((P * X).mulVecLin) ≤ S := by
    rintro _ ⟨c, rfl⟩
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    change cutProject A μ p *ᵥ (X *ᵥ c) ∈ S
    rw [cut_apply]
    apply Submodule.sum_mem
    intro r hr
    have hrp : r.val < p := (Finset.mem_filter.mp hr).2
    let t : Fin p := ⟨r.val, hrp⟩
    have he : Fin.castLE hm.le (Fin.castLE hp t) = r := Fin.ext rfl
    have hmem := component_mem A (μ r) (X *ᵥ c)
    rw [← he, hline] at hmem
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hmem
    exact hd ▸ S.smul_mem d (subset_span ⟨t, rfl⟩)
  have heq : LinearMap.range ((P * X).mulVecLin) = S := by
    apply Submodule.eq_of_le_of_finrank_le him
    change Module.finrank ℂ S ≤ (P * X).rank
    rw [show (P * X).rank = p from hrank p hp]
    have hb : Module.finrank ℂ S ≤ Fintype.card (Fin p) :=
      finrank_range_le_card (R := ℂ) (fun t : Fin p ↦ v (Fin.castLE hp t))
    simpa only [Fintype.card_fin] using hb
  have hjS : v j ∈ S := subset_span ⟨⟨j.val, Nat.lt_succ_self _⟩, rfl⟩
  obtain ⟨c, hc⟩ := heq.symm ▸ hjS
  refine ⟨X *ᵥ c, ?_, ?_⟩
  · have hmem : X *ᵥ c ∈ LinearMap.range X.mulVecLin := ⟨c, rfl⟩
    rw [Matrix.range_mulVecLin] at hmem
    apply span_mono _ hmem
    rintro _ ⟨t, rfl⟩
    exact ⟨Fin.castLE hp t, Set.mem_Iic.mpr (Fin.le_def.mpr (Nat.le_of_lt_succ t.isLt)), rfl⟩
  · exact (Matrix.mulVec_mulVec c P X).trans hc

private theorem map_prefix {V W : Type*} [instV : AddCommGroup V] [instVS : Module ℂ V]
    [instW : AddCommGroup W] [instWS : Module ℂ W] {m : ℕ} (L : V →ₗ[ℂ] W)
    {v : Fin m → V} {j : Fin m} {x : V} (hx : x ∈ span ℂ (v '' Set.Iic j)) :
    L x ∈ span ℂ ((fun t ↦ L (v t)) '' Set.Iic j) := by
  simpa only [Set.image_image] using Submodule.apply_mem_span_image_of_mem_span L hx

end ProjectedIteration

open Matrix
open scoped Matrix

/-- **Essential convergence of subspace iteration.** Let `A` be a complex square matrix and
list its eigenvalues `μ` with algebraic multiplicity in decreasing modulus. For `m < n`,
assume a strict modulus gap after each of the first `m` entries. Let `A = Q * T * star Q` be a
Schur decomposition with `Q` unitary, `T` upper triangular, and its first `m` diagonal entries
in the specified order. Suppose that for each prefix of `i ≤ m` starting columns, projecting
onto the first `i` generalized eigenspaces gives rank `i` (automatically true for `i = 0`).
Gram–Schmidt applied to the columns of `A ^ k * X₀` converges to the first `m` columns of `Q`
after multiplication by column-dependent unit-modulus phases. No diagonalizability of the
remaining spectral part is required.

Sources: Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition,
SIAM, 2011, §5.1, Algorithms 5.1–5.2 and Theorem 5.1, pp. 115–118. -/
theorem subspace_iteration_convergence
    {n m : ℕ} (hm : m < n) (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (h_spectrum : (List.ofFn μ : Multiset ℂ) = A.charpoly.roots)
    (h_order : Antitone (fun j ↦ ‖μ j‖))
    (h_gap : ∀ (j : Fin n) (hj : j.val < m),
      ‖μ ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) hm⟩‖ < ‖μ j‖)
    (Q T : Matrix (Fin n) (Fin n) ℂ)
    (h_unitary : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (h_triangular : T.IsUpperTriangular) (h_schur : A = Q * T * star Q)
    (h_diagonal : ∀ j : Fin m,
      T (Fin.castLE hm.le j) (Fin.castLE hm.le j) = μ (Fin.castLE hm.le j))
    (X₀ : Matrix (Fin n) (Fin m) ℂ) :
    let P : ℕ → Matrix (Fin n) (Fin n) ℂ := fun i ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i), spectralProjector A (μ j)
    (∀ (i : ℕ) (hi : i ≤ m), (P i * X₀.submatrix id (Fin.castLE hi)).rank = i) →
    let X : ℕ → Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦
      InnerProductSpace.gramSchmidtNormed ℂ
        (fun j ↦ WithLp.toLp 2 (fun r ↦ (A ^ k * X₀) r j))
    ∀ j : Fin m, ∃ c : ℕ → ℂ,
      (∀ k, ‖c k‖ = 1) ∧
      Filter.Tendsto (fun k ↦ c k • X k j) Filter.atTop
        (nhds (WithLp.toLp 2 (fun r ↦ Q r (Fin.castLE hm.le j)))) := by
  classical
  dsimp only
  intro hrank
  let e := Fin.castLE hm.le
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' A
  let q := fun j : Fin m ↦ Q.col (e j)
  have hs (a b : Fin n) (ha : a.val < m) (hab : a < b) : ‖μ b‖ < ‖μ a‖ :=
    (h_order (show (⟨a.val + 1, by omega⟩ : Fin n) ≤ b from hab)).trans_lt (h_gap a ha)
  have hne (j : Fin m) : μ (e j) ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (h_gap (e j) j.isLt))
  -- Each leading Schur block supplies an eigenvector in its corresponding column prefix.
  have hex (j : Fin m) : ∃ w ∈ span ℂ (q '' Set.Iic j), f.HasEigenvector (μ (e j)) w := by
    have hp : j.val + 1 ≤ m := j.isLt
    obtain ⟨w, hw, heig⟩ := exists_schur_eigenvector (hp.trans hm.le)
      h_unitary h_triangular h_schur (Fin.last j.val)
    refine ⟨w, span_mono ?_ hw, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨Fin.castLE hp t, Set.mem_Iic.mpr (Fin.le_def.mpr (Nat.le_of_lt_succ t.isLt)), rfl⟩
    · change f.HasEigenvector (T (e j) (e j)) w at heig
      rwa [h_diagonal j] at heig
  choose v hqv hev using hex
  have hli : LinearIndependent ℂ v := f.eigenvectors_linearIndependent' _ (fun a b h ↦
    Fin.castLE_injective hm.le ((unique_dominant hs b.isLt (e a)).mp h)) v hev
  have hline (j : Fin m) : f.maxGenEigenspace (μ (e j)) = ℂ ∙ v j :=
    eq_span_singleton_of_mem_of_finrank_eq_one (simple_dimension A μ h_spectrum hs (e j) j.isLt)
      (Module.End.eigenspace_le_maxGenEigenspace (hev j).1) (hev j).2
  -- The prefix rank gives a starting vector projecting exactly to each such eigenvector.
  choose u hu hproj using fun j ↦ projected_lift hm A μ v hline X₀ j hrank
  let L := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  let raw (k : ℕ) (j : Fin m) := (μ (e j))⁻¹ ^ k • (A ^ k *ᵥ u j)
  have hlim (j : Fin m) : Tendsto (fun k ↦ raw k j) atTop (𝓝 (v j)) := by
    have hz := scaled_residual A μ h_spectrum hs (e j) j.isLt (u j)
    change Tendsto (fun k : ℕ ↦ (μ (e j))⁻¹ ^ k •
      (A ^ k *ᵥ (u j - cutProject A μ (j.val + 1) *ᵥ u j))) atTop (𝓝 0) at hz
    rw [hproj j] at hz
    have hl := hz.add (tendsto_const_nhds (x := v j))
    rw [zero_add] at hl
    refine hl.congr' (Eventually.of_forall fun k ↦ ?_)
    have he : A ^ k *ᵥ v j = μ (e j) ^ k • v j := by
      rw [← Matrix.toLinAlgEquiv'_apply, map_pow]
      exact (hev j).pow_apply k
    simp only [raw, Matrix.mulVec_sub, smul_sub, he, smul_smul, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (hne j)), one_smul, sub_add_cancel]
  -- The adapted iterates converge, and Gram–Schmidt depends on the flag up to column phases.
  intro j
  apply phase_limit_of_adapted (x := fun k t ↦ L ((A ^ k * X₀).col t))
    (y := fun k t ↦ L (raw k t)) (v := fun t ↦ L (v t)) (q := fun t ↦ L (q t))
    ((unitary_cols_orthonormal h_unitary).comp e (Fin.castLE_injective hm.le))
    (hli.map' L.toLinearMap L.ker) _ _ _ j
  · intro t
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (hlim t)
  · intro k t
    apply map_prefix L.toLinearMap
    apply Submodule.smul_mem
    exact map_prefix (Matrix.toLinAlgEquiv' (A ^ k)) (hu t)
  · intro t
    exact map_prefix L.toLinearMap (hqv t)

end WantedExt.Analysis.SubspaceIterationWanted
