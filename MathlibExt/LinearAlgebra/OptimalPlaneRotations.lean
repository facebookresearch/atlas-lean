/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
import MathlibExt.Analysis.InnerProductSpace.OrthogonalNormalForm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Optimal factorization into commuting plane rotations -/

open Module Submodule
open scoped InnerProductSpace

namespace LinearIsometryEquiv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **A rotation in a plane, extended by the identity on its orthogonal complement.**
The linear isometry preserves the two-dimensional subspace $P$, has determinant one on $P$,
and fixes every vector orthogonal to $P$. This allows rotation through angle zero.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024),
[§7D, Example 7.52, p. 260](https://linear.axler.net/LADR4e.pdf#page=274), for the rotation
matrix on the real plane. Describing its planar action as a determinant-one isometry and
extending it by the identity on the orthogonal complement are part of the definition here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §5. -/
@[expose] public def IsPlanarRotationOn (R : V ≃ₗᵢ[ℝ] V) (P : Submodule ℝ V) : Prop :=
  finrank ℝ P = 2 ∧ (∃ h : ∀ x ∈ P, R x ∈ P, LinearMap.det (R.toLinearMap.restrict h) = 1) ∧
    ∀ x ∈ Pᗮ, R x = x

private abbrev disp (F : V ≃ₗᵢ[ℝ] V) : Submodule ℝ V := (1 - F.toLinearMap).range

/-- In the orthonormal pair spanning a rotation block, its determinant is `cos² θ + sin² θ`. -/
private lemma dim_det_rotation_block (T : V ≃ₗᵢ[ℝ] V) {P : Submodule ℝ V}
    (hP : ∀ x ∈ P, T x ∈ P) {u v : V} {θ : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (hspan : P = span ℝ {u, v})
    (hTu : T u = Real.cos θ • u + Real.sin θ • v)
    (hTv : T v = -Real.sin θ • u + Real.cos θ • v) :
    finrank ℝ P = 2 ∧ LinearMap.det (T.toLinearMap.restrict hP) = 1 := by
  let w : Fin 2 → V := ![u, v]
  have hon : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have hvu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm _ _).trans huv
    fin_cases i <;> fin_cases j <;> simp [w, hu, hv, huv, hvu]
  replace hspan : P = span ℝ (Set.range w) := by
    rw [hspan, show Set.range w = {u, v} from Matrix.range_cons_cons_empty _ _ _]
  subst P
  let b := Basis.span hon.linearIndependent
  let f := T.toLinearMap.restrict hP
  have h0 : f (b 0) = Real.cos θ • b 0 + Real.sin θ • b 1 := Subtype.ext (by
    simpa [b, f, w] using hTu)
  have h1 : f (b 1) = -Real.sin θ • b 0 + Real.cos θ • b 1 := Subtype.ext (by
    simpa [b, f, w] using hTv)
  refine ⟨by simp [finrank_eq_card_basis b], ?_⟩
  change LinearMap.det f = 1
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h0, h1]
  nlinarith [Real.sin_sq_add_cos_sq θ]

variable [FiniteDimensional ℝ V]

/-- A nonidentity reflection of determinant one has at least two independent negated directions. -/
private lemma plane_in_negated_subspace (K : Submodule ℝ V)
    (hdet : LinearMap.det K.reflection.toLinearMap = 1) (hne : K.reflection ≠ 1) :
    ∃ (P : Submodule ℝ V) (hP : ∀ x ∈ P, K.reflection x ∈ P),
      finrank ℝ P = 2 ∧ LinearMap.det (K.reflection.toLinearMap.restrict hP) = 1 ∧
        Disjoint P K := by
  have hdim : 2 ≤ finrank ℝ Kᗮ := by
    have h0 : finrank ℝ Kᗮ ≠ 0 := by
      intro h
      have hK : K = ⊤ := K.orthogonal_eq_bot_iff.mp (Submodule.finrank_eq_zero.mp h)
      exact hne (LinearIsometryEquiv.ext fun x => reflection_mem_subspace_eq_self (hK ▸ mem_top))
    have h1 : finrank ℝ Kᗮ ≠ 1 := by
      intro h
      norm_num [K.det_reflection, h] at hdet
    omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hdim
  let Q := span ℝ (Set.range v)
  let P := Q.map Kᗮ.subtype
  have hle : P ≤ Kᗮ := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hd : finrank ℝ P = 2 := by
    rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hv, Fintype.card_fin]
  have hneg {x : V} (hx : x ∈ P) : K.reflection x = -x :=
    reflection_mem_subspace_orthogonalComplement_eq_neg (hle hx)
  have hP : ∀ x ∈ P, K.reflection x ∈ P := fun x hx => hneg hx ▸ P.neg_mem hx
  refine ⟨P, hP, hd, ?_, K.orthogonal_disjoint.symm.mono_left hle⟩
  have heq : K.reflection.toLinearMap.restrict hP = (-1 : ℝ) • (1 : P →ₗ[ℝ] P) := by
    ext x
    simpa using hneg x.property
  simp [heq, LinearMap.det_smul, hd]

private theorem select_moving_plane (T : V ≃ₗᵢ[ℝ] V) (hdet : LinearMap.det T.toLinearMap = 1)
    (hne : T ≠ 1) : ∃ (P : Submodule ℝ V) (hP : ∀ x ∈ P, T x ∈ P),
      Module.finrank ℝ P = 2 ∧ LinearMap.det (T.toLinearMap.restrict hP) = 1 ∧
        Disjoint P (LinearMap.ker (1 - T.toLinearMap)) := by
  classical
  let K := LinearMap.ker (1 - T.toLinearMap)
  let N := LinearMap.ker (1 + T.toLinearMap)
  have hK {x : V} : x ∈ K ↔ T x = x := by
    change x - T x = 0 ↔ T x = x
    rw [sub_eq_zero, eq_comm]
  have hN {x : V} : x ∈ N ↔ T x = -x := by
    change x + T x = 0 ↔ T x = -x
    rw [eq_neg_iff_add_eq_zero, add_comm]
  have hInv : Set.MapsTo T Kᗮ Kᗮ := by
    intro x hx
    refine (mem_orthogonal _ _).mpr fun y hy => ?_
    rw [← hK.mp hy, T.inner_map_map]
    exact (mem_orthogonal _ _).mp hx y hy
  by_cases hle : Kᗮ ≤ N
  · -- The two summands of `K ⊔ Kᗮ` determine the isometry completely.
    have hT : T = K.reflection := by
      ext x
      have hx : x ∈ K ⊔ Kᗮ := by rw [sup_orthogonal_of_hasOrthogonalProjection]; exact mem_top
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
      rw [map_add, map_add, hK.mp hy, hN.mp (hle hz), reflection_mem_subspace_eq_self hy,
        reflection_mem_subspace_orthogonalComplement_eq_neg hz]
    change ∃ (P : Submodule ℝ V) (hP : ∀ x ∈ P, T x ∈ P),
      finrank ℝ P = 2 ∧ LinearMap.det (T.toLinearMap.restrict hP) = 1 ∧ Disjoint P K
    rw [hT] at hdet hne ⊢
    exact plane_in_negated_subspace K hdet hne
  · -- Some block of the moved space is not negated; a fixed line there is impossible.
    obtain ⟨_, W, _, hsup, hblock⟩ := T.exists_isRotationBlock_of_mapsTo hInv
    have hWi (i) : W i ≤ Kᗮ := (le_iSup W i).trans hsup.le
    obtain ⟨i, hi⟩ : ∃ i, ¬ W i ≤ N := not_forall.mp fun h => hle (hsup ▸ iSup_le h)
    obtain ⟨hinv, hcases⟩ := hblock i
    rcases hcases with ⟨_, ε, hε, hact⟩ | ⟨u, v, θ, _, _, hu, hv, huv, hspan, hTu, hTv⟩
    · exfalso
      apply hi
      intro x hx
      rcases hε with rfl | rfl
      · have hxK : x ∈ K := hK.mpr (by simpa using hact x hx)
        have hx0 := Submodule.disjoint_def.mp K.orthogonal_disjoint x hxK (hWi i hx)
        exact hx0 ▸ N.zero_mem
      · exact hN.mpr (by simpa using hact x hx)
    · obtain ⟨hd, hdetP⟩ := dim_det_rotation_block T (fun _ hx => hinv hx) hu hv huv hspan hTu hTv
      exact ⟨W i, fun _ hx => hinv hx, hd, hdetP, K.orthogonal_disjoint.symm.mono_left (hWi i)⟩

/-- Extend the restriction to the plane by the identity on its orthogonal complement. -/
private theorem extend_plane_action (T : V ≃ₗᵢ[ℝ] V) (P : Submodule ℝ V)
    (hP : ∀ x ∈ P, T x ∈ P) (hpd : LinearMap.det (T.toLinearMap.restrict hP) = 1) :
    ∃ F : V ≃ₗᵢ[ℝ] V, LinearMap.det F.toLinearMap = 1 ∧
      (∀ x ∈ P, F x = T x) ∧ ∀ x ∈ Pᗮ, F x = x := by
  let t : P →ₗ[ℝ] P := T.toLinearMap.restrict hP
  have ht : Function.Injective t := fun x y h ↦
    Subtype.ext (T.injective (congrArg Subtype.val h))
  let a := LinearEquiv.ofBijective t ⟨ht, LinearMap.surjective_of_injective ht⟩
  let b := a.prodCongr (LinearEquiv.refl ℝ Pᗮ)
  let e := P.prodEquivOfIsCompl Pᗮ P.isCompl_orthogonal
  let f := (e.symm.trans b).trans e
  have hf (x : P) (y : Pᗮ) : f (e (x, y)) = T x + (y : V) := by
    change e (b (e.symm (e (x, y)))) = _
    rw [e.symm_apply_apply]
    rfl
  have hnorm (z : V) : ‖f z‖ = ‖z‖ := by
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
    rw [hf]
    change ‖T x + (y : V)‖ = ‖(x : V) + (y : V)‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real (y.property _ (hP _ x.property)),
      norm_add_sq_eq_norm_sq_add_norm_sq_real (y.property _ x.property), T.norm_map]
  let F : V ≃ₗᵢ[ℝ] V := { f with norm_map' := hnorm }
  refine ⟨F, ?_, ?_, ?_⟩
  · change LinearMap.det (e.toLinearMap ∘ₗ (t.prodMap LinearMap.id) ∘ₗ e.symm.toLinearMap) = 1
    rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    exact hpd
  · intro x hx
    change f x = T x
    simpa [e] using hf ⟨x, hx⟩ 0
  · intro y hy
    change f y = y
    simpa [e] using hf 0 ⟨y, hy⟩

/-- On a finite-dimensional invariant subspace transverse to its kernel, a map is onto. -/
private theorem map_eq_self_of_invariant_disjoint_ker (f : V →ₗ[ℝ] V) (P : Submodule ℝ V)
    (hf : ∀ x ∈ P, f x ∈ P) (hd : Disjoint P f.ker) : P.map f = P := by
  have hi : Function.Injective (f.restrict hf) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hd _ x.property (congrArg Subtype.val hx))
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr hf) ?_
  intro x hx
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hi ⟨x, hx⟩
  exact ⟨y, y.property, congrArg Subtype.val hy⟩

omit [FiniteDimensional ℝ V] in
private theorem map_eq_of_agree_on (P : Submodule ℝ V) {f g : V →ₗ[ℝ] V}
    (h : ∀ x ∈ P, f x = g x) : P.map f = P.map g :=
  SetLike.coe_injective (Set.EqOn.image_eq (fun x hx => h x hx))

private theorem range_from_orthogonal_summands (P : Submodule ℝ V) (f : V →ₗ[ℝ] V) :
    f.range = P.map f ⊔ Pᗮ.map f := by
  rw [← Submodule.map_sup, P.isCompl_orthogonal.sup_eq_top, Submodule.map_top]

/-- Remove the action on a fixed-point-free invariant plane. The two displacement ranges
are complementary inside the original displacement range. -/
private theorem split_moving_plane (T : V ≃ₗᵢ[ℝ] V) (P : Submodule ℝ V)
    (hP : ∀ x ∈ P, T x ∈ P) (h2 : Module.finrank ℝ P = 2)
    (hpd : LinearMap.det (T.toLinearMap.restrict hP) = 1)
    (hfree : Disjoint P (LinearMap.ker (1 - T.toLinearMap))) :
    ∃ F S : V ≃ₗᵢ[ℝ] V, T = F * S ∧ LinearMap.det F.toLinearMap = 1 ∧
      disp F = P ∧ F.IsPlanarRotationOn P ∧ disp S ≤ Pᗮ ∧ disp S ≤ disp T ∧ P ≤ disp T ∧
      finrank ℝ (disp S) + 2 = finrank ℝ (disp T) := by
  obtain ⟨F, hdet, hFP, hFQ⟩ := extend_plane_action T P hP hpd
  have hTP : P.map T.toLinearMap = P :=
    map_eq_self_of_invariant_disjoint_ker _ _ hP (by
      rw [LinearMap.ker_eq_bot.mpr T.injective]; exact disjoint_bot_right)
  have hTQ : ∀ x ∈ Pᗮ, T x ∈ Pᗮ := by
    intro x hx
    have h : Pᗮ.map T.toLinearMap = (P.map T.toLinearMap)ᗮ := P.map_orthogonal_equiv T
    rw [← hTP, ← h]
    exact ⟨x, hx, rfl⟩
  let S := F.symm * T
  have hSP (x : V) (hx : x ∈ P) : S x = x := F.symm_apply_eq.mpr (hFP x hx).symm
  have hSQ (x : V) (hx : x ∈ Pᗮ) : S x = T x := F.symm_apply_eq.mpr (hFQ _ (hTQ x hx)).symm
  let d (U : V ≃ₗᵢ[ℝ] V) := 1 - U.toLinearMap
  have hPT : P.map (d T) = P :=
    map_eq_self_of_invariant_disjoint_ker _ _ (fun x hx ↦ P.sub_mem hx (hP x hx)) hfree
  have hPF : P.map (d F) = P.map (d T) :=
    map_eq_of_agree_on P fun x hx ↦ congrArg (x - ·) (hFP x hx)
  have hQS : Pᗮ.map (d S) = Pᗮ.map (d T) :=
    map_eq_of_agree_on Pᗮ fun x hx ↦ congrArg (x - ·) (hSQ x hx)
  have hQF : Pᗮ.map (d F) = ⊥ := by
    calc
      _ = Pᗮ.map (0 : V →ₗ[ℝ] V) := map_eq_of_agree_on _ fun x hx ↦ sub_eq_zero.mpr (hFQ x hx).symm
      _ = ⊥ := Submodule.map_zero _
  have hPS : P.map (d S) = ⊥ := by
    calc
      _ = P.map (0 : V →ₗ[ℝ] V) := map_eq_of_agree_on _ fun x hx ↦ sub_eq_zero.mpr (hSP x hx).symm
      _ = ⊥ := Submodule.map_zero _
  have hF : (d F).range = P := by rw [range_from_orthogonal_summands P, hPF, hPT, hQF, sup_bot_eq]
  have hS : (d S).range = Pᗮ.map (d T) := by
    rw [range_from_orthogonal_summands P, hPS, hQS, bot_sup_eq]
  have hT : (d T).range = P ⊔ (d S).range := by rw [range_from_orthogonal_summands P (d T), hPT, hS]
  have hle : (d S).range ≤ Pᗮ := by
    rw [hS]
    exact Submodule.map_le_iff_le_comap.mpr fun x hx ↦ Pᗮ.sub_mem hx (hTQ x hx)
  have hinv (x : V) (hx : x ∈ P) : F x ∈ P := (hFP x hx).symm ▸ hP x hx
  have hrestrict : F.toLinearMap.restrict hinv = T.toLinearMap.restrict hP :=
    LinearMap.ext fun x => Subtype.ext (hFP x x.property)
  have hplane : F.IsPlanarRotationOn P := ⟨h2, ⟨hinv, hrestrict ▸ hpd⟩, hFQ⟩
  have hsup : disp T = P ⊔ disp S := hT
  refine ⟨F, S, ?_, hdet, hF, hplane, hle, le_sup_right.trans hsup.ge,
    le_sup_left.trans hsup.ge, ?_⟩
  · ext x
    exact (F.apply_symm_apply (T x)).symm
  · have hd := P.isCompl_orthogonal.disjoint.mono_right hle
    have hr := Submodule.finrank_sup_add_finrank_inf_eq P (d S).range
    rw [hd.eq_bot, finrank_bot, add_zero, h2, ← hT, add_comm] at hr
    exact hr.symm

omit [FiniteDimensional ℝ V] in
private theorem dim_disp_one : finrank ℝ (disp (1 : V ≃ₗᵢ[ℝ] V)) = 0 := by
  have h : disp (1 : V ≃ₗᵢ[ℝ] V) = ⊥ := by
    change LinearMap.range ((1 : End ℝ V) - 1) = ⊥
    rw [sub_self, LinearMap.range_zero]
  exact (congrArg (fun U : Submodule ℝ V => finrank ℝ U) h).trans (finrank_bot ℝ V)

-- A planar factor moves vectors only in its supporting plane.
private theorem displacement_le_plane {F : V ≃ₗᵢ[ℝ] V} {P : Submodule ℝ V}
    (h : F.IsPlanarRotationOn P) : disp F ≤ P := by
  rintro _ ⟨x, rfl⟩
  rw [← P.orthogonal_orthogonal]
  apply (Pᗮ.mem_orthogonal' _).mpr
  intro y hy
  change ⟪x - F x, y⟫_ℝ = 0
  rw [inner_sub_left, ← F.inner_map_map x y, h.2.2 y hy, sub_self]

-- Displacements of a product lie in the sum of the two displacement spaces.
omit [FiniteDimensional ℝ V] in
private theorem displacement_le_sup (F S : V ≃ₗᵢ[ℝ] V) : disp (F * S) ≤ disp F ⊔ disp S := by
  rintro _ ⟨x, rfl⟩
  change x - F (S x) ∈ _
  rw [show x - F (S x) = (S x - F (S x)) + (x - S x) by abel]
  exact Submodule.add_mem_sup ⟨S x, rfl⟩ ⟨x, rfl⟩

private theorem rotation_count_lower (a : List (V ≃ₗᵢ[ℝ] V))
    (ha : ∀ R ∈ a, ∃ P, R.IsPlanarRotationOn P) : finrank ℝ (disp a.prod) ≤ 2 * a.length := by
  induction a with
  | nil => exact (dim_disp_one (V := V)).le
  | cons F a ih =>
    obtain ⟨P, hP⟩ := ha F (.head _)
    have hF := (Submodule.finrank_mono (displacement_le_plane hP)).trans_eq hP.1
    have hS := ih fun R hR => ha R (.tail _ hR)
    have hFS := (Submodule.finrank_mono (displacement_le_sup F a.prod)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
    calc
      _ ≤ _ := hFS
      _ ≤ 2 + 2 * a.length := Nat.add_le_add hF hS
      _ = _ := by rw [List.length_cons]; omega

omit [FiniteDimensional ℝ V] in
private theorem commute_of_orthogonal_planes {F S : V ≃ₗᵢ[ℝ] V}
    (hF : F.IsPlanarRotationOn (disp F)) (hS : S.IsPlanarRotationOn (disp S))
    (ho : (disp F).IsOrtho (disp S)) : Commute F S := by
  apply LinearIsometryEquiv.ext; intro x
  have h₁ := hF.2.2 (x - S x) (ho.ge (LinearMap.mem_range_self (1 - S.toLinearMap) x))
  have h₂ := hS.2.2 (x - F x) (ho.le (LinearMap.mem_range_self (1 - F.toLinearMap) x))
  rw [map_sub] at h₁ h₂
  change F (S x) = S (F x)
  calc
    F (S x) = F x - (x - S x) := by rw [← h₁]; abel
    _ = S x - (x - F x) := by abel
    _ = S (F x) := by rw [← h₂]; abel

private theorem factor_by_displacement_rank (T : V ≃ₗᵢ[ℝ] V)
    (hdet : LinearMap.det T.toLinearMap = 1) :
    ∃ l : List (V ≃ₗᵢ[ℝ] V), l.prod = T ∧
      (∀ R ∈ l, R.IsPlanarRotationOn (disp R) ∧ disp R ≤ disp T) ∧
      l.Pairwise (fun F S => (disp F).IsOrtho (disp S)) ∧ 2 * l.length = finrank ℝ (disp T) := by
  generalize hdim : finrank ℝ (disp T) = n
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases ht : T = 1
    · subst T
      refine ⟨[], rfl, by simp, .nil, ?_⟩
      exact (dim_disp_one (V := V)).symm.trans hdim
    obtain ⟨P, hP, h2, hpdet, hfree⟩ := select_moving_plane T hdet ht
    obtain ⟨F, S, hprod, hFdet, hFP, hplane, hperp, hST, hPT, hsize⟩ :=
      split_moving_plane T P hP h2 hpdet hfree
    have hSdet : LinearMap.det S.toLinearMap = 1 := by
      rw [hprod] at hdet
      change LinearMap.det (F.toLinearMap * S.toLinearMap) = 1 at hdet
      simpa [map_mul, hFdet] using hdet
    obtain ⟨a, ha, hgood, horth, hlen⟩ := ih (finrank ℝ (disp S)) (by omega) S hSdet rfl
    refine ⟨F :: a, by simpa [ha] using hprod.symm, ?_, List.pairwise_cons.mpr ⟨?_, horth⟩, ?_⟩
    · intro R hR; rcases List.mem_cons.mp hR with rfl | hR
      · rw [hFP]; exact ⟨hplane, hPT⟩
      · exact ⟨(hgood R hR).1, (hgood R hR).2.trans hST⟩
    · intro R hR
      rw [hFP]; exact (isOrtho_iff_le.mpr ((hgood R hR).2.trans hperp)).symm
    · simp only [List.length_cons]; omega

/-- **An optimal factorization of a rotation into commuting rotations in orthogonal planes.**
Let $T$ be an orientation-preserving linear isometry of an $n$-dimensional real inner product space.
It is a product of planar rotations $R$, each rotating the plane $\operatorname{im}(I-R)$ and
fixing its orthogonal complement, where $I$ is the identity map, and these planes are mutually
orthogonal. These factors commute. Their number is $\operatorname{rank}(I-T)/2$, at most
$\lfloor n/2\rfloor$. No product of fewer planar rotations can equal $T$, even if the competing
planes need not be orthogonal and their rotations need not commute. The identity uses no factors.

Source: *Normal forms for orthogonal transformations*, UC Riverside Math 132 course materials,
section “Small dimensional orthogonal transformations,”
[Strong Normal Form](https://math.ucr.edu/~res/math132-2017/orthog-nform.pdf), for the orthogonal
decomposition into invariant lines and rotation planes. The commuting factorization on the
displacement planes, its exact length, and minimality among all planar factorizations are proved
here, including the empty product in dimension zero.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §5. -/
public theorem exists_optimal_commuting_plane_rotations (T : V ≃ₗᵢ[ℝ] V)
    (hdet : LinearMap.det T.toLinearMap = 1) :
    ∃ l : List (V ≃ₗᵢ[ℝ] V), l.prod = T ∧
      (∀ R ∈ l, R.IsPlanarRotationOn (1 - R.toLinearMap).range) ∧
      l.Pairwise (fun F S => (1 - F.toLinearMap).range.IsOrtho (1 - S.toLinearMap).range) ∧
      l.Pairwise Commute ∧ 2 * l.length = finrank ℝ (1 - T.toLinearMap).range ∧
      l.length ≤ finrank ℝ V / 2 ∧ ∀ a : List (V ≃ₗᵢ[ℝ] V), a.prod = T →
        (∀ R ∈ a, ∃ P, R.IsPlanarRotationOn P) → l.length ≤ a.length := by
  obtain ⟨l, hprod, hgood, horth, hsize⟩ := factor_by_displacement_rank T hdet
  refine ⟨l, hprod, fun R hR => (hgood R hR).1, horth, ?_, hsize, ?_, ?_⟩
  · exact horth.imp_of_mem fun hi hj hij =>
      commute_of_orthogonal_planes (hgood _ hi).1 (hgood _ hj).1 hij
  · have := (disp T).finrank_le; omega
  · rintro a rfl ha; have := rotation_count_lower a ha; omega

end LinearIsometryEquiv
