/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.StdRep
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Trace.Basic

/-!
# Semisimplicity descends along a finite Galois extension

* `Matrix.GeneralLinearGroup.isSemisimpleModule_asModule_of_map`: a representation
  `ρ : G → GL_n(k)` whose extension of scalars to a finite Galois extension `K` of `k` is
  semisimple is itself semisimple.
-/

@[expose] public section


set_option autoImplicit false

open Matrix

namespace Matrix.GeneralLinearGroup

variable {G n : Type*} [Group G] [Fintype n] [DecidableEq n]

-- A subspace stable under every `σ g` is stable under the action of the group algebra.
theorem asAlgebraHom_mem {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (σ : Representation k G V) (W : Submodule k V) (hW : ∀ g, ∀ w ∈ W, σ g w ∈ W)
    (r : MonoidAlgebra k G) {w : V} (hw : w ∈ W) : σ.asAlgebraHom r w ∈ W := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]
    exact hW g w hw
  | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact W.add_mem ha hb
  | smul c a ha => rw [map_smul, LinearMap.smul_apply]; exact W.smul_mem c ha

-- The submodule of the module of a representation given by a stable subspace.
def subOfStable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (σ : Representation k G V) (W : Submodule k V) (hW : ∀ g, ∀ w ∈ W, σ g w ∈ W) :
    Submodule (MonoidAlgebra k G) σ.asModule where
  carrier := σ.asModuleEquiv ⁻¹' W
  add_mem' {x y} hx hy := by
    simp only [Set.mem_preimage, map_add] at *
    exact W.add_mem hx hy
  zero_mem' := by simp
  smul_mem' r x hx := by
    simp only [Set.mem_preimage, Representation.asModuleEquiv_map_smul] at *
    exact asAlgebraHom_mem σ W hW r hx

-- A linear map commuting with a representation is linear over the group algebra.
def homOfComm {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (σ : Representation k G V) (T : V →ₗ[k] V) (hT : ∀ g v, T (σ g v) = σ g (T v)) :
    σ.asModule →ₗ[MonoidAlgebra k G] σ.asModule where
  toFun x := σ.asModuleEquiv.symm (T (σ.asModuleEquiv x))
  map_add' x y := by simp
  map_smul' r x := by
    apply σ.asModuleEquiv.injective
    simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply,
      Representation.asModuleEquiv_map_smul]
    induction r using MonoidAlgebra.induction_on generalizing x with
    | of g =>
      simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]
      exact hT g _
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | smul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

omit [DecidableEq n] in
-- Applying a ring map entrywise commutes with the matrix-vector product.
theorem map_mulVec_comp (σ : K →+* K) (P : Matrix n n K) (w : n → K) :
    (P.map σ) *ᵥ (σ ∘ w) = σ ∘ (P *ᵥ w) := by
  funext i
  exact (RingHom.map_mulVec σ P w i).symm

omit [Fintype n] [DecidableEq n] in
-- If `ι ∘ w` lies in the `K`-span of `ι(U)`, then `w ∈ U`.
theorem mem_of_comp_mem_span [Finite n] (U : Submodule k (n → k)) (w : n → k)
    (hw : (algebraMap k K) ∘ w ∈
      Submodule.span K ((fun u : n → k ↦ (algebraMap k K) ∘ u) '' U)) : w ∈ U := by
  classical
  have := Fintype.ofFinite n
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  set A : (n → k) →ₗ[k] (n → k) := U'.subtype ∘ₗ U'.projectionOnto U hU'.symm
  have hker : ∀ v, A v = 0 ↔ v ∈ U := fun v ↦ by
    simp only [A, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      ZeroMemClass.coe_eq_zero]
    exact Submodule.projectionOnto_apply_eq_zero_iff hU'.symm
  set Am := LinearMap.toMatrix' A
  have himg : ∀ v : n → k, (Am.map (algebraMap k K)) *ᵥ ((algebraMap k K) ∘ v) =
      (algebraMap k K) ∘ A v := fun v ↦ by
    funext i
    rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]
    rfl
  have hspan : ∀ x ∈ Submodule.span K ((fun u : n → k ↦ (algebraMap k K) ∘ u) '' U),
      (Am.map (algebraMap k K)) *ᵥ x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      rw [himg, (hker u).2 hu]
      funext i
      simp
    | zero => exact Matrix.mulVec_zero _
    | add x y _ _ hx hy => rw [Matrix.mulVec_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Matrix.mulVec_smul, hx, smul_zero]
  have h0 := hspan _ hw
  rw [himg] at h0
  rw [← hker]
  funext i
  exact (algebraMap k K).injective (by simpa using congrFun h0 i)

variable [FiniteDimensional k K] [IsGalois k K]

/-- **Semisimplicity descends along a finite Galois extension.** Let `K/k` be a finite Galois
extension of fields, `G` a group and `ρ : G → GL_n(k)` a representation. If the representation
`G → GL_n(K)` obtained by extending scalars to `K` is semisimple (its `K[G]`-module is
semisimple), then `ρ` is semisimple (its `k[G]`-module is semisimple). This holds for every finite
extension of finite fields.

The proof averages a projection over the Galois group without dividing by the degree. For a
`G`-stable subspace `U ⊆ kⁿ`, take a `G`-equivariant projection `π` of `Kⁿ` onto `K ⊗ U`, and
`c ∈ K` with `Tr_{K/k}(c) = 1`. The matrix `Σ_σ σ(c) σ(π)` has entries fixed by `Gal(K/k)`, hence
in `k`, and is a `G`-equivariant projection of `kⁿ` onto `U`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Lemme 6.13, p. 523, where the representation realized over the smaller field is
semisimple. -/
theorem isSemisimpleModule_asModule_of_map (ρ : G →* GL n k)
    [IsSemisimpleModule (MonoidAlgebra K G)
      (Representation.asModule ((stdRep n K).comp ((map (algebraMap k K)).comp ρ)))] :
    IsSemisimpleModule (MonoidAlgebra k G) (Representation.asModule ((stdRep n k).comp ρ)) := by
  classical
  set ι := algebraMap k K
  set R : Representation k G (n → k) := (stdRep n k).comp ρ
  set RK : Representation K G (n → K) := (stdRep n K).comp ((map ι).comp ρ)
  have hR : ∀ g v, R g v = (ρ g : Matrix n n k) *ᵥ v := fun g v ↦ rfl
  have hRK : ∀ g w, RK g w = ((ρ g : Matrix n n k).map ι) *ᵥ w := fun g w ↦ rfl
  set img : (n → k) → (n → K) := fun u ↦ ι ∘ u
  have himg : ∀ (M : Matrix n n k) (u : n → k), (M.map ι) *ᵥ (img u) = img (M *ᵥ u) :=
    fun M u ↦ by funext i; exact (RingHom.map_mulVec ι M u i).symm
  have hfix : ∀ (σ : K ≃ₐ[k] K) (u : n → k), (σ : K →+* K) ∘ img u = img u :=
    fun σ u ↦ by funext i; exact σ.commutes (u i)
  have hfixM : ∀ (σ : K ≃ₐ[k] K) (M : Matrix n n k), (M.map ι).map (σ : K →+* K) = M.map ι :=
    fun σ M ↦ by ext i j; exact σ.commutes (M i j)
  refine { exists_isCompl := fun Q ↦ ?_ }
  set e := R.asModuleEquiv
  set U : Submodule k (n → k) := (Q.restrictScalars k).map e.toLinearMap
  have hmemU : ∀ x, e x ∈ U ↔ x ∈ Q := fun x ↦
    ⟨fun ⟨y, hy, h⟩ ↦ (e.injective h) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hU : ∀ g, ∀ u ∈ U, (ρ g : Matrix n n k) *ᵥ u ∈ U := by
    rintro g _ ⟨x, hx, rfl⟩
    refine ⟨MonoidAlgebra.of k G g • x, Q.smul_mem _ hx, ?_⟩
    change e _ = _
    rw [Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
      Representation.asAlgebraHom_single, one_smul]
    rfl
  set UK : Submodule K (n → K) := Submodule.span K (img '' U)
  have hUK : ∀ g, ∀ w ∈ UK, RK g w ∈ UK := by
    intro g w hw
    rw [hRK]
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      rw [himg]
      exact Submodule.subset_span ⟨_, hU g u hu, rfl⟩
    | zero => rw [Matrix.mulVec_zero]; exact UK.zero_mem
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact UK.add_mem hx hy
    | smul c x _ hx => rw [Matrix.mulVec_smul]; exact UK.smul_mem c hx
  have hσUK : ∀ (σ : K ≃ₐ[k] K), ∀ w ∈ UK, (σ : K →+* K) ∘ w ∈ UK := by
    intro σ w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      rw [hfix]
      exact Submodule.subset_span ⟨u, hu, rfl⟩
    | zero =>
      have h0 : (σ : K →+* K) ∘ (0 : n → K) = 0 := by funext i; simp
      rw [h0]; exact UK.zero_mem
    | add x y _ _ hx hy =>
      have h0 : (σ : K →+* K) ∘ (x + y) = (σ : K →+* K) ∘ x + (σ : K →+* K) ∘ y := by
        funext i; simp
      rw [h0]; exact UK.add_mem hx hy
    | smul c x _ hx =>
      have h0 : (σ : K →+* K) ∘ (c • x) = σ c • ((σ : K →+* K) ∘ x) := by funext i; simp
      rw [h0]; exact UK.smul_mem _ hx
  set QK := subOfStable RK UK hUK
  obtain ⟨QK', hQK⟩ := ComplementedLattice.exists_isCompl QK
  set eK := RK.asModuleEquiv
  set π : RK.asModule →ₗ[MonoidAlgebra K G] RK.asModule :=
    QK.subtype ∘ₗ QK.projectionOnto QK' hQK
  set Pl : (n → K) →ₗ[K] (n → K) :=
    eK.toLinearMap ∘ₗ (π.restrictScalars K) ∘ₗ eK.symm.toLinearMap
  have hP1 : ∀ w ∈ UK, Pl w = w := by
    intro w hw
    have hx : eK.symm w ∈ QK := by
      change eK (eK.symm w) ∈ UK
      rwa [LinearEquiv.apply_symm_apply]
    change eK (QK.subtype (QK.projectionOnto QK' hQK (eK.symm w))) = w
    rw [show eK.symm w = ((⟨eK.symm w, hx⟩ : QK) : RK.asModule) from rfl,
      Submodule.projectionOnto_apply_left]
    exact LinearEquiv.apply_symm_apply eK w
  have hP2 : ∀ w, Pl w ∈ UK := fun w ↦ (QK.projectionOnto QK' hQK (eK.symm w)).2
  have hP3 : ∀ g w, Pl (RK g w) = RK g (Pl w) := by
    intro g w
    have h1 : RK g w = eK (MonoidAlgebra.of K G g • eK.symm w) := by
      rw [Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
        Representation.asAlgebraHom_single, one_smul, LinearEquiv.apply_symm_apply]
    change eK (π (eK.symm (RK g w))) = RK g (eK (π (eK.symm w)))
    rw [h1, LinearEquiv.symm_apply_apply, map_smul, Representation.asModuleEquiv_map_smul,
      MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]
  set Pm := LinearMap.toMatrix' Pl
  obtain ⟨c, hc⟩ := Algebra.trace_surjective k K 1
  set P' : Matrix n n K := ∑ σ : K ≃ₐ[k] K, σ c • Pm.map (σ : K →+* K)
  have hP'fix : ∀ i j, P' i j ∈ Set.range ι := by
    intro i j
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro τ
    simp only [P', Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum,
      map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ rfl
  choose P₀ hP₀ using hP'fix
  have hmap : (Matrix.of P₀).map ι = P' := by ext i j; exact hP₀ i j
  -- the key formula for `P₀`
  have hF : ∀ v : n → k, img ((Matrix.of P₀) *ᵥ v) =
      ∑ σ : K ≃ₐ[k] K, σ c • ((σ : K →+* K) ∘ Pl (img v)) := by
    intro v
    rw [← himg, hmap, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.smul_mulVec, ← hfix σ v, map_mulVec_comp, LinearMap.toMatrix'_mulVec, hfix σ v]
  have htr : ∑ σ : K ≃ₐ[k] K, σ c = 1 := by
    rw [← trace_eq_sum_automorphisms, hc, map_one]
  have hinj : ∀ a b : n → k, img a = img b → a = b :=
    fun a b h ↦ funext fun i ↦ ι.injective (congrFun h i)
  -- `P₀` is the identity on `U`
  have hb : ∀ u ∈ U, (Matrix.of P₀) *ᵥ u = u := by
    intro u hu
    have hu' : img u ∈ UK := Submodule.subset_span ⟨u, hu, rfl⟩
    apply hinj
    rw [hF, hP1 _ hu']
    simp only [hfix]
    rw [← Finset.sum_smul, htr, one_smul]
  -- `P₀` maps into `U`
  have hc' : ∀ v, (Matrix.of P₀) *ᵥ v ∈ U := by
    intro v
    apply mem_of_comp_mem_span (K := K)
    change img _ ∈ UK
    rw [hF]
    exact UK.sum_mem fun σ _ ↦ UK.smul_mem _ (hσUK σ _ (hP2 _))
  -- `P₀` commutes with `ρ`
  have ha : ∀ g v, (Matrix.of P₀) *ᵥ ((ρ g : Matrix n n k) *ᵥ v) =
      (ρ g : Matrix n n k) *ᵥ ((Matrix.of P₀) *ᵥ v) := by
    intro g v
    apply hinj
    rw [hF, ← himg (ρ g : Matrix n n k) v, ← himg (ρ g : Matrix n n k), hF, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.mulVec_smul, ← hRK g (img v), hP3, hRK g (Pl (img v)), ← map_mulVec_comp,
      hfixM]
  set T : (n → k) →ₗ[k] (n → k) := (Matrix.of P₀).mulVecLin
  have hT : ∀ g v, T (R g v) = R g (T v) := fun g v ↦ ha g v
  set f := homOfComm R T hT
  have hfQ : ∀ x, f x ∈ Q := fun x ↦ by
    rw [← hmemU]
    change e (e.symm (T (e x))) ∈ U
    rw [LinearEquiv.apply_symm_apply]
    exact hc' _
  refine ⟨_, LinearMap.isCompl_of_proj (f := LinearMap.codRestrict Q f hfQ) fun q ↦ ?_⟩
  apply Subtype.ext
  change e.symm (T (e q)) = q
  rw [show T (e q) = e q from hb _ ((hmemU q).2 q.2), LinearEquiv.symm_apply_apply]

end Matrix.GeneralLinearGroup
