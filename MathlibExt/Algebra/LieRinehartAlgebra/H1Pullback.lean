/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.CochainPullback
public import MathlibExt.Algebra.LieRinehartAlgebra.CochainTransport

/-!
# Pullback on first Lie–Rinehart cohomology

A Lie–Rinehart morphism over the identity of the coefficient algebra induces a
contravariant morphism on the homology of the low-degree cochain short complex.
On a class represented by a closed one-cochain `α`, this map takes `[α]` to
`[α ∘ f]`. The short complexes are taken in a common category of base modules.
-/

public section

noncomputable section

open CategoryTheory

namespace LieRinehartCohomology

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieAlgebra R L]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- Regard a closed one-cochain as an element of the cycles of the low-degree short complex. -/
def ofClosed (α : OneCochain A L) (hα : d₁₂ R α = 0) :
    (lowDegreeShortComplex R (A := A) (L := L)).cycles :=
  (lowDegreeShortComplex R (A := A) (L := L)).moduleCatCyclesIso.inv
    ⟨α, LinearMap.mem_ker.mpr hα⟩

/-- The cycle of a closed one-cochain has that one-cochain as its underlying value. -/
@[simp] lemma iCycles_ofClosed (α : OneCochain A L) (hα : d₁₂ R α = 0) :
    (lowDegreeShortComplex R (A := A) (L := L)).iCycles (ofClosed α hα) = α := by
  unfold ofClosed
  rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]

/-- The class of a closed one-cochain in `lowDegreeH1`, obtained by the homology projection. -/
@[expose] def h1Class (α : OneCochain A L) (hα : d₁₂ R α = 0) :
    lowDegreeH1 R (A := A) (L := L) :=
  (lowDegreeShortComplex R (A := A) (L := L)).homologyπ (ofClosed α hα)

/-- Under the canonical homology isomorphism to the quotient of cycles by boundaries,
`h1Class` is the quotient map applied to the closed cochain. -/
lemma moduleCatHomologyIso_h1Class (α : OneCochain A L) (hα : d₁₂ R α = 0) :
    (lowDegreeShortComplex R (A := A) (L := L)).moduleCatHomologyIso.hom (h1Class α hα) =
      (lowDegreeShortComplex R (A := A) (L := L)).moduleCatLeftHomologyData.π
        ⟨α, LinearMap.mem_ker.mpr hα⟩ := by
  unfold h1Class ofClosed
  let S := lowDegreeShortComplex R (A := A) (L := L)
  let z : LinearMap.ker S.g.hom := ⟨α, LinearMap.mem_ker.mpr hα⟩
  change S.moduleCatHomologyIso.hom ((S.moduleCatCyclesIso.inv ≫ S.homologyπ) z) = _
  rw [ShortComplex.moduleCatCyclesIso_inv_π]
  exact S.moduleCatHomologyIso.inv_hom_id_apply _

/-- The class of a closed one-cochain is zero precisely when it is the coboundary of a scalar. -/
lemma h1Class_eq_zero_iff (α : OneCochain A L) (hα : d₁₂ R α = 0) :
    h1Class α hα = 0 ↔ ∃ a : A, d₀₁ R a = α := by
  let S := lowDegreeShortComplex R (A := A) (L := L)
  let z : LinearMap.ker S.g.hom := ⟨α, LinearMap.mem_ker.mpr hα⟩
  have h := (ModuleCat.mono_iff_injective S.moduleCatHomologyIso.hom).1 inferInstance
  rw [← h.eq_iff, map_zero, moduleCatHomologyIso_h1Class]
  change Submodule.Quotient.mk z = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.down, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨ULift.up a, Subtype.ext ha⟩

end LieRinehartCohomology

open LieRinehartCohomology

namespace LieRinehartAlgebra.Hom

universe v

variable {R A : Type*} {L M N : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieAlgebra R L]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [LieRing M] [Module A M] [LieRingModule M A] [LieAlgebra R M]
  [LieRinehartRing A M] [LieRinehartAlgebra R A M]
  [LieRing N] [Module A N] [LieRingModule N A] [LieAlgebra R N]
  [LieRinehartRing A N] [LieRinehartAlgebra R A N]

private abbrev sc (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [Module A L] [LieRingModule L A] [LieAlgebra R L]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] :=
  lowDegreeShortComplex R (A := A) (L := L)

private def pullbackTwoBase (f : Hom (AlgHom.id R A) L M) :
    TwoCochain A M →ₗ[R] TwoCochain A L where
  toFun := f.pullbackTwo
  map_add' := f.pullbackTwo.map_add
  map_smul' r ω := by
    apply twoCochain_ext
    intro x y
    simp only [pullbackTwo_apply, smul_apply, RingHom.id_apply]

/-- Pullback on the low-degree short complex is the identity in degree zero and
precomposition with `f` in each argument in degrees one and two. -/
def pullbackShortComplex (f : Hom (AlgHom.id R A) L M) :
    lowDegreeShortComplex R (A := A) (L := M) ⟶ lowDegreeShortComplex R (A := A) (L := L) where
  τ₁ := 𝟙 _
  τ₂ := ModuleCat.ofHom (f.pullbackOne.restrictScalars R)
  τ₃ := ModuleCat.ofHom (pullbackTwoBase f)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    ext a
    exact (f.pullbackOne_d₀₁ a.down).symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    ext α
    exact (f.pullbackTwo_d₁₂ α).symm

/-- Pullback along the identity induces the identity map of low-degree short complexes. -/
@[simp] lemma pullbackShortComplex_id :
    (Hom.id : Hom (AlgHom.id R A) L L).pullbackShortComplex = 𝟙 _ := by
  apply ShortComplex.Hom.ext
  · rfl
  · apply ModuleCat.hom_ext
    change _ = LinearMap.id
    change ((Hom.id : Hom (AlgHom.id R A) L L).pullbackOne).restrictScalars R = _
    rw [pullbackOne_id]
    rfl
  · apply ModuleCat.hom_ext
    change _ = LinearMap.id
    apply LinearMap.ext
    intro ω
    change (Hom.id : Hom (AlgHom.id R A) L L).pullbackTwo ω = ω
    exact DFunLike.congr_fun (pullbackTwo_id (R := R) (A := A) (L := L))
      (show TwoCochain A L from ω)

/-- Pullback on the low-degree short complex reverses composition of morphisms. -/
lemma pullbackShortComplex_comp (f : Hom (AlgHom.id R A) L M) (g : Hom (AlgHom.id R A) M N) :
    (show Hom (AlgHom.id R A) L N from f.comp g).pullbackShortComplex =
      g.pullbackShortComplex ≫ f.pullbackShortComplex := by
  apply ShortComplex.Hom.ext
  · exact (Category.id_comp _).symm
  · apply ModuleCat.hom_ext
    change ((show Hom (AlgHom.id R A) L N from f.comp g).pullbackOne).restrictScalars R = _
    rw [pullbackOne_comp]
    rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro ω
    change (show Hom (AlgHom.id R A) L N from f.comp g).pullbackTwo ω =
      f.pullbackTwo (g.pullbackTwo ω)
    exact DFunLike.congr_fun (pullbackTwo_comp f g) (show TwoCochain A N from ω)

/-- The morphism on `lowDegreeH1` induced by pullback of the low-degree short complex. -/
def pullbackH1 (f : Hom (AlgHom.id R A) L M) :
    lowDegreeH1 R (A := A) (L := M) ⟶ lowDegreeH1 R (A := A) (L := L) :=
  ShortComplex.homologyMap f.pullbackShortComplex

/-- A class represented by `α` pulls back to the class represented by `α ∘ f`. -/
lemma pullbackH1_h1Class (f : Hom (AlgHom.id R A) L M) (α : OneCochain A M)
    (hα : d₁₂ R α = 0) (hf : d₁₂ R (f.pullbackOne α) = 0) :
    f.pullbackH1 (h1Class α hα) = h1Class (f.pullbackOne α) hf := by
  let φ := f.pullbackShortComplex
  have hc : ShortComplex.cyclesMap φ (ofClosed α hα) = ofClosed (f.pullbackOne α) hf := by
    apply (ModuleCat.mono_iff_injective (sc R A L).iCycles).1 inferInstance
    rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply,
      iCycles_ofClosed, iCycles_ofClosed]
    rfl
  unfold h1Class pullbackH1
  rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply, hc]

/-- Pullback on first cohomology preserves identity morphisms. -/
@[simp] lemma pullbackH1_id : (Hom.id : Hom (AlgHom.id R A) L L).pullbackH1 = 𝟙 _ := by
  rw [pullbackH1, pullbackShortComplex_id, ShortComplex.homologyMap_id]

/-- Pullback on first cohomology along `g ∘ f` first pulls back along `g`, then along `f`. -/
lemma pullbackH1_comp (f : Hom (AlgHom.id R A) L M) (g : Hom (AlgHom.id R A) M N) :
    (show Hom (AlgHom.id R A) L N from f.comp g).pullbackH1 = g.pullbackH1 ≫ f.pullbackH1 := by
  simp only [pullbackH1, pullbackShortComplex_comp, ShortComplex.homologyMap_comp]

/-- For an equivalence over the identity, pullback on a class is induced by the inverse
of the one-cochain transport along the equivalence. -/
lemma pullbackH1_equiv_h1Class (E : LieRinehartAlgebra.Equiv (AlgEquiv.refl : A ≃ₐ[R] A) L M)
    (α : OneCochain A M) (hα : d₁₂ R α = 0)
    (hE : d₁₂ R (E.oneCochainLinearEquiv.symm α) = 0) :
    (show Hom (AlgHom.id R A) L M from E.toHom).pullbackH1 (h1Class α hα) =
      h1Class (E.oneCochainLinearEquiv.symm α) hE := by
  let f : Hom (AlgHom.id R A) L M := E.toHom
  have h : f.pullbackOne α = E.oneCochainLinearEquiv.symm α := by
    apply LinearMap.ext
    intro x
    rw [pullbackOne_apply, LieRinehartAlgebra.Equiv.oneCochainLinearEquiv_symm_apply]
    change α (E.toHom x) = α (E x)
    rw [LieRinehartAlgebra.Equiv.toHom_apply]
  change f.pullbackH1 (h1Class α hα) = _
  have hf : d₁₂ R (f.pullbackOne α) = 0 := by rw [h, hE]
  rw [pullbackH1_h1Class f α hα hf]
  congr

end LieRinehartAlgebra.Hom
