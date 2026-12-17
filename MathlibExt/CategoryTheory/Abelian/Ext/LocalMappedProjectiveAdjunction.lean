/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionSingleCohomology
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyPrecompIso
public import MathlibExt.CategoryTheory.Abelian.Projective.LocalMappedResolution
public import MathlibExt.CategoryTheory.Abelian.Projective.LocalMappedResolutionNaturality

/-!
**Ext adjunction under a supplied locally exact mapped projective model.**

Let $F:C\to D$ be additive and $F\dashv G$ between abelian categories with
the stated Ext universes. Fix a projective resolution $P$ of $X$.
Assume its images $F(P_i)$ are projective and its displayed mapped augmentation
$F(P)\to F(X)[0]$ is a quasi-isomorphism.

These local structural hypotheses give the additive equivalence
$\operatorname{Ext}^n_D(F(X),Y)\simeq\operatorname{Ext}^n_C(X,G(Y))$.
It is obtained from the constructed mapped model, the extension-by-zero
comparison, the single-target cohomology adjunction, and the original projective
Ext readers. No global exactness of $F$ or $G$ is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CochainComplex.HomComplex

namespace CategoryTheory.Adjunction

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  (adj : F ⊣ G) {X : C} (P : ProjectiveResolution X)
  (hP : ∀ i : ℕ, Projective (F.obj (P.complex.X i)))
  (hπ : HomologicalComplex.QuasiIso (ProjectiveResolution.localMappedAugmentation F P))

/-- **Additive Ext equivalence from the local mapped projective resolution.**

For a specified resolution $P$ of $X$, projective images $F(P_i)$ and the
displayed augmentation quasi-isomorphism, the adjunction gives
$\operatorname{Ext}^n_D(F(X),Y)\simeq\operatorname{Ext}^n_C(X,G(Y))$.
All four comparisons are constructed from the supplied model and existing Ext readers.

Source: derived here.
-/
def extAddEquivOfLocalMappedResolution (Y : D) (n : ℕ) :
    Ext.{wD} (F.obj X) Y n ≃+ Ext.{wC} X (G.obj Y) n :=
  ((ProjectiveResolution.localMappedResolution F P hP hπ).extAddEquivCohomologyClass
    (Y := Y) (n := n)).trans
      ((CohomologyClass.precompIsoAddEquiv ((CochainComplex.singleFunctor D 0).obj Y) (n : ℤ)
        (ProjectiveResolution.localMappedResolutionCochainIso F P hP hπ)).trans
          ((adjunctionSingleZeroClassAddEquiv adj P.cochainComplex Y (n : ℤ)).trans
            (P.extAddEquivCohomologyClass (Y := G.obj Y) (n := n)).symm))

/-- **Original projective cohomology reader of the local Ext equivalence.**

For $e\in\operatorname{Ext}^n_D(F(X),Y)$, its image under the local Ext adjunction
is read on $P$ by first reading $e$ on the constructed mapped model, precomposing
by its canonical integer comparison, and taking the single-target cohomology adjoint.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_reader (Y : D) (n : ℕ)
    (e : Ext.{wD} (F.obj X) Y n) :
    P.extAddEquivCohomologyClass
      (extAddEquivOfLocalMappedResolution adj P hP hπ Y n e) =
      adjunctionSingleZeroClassAddEquiv adj P.cochainComplex Y (n : ℤ)
        (CohomologyClass.precompMap
          (ProjectiveResolution.localMappedResolutionCochainIso F P hP hπ).hom
          ((ProjectiveResolution.localMappedResolution F P hP hπ).extAddEquivCohomologyClass e)) := by
  simp only [extAddEquivOfLocalMappedResolution, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply, CohomologyClass.precompIsoAddEquiv_apply]

/-- **Mapped-model reader of the inverse local Ext equivalence.**

For $e\in\operatorname{Ext}^n_C(X,G(Y))$, read it on $P$, apply the inverse
single-target cohomology adjunction and precompose by the inverse integer model comparison.
This is the original mapped-model cohomology reader of the inverse Ext image.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_symm_reader (Y : D) (n : ℕ)
    (e : Ext.{wC} X (G.obj Y) n) :
    (ProjectiveResolution.localMappedResolution F P hP hπ).extAddEquivCohomologyClass
      ((extAddEquivOfLocalMappedResolution adj P hP hπ Y n).symm e) =
      CohomologyClass.precompMap
        (ProjectiveResolution.localMappedResolutionCochainIso F P hP hπ).inv
        ((adjunctionSingleZeroClassAddEquiv adj P.cochainComplex Y (n : ℤ)).symm
          (P.extAddEquivCohomologyClass e)) := by
  simp only [extAddEquivOfLocalMappedResolution, AddEquiv.symm_trans_apply, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply, CohomologyClass.precompIsoAddEquiv_symm_apply]

/-- **Local Ext adjunction reads every specified native generator.**

For the local mapped resolution of $P$ and a map $f:F(P_n)\to Y$ with
$f\circ F(d_P^{n+1,n})=0$, the native Ext generator of $f$ maps to the native generator
of its adjoint $\widehat f:P_n\to G(Y)$. The statement retains the original
native single-cocycle and projective-augmentation conventions in every natural degree.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_extMk (Y : D) (n : ℕ)
    (f : F.obj (P.complex.X n) ⟶ Y)
    (hf : F.map (P.complex.d (n + 1) n) ≫ f = 0) :
    extAddEquivOfLocalMappedResolution adj P hP hπ Y n
      ((ProjectiveResolution.localMappedResolution F P hP hπ).extMk f (n + 1) rfl hf) =
      P.extMk (adj.homEquiv (P.complex.X n) Y f) (n + 1) rfl (by
        simpa only [adj.homEquiv_naturality_left, adj.homAddEquiv_zero] using
          congrArg (adj.homEquiv (P.complex.X (n + 1)) Y) hf) := by
  apply (P.extAddEquivCohomologyClass (Y := G.obj Y) (n := n)).injective
  rw [extAddEquivOfLocalMappedResolution_reader]
  change adjunctionSingleZeroClassAddEquiv adj P.cochainComplex Y (n : ℤ)
      (CohomologyClass.precompMap
        (ProjectiveResolution.localMappedResolutionCochainIso F P hP hπ).hom
        ((ProjectiveResolution.localMappedResolution F P hP hπ).extEquivCohomologyClass
          ((ProjectiveResolution.localMappedResolution F P hP hπ).extMk f (n + 1) rfl hf))) =
    P.extEquivCohomologyClass (P.extMk (adj.homEquiv (P.complex.X n) Y f) (n + 1) rfl _)
  rw [(ProjectiveResolution.localMappedResolution F P hP hπ).extEquivCohomologyClass_extMk,
    P.extEquivCohomologyClass_extMk, CohomologyClass.precompMap_mk,
    ← Cocycle.toSingleMk_precomp]
  have hc : (ProjectiveResolution.localMappedResolutionCochainIso F P hP hπ).hom.f (-(n : ℤ)) ≫
      (((ProjectiveResolution.localMappedResolution F P hP hπ).cochainComplexXIso
        (-(n : ℤ)) n rfl).hom ≫ f) =
      F.map (P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ f := by
    rw [← Category.assoc, ProjectiveResolution.localMappedResolutionCochainIso_hom_f_XIso]
  rw [hc]
  dsimp only [adjunctionSingleZeroClassAddEquiv]
  rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega,
    adjunctionSingleTargetClassAddEquiv_mk_toSingle]
  apply congrArg CohomologyClass.mk
  apply Cocycle.ext
  change Cochain.toSingleMk
      (adj.homEquiv (P.cochainComplex.X (-(n : ℤ))) Y
        (F.map (P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ f)) _ =
    Cochain.toSingleMk
      ((P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫
        adj.homEquiv (P.complex.X n) Y f) _
  rw [adj.homEquiv_naturality_left]

/-- **Inverse local Ext adjunction reads the inverse adjoint generator.**

For a closed map $f:P_n\to G(Y)$, the inverse local Ext adjunction sends
its native generator to the mapped-model generator of $\check f:F(P_n)\to Y$.
The mapped cocycle condition is derived from the inverse Hom adjunction.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_symm_extMk (Y : D) (n : ℕ)
    (f : P.complex.X n ⟶ G.obj Y) (hf : P.complex.d (n + 1) n ≫ f = 0) :
    (extAddEquivOfLocalMappedResolution adj P hP hπ Y n).symm
      (P.extMk f (n + 1) rfl hf) =
      (ProjectiveResolution.localMappedResolution F P hP hπ).extMk
        ((adj.homEquiv (P.complex.X n) Y).symm f) (n + 1) rfl (by
          simpa only [adj.homEquiv_naturality_left_symm, adj.homAddEquiv_symm_zero] using
            congrArg (adj.homEquiv (P.complex.X (n + 1)) Y).symm hf) := by
  apply (extAddEquivOfLocalMappedResolution adj P hP hπ Y n).injective
  rw [AddEquiv.apply_symm_apply, extAddEquivOfLocalMappedResolution_extMk,
    Equiv.apply_symm_apply]

/-- **Coefficient naturality of the local Ext adjunction.**

For $g:Y\to Y'$ and $e\in\operatorname{Ext}^n_D(F(X),Y)$, the local
Ext comparison commutes with Yoneda postcomposition by the degree-zero class
of $g$. On the source category it postcomposes by the class of $G(g)$.
The equality follows on every native generator from the Hom adjunction naturality.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_coefficient
    {Y Y' : D} (g : Y ⟶ Y') (n : ℕ) (e : Ext.{wD} (F.obj X) Y n) :
    extAddEquivOfLocalMappedResolution adj P hP hπ Y' n
        (e.comp (Ext.mk₀ g) (add_zero n)) =
      (extAddEquivOfLocalMappedResolution adj P hP hπ Y n e).comp
        (Ext.mk₀ (G.map g)) (add_zero n) := by
  obtain ⟨f, hf, rfl⟩ :=
    (ProjectiveResolution.localMappedResolution F P hP hπ).extMk_surjective e (n + 1) rfl
  rw [(ProjectiveResolution.localMappedResolution F P hP hπ).extMk_comp_mk₀,
    extAddEquivOfLocalMappedResolution_extMk, extAddEquivOfLocalMappedResolution_extMk,
    P.extMk_comp_mk₀, adj.homEquiv_naturality_right]

/-- **Coefficient naturality of the inverse local Ext adjunction.**

For $g:Y\to Y'$ and $e\in\operatorname{Ext}^n_C(X,G(Y))$, the inverse
comparison commutes with the degree-zero Yoneda coefficient maps of $G(g)$ and $g$.
No exactness hypothesis on either adjoint is introduced.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_symm_coefficient
    {Y Y' : D} (g : Y ⟶ Y') (n : ℕ) (e : Ext.{wC} X (G.obj Y) n) :
    (extAddEquivOfLocalMappedResolution adj P hP hπ Y' n).symm
        (e.comp (Ext.mk₀ (G.map g)) (add_zero n)) =
      ((extAddEquivOfLocalMappedResolution adj P hP hπ Y n).symm e).comp
        (Ext.mk₀ g) (add_zero n) := by
  apply (extAddEquivOfLocalMappedResolution adj P hP hπ Y' n).injective
  rw [AddEquiv.apply_symm_apply, extAddEquivOfLocalMappedResolution_coefficient,
    AddEquiv.apply_symm_apply]

/-- **Source naturality under an actual supplied resolution comparison.**

Let $P'$ be a second supplied resolution with locally projective images and
a quasi-isomorphic mapped augmentation, and let $\phi:P\to P'$ lie over $g:X\to X'$.
For $e\in\operatorname{Ext}^n_D(F(X'),Y)$, the local Ext adjunction commutes with
Yoneda precomposition by $F(g)$ and $g$. The mapped resolution comparison is constructed
from $F(\phi)$ and its actual augmentation equation.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_source
    {X' : C} (P' : ProjectiveResolution X')
    (hP' : ∀ i : ℕ, Projective (F.obj (P'.complex.X i)))
    (hπ' : HomologicalComplex.QuasiIso (ProjectiveResolution.localMappedAugmentation F P'))
    {g : X ⟶ X'} (φ : ProjectiveResolution.Hom P P' g) (Y : D) (n : ℕ)
    (e : Ext.{wD} (F.obj X') Y n) :
    extAddEquivOfLocalMappedResolution adj P hP hπ Y n
        ((Ext.mk₀ (F.map g)).comp e (zero_add n)) =
      (Ext.mk₀ g).comp
        (extAddEquivOfLocalMappedResolution adj P' hP' hπ' Y n e) (zero_add n) := by
  obtain ⟨f, hf, rfl⟩ :=
    (ProjectiveResolution.localMappedResolution F P' hP' hπ').extMk_surjective e (n + 1) rfl
  rw [ProjectiveResolution.mk₀_comp_extMk f (n + 1) rfl hf
      (ProjectiveResolution.localMappedResolutionHom F hP hP' hπ hπ' φ),
    extAddEquivOfLocalMappedResolution_extMk, extAddEquivOfLocalMappedResolution_extMk,
    ProjectiveResolution.mk₀_comp_extMk _ (n + 1) rfl _ φ]
  simp only [ProjectiveResolution.localMappedResolutionHom_hom_f,
    adj.homEquiv_naturality_left]

/-- **Source naturality of the inverse local Ext comparison.**

For the two locally mapped supplied models and an actual comparison
$\phi:P\to P'$ over $g:X\to X'$, the inverse Ext adjunction commutes with
Yoneda pullback by $g$ and $F(g)$. The equality uses the constructed mapped
comparison and the forward source law, without assuming a model-independent output.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_symm_source
    {X' : C} (P' : ProjectiveResolution X')
    (hP' : ∀ i : ℕ, Projective (F.obj (P'.complex.X i)))
    (hπ' : HomologicalComplex.QuasiIso (ProjectiveResolution.localMappedAugmentation F P'))
    {g : X ⟶ X'} (φ : ProjectiveResolution.Hom P P' g) (Y : D) (n : ℕ)
    (e : Ext.{wC} X' (G.obj Y) n) :
    (extAddEquivOfLocalMappedResolution adj P hP hπ Y n).symm
        ((Ext.mk₀ g).comp e (zero_add n)) =
      (Ext.mk₀ (F.map g)).comp
        ((extAddEquivOfLocalMappedResolution adj P' hP' hπ' Y n).symm e) (zero_add n) := by
  apply (extAddEquivOfLocalMappedResolution adj P hP hπ Y n).injective
  rw [AddEquiv.apply_symm_apply,
    extAddEquivOfLocalMappedResolution_source adj P hP hπ P' hP' hπ' φ,
    AddEquiv.apply_symm_apply]

end CategoryTheory.Adjunction
