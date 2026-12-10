/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveExtTorDuality

/-!
# Coefficient variance of the ground-injective Ext–Tor comparison

An actual right enveloping map `N → N'` gives the native balanced Tor
map and the opposite Hom-coefficient map `Hom_R(N',I) → Hom_R(N,I)`.
The Ext–Tor comparison identifies these maps by precomposition with Tor.
A ground target map between injective targets gives postcomposition on
both sides. The signed CE square and the native homology preservation
square prove the variance statements before any class is selected.

The Tor maps are the already-defined native derived coefficient maps.
Neither coefficient flatness nor a desired Ext comparison is an input.
-/

@[expose] public section
noncomputable section

universe u v w z

open CategoryTheory Opposite MulOpposite
open scoped ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]

local notation "U" => UniversalEnvelopingAlgebra R L

variable {N N' : ModuleCat.{max u v w z} Uᵐᵒᵖ}
  (I : ModuleCat.{max u v w z} R) [Injective I]

private abbrev torMap (g : N ⟶ N') (n : ℕ) :
    projectiveDualityTor R L N n ⟶ projectiveDualityTor R L N' n :=
  (ModuleCat.BalancedTensor.groundCoefficientDerivedMap R g n).app
    (liftedEnvelopingTrivial.{u, v, max u v w z} R L)

/-- Precomposition with the actual native right-coefficient Tor map. -/
def projectiveTorHomPrecomp (g : N ⟶ N') (n : ℕ) :
    ModuleCat.of R (projectiveDualityTor R L N' n →ₗ[R] I) ⟶
      ModuleCat.of R (projectiveDualityTor R L N n →ₗ[R] I) :=
  ModuleCat.ofHom
    { toFun := fun f => f.comp (torMap R L g n).hom
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Cochain duality and native Hom homology preservation give the
coefficient square on represented Hom from original CE homology. -/
@[reassoc]
theorem projectiveCoefficientDualCohomologyIso_naturality
    (g : N ⟶ N') (n : ℕ) :
    HomologicalComplex.homologyMap
        (projectiveCoefficientCochainMap R L
          (ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U g I)) n ≫
      (projectiveCoefficientDualCohomologyIso R L N I n).hom =
    (projectiveCoefficientDualCohomologyIso R L N' I n).hom ≫
      ((linearYoneda R (ModuleCat.{max u v w z} R)).obj I).map
        (HomologicalComplex.homologyMap (projectiveRightDualityCoefficientMap R L N g) n).op := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{max u v w z} R) (ComplexShape.up ℕ) n
  let a := projectiveCoefficientCochainMap R L
    (ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U g I)
  let b := projectiveRightDualityCoefficientMap R L N g
  let e := projectiveCoefficientDualCochainIso R L N I
  let e' := projectiveCoefficientDualCochainIso R L N' I
  have hE : H.map a ≫ H.map e.hom = H.map e'.hom ≫ H.map
      (HomologicalComplex.linearDualMap R (ModuleCat.{max u v w z} R) I (ComplexShape.down ℕ) b) := by
    simpa only [Functor.map_comp] using congrArg (fun f => H.map f)
      (projectiveCoefficientDualCochainIso_naturality_coefficient R L N I g)
  have hD := HomologicalComplex.linearDualHomologyIso_naturality R
    (ModuleCat.{max u v w z} R) I (ComplexShape.down ℕ) b n
  change H.map a ≫ (H.map e.hom ≫ _) = (H.map e'.hom ≫ _) ≫ _
  rw [← Category.assoc, hE, Category.assoc, hD]
  simp only [Category.assoc]

private theorem inverseTorComparison_naturality (g : N ⟶ N') (n : ℕ) :
    (projectiveRightCoefficientHomologyIsoTorAt.{u, v, z, w} R L N n).inv ≫
      HomologicalComplex.homologyMap (projectiveRightDualityCoefficientMap R L N g) n =
    torMap R L g n ≫
      (projectiveRightCoefficientHomologyIsoTorAt.{u, v, z, w} R L N' n).inv := by
  have h := projectiveRightCoefficientHomologyIsoTorAt_coefficient_naturality.{u, v, z, w} R L g n
  have h' := congrArg (fun f =>
    (projectiveRightCoefficientHomologyIsoTorAt.{u, v, z, w} R L N n).inv ≫ f ≫
      (projectiveRightCoefficientHomologyIsoTorAt.{u, v, z, w} R L N' n).inv) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h'

/-- The signed projective CE/Tor comparison has the correct coefficient
variance after actual ground-linear dualization. -/
@[reassoc]
theorem projectiveCoefficientCohomologyIsoTorHom_naturality
    (g : N ⟶ N') (n : ℕ) :
    HomologicalComplex.homologyMap
        (projectiveCoefficientCochainMap R L
          (ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U g I)) n ≫
      (projectiveCoefficientCohomologyIsoTorHom R L N I n).hom =
    (projectiveCoefficientCohomologyIsoTorHom R L N' I n).hom ≫
      projectiveTorHomPrecomp R L I g n := by
  let F := (linearYoneda R (ModuleCat.{max u v w z} R)).obj I
  let a := HomologicalComplex.homologyMap
    (projectiveCoefficientCochainMap R L (ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U g I)) n
  let b := HomologicalComplex.homologyMap (projectiveRightDualityCoefficientMap R L N g) n
  let d := (projectiveCoefficientDualCohomologyIso R L N I n).hom
  let d' := (projectiveCoefficientDualCohomologyIso R L N' I n).hom
  let e := projectiveRightCoefficientHomologyIsoTorAt.{u, v, z, w} R L N n
  let e' := projectiveRightCoefficientHomologyIsoTorAt.{u, v, z, w} R L N' n
  let l := (ModuleCat.homLinearEquiv (S := R) :
    (projectiveDualityTor R L N n ⟶ I) ≃ₗ[R] (projectiveDualityTor R L N n →ₗ[R] I)).toModuleIso
  let l' := (ModuleCat.homLinearEquiv (S := R) :
    (projectiveDualityTor R L N' n ⟶ I) ≃ₗ[R] (projectiveDualityTor R L N' n →ₗ[R] I)).toModuleIso
  have hD : a ≫ d = d' ≫ F.map b.op :=
    projectiveCoefficientDualCohomologyIso_naturality R L I g n
  have hT : F.map b.op ≫ F.map e.inv.op = F.map e'.inv.op ≫ F.map (torMap R L g n).op := by
    have h := congrArg (fun f => F.map f.op) (inverseTorComparison_naturality R L g n)
    simpa only [Quiver.Hom.op_comp, Functor.map_comp] using h
  have hL : F.map (torMap R L g n).op ≫ l.hom = l'.hom ≫ projectiveTorHomPrecomp R L I g n := by
    apply ModuleCat.hom_ext
    ext f t
    rfl
  change a ≫ (d ≫ F.map e.inv.op ≫ l.hom) =
    (d' ≫ F.map e'.inv.op ≫ l'.hom) ≫ projectiveTorHomPrecomp R L I g n
  calc
    _ = (a ≫ d) ≫ F.map e.inv.op ≫ l.hom := by simp only [Category.assoc]
    _ = (d' ≫ F.map b.op) ≫ F.map e.inv.op ≫ l.hom := by rw [hD]
    _ = d' ≫ (F.map b.op ≫ F.map e.inv.op) ≫ l.hom := by simp only [Category.assoc]
    _ = d' ≫ (F.map e'.inv.op ≫ F.map (torMap R L g n).op) ≫ l.hom := by rw [hT]
    _ = (d' ≫ F.map e'.inv.op) ≫ (F.map (torMap R L g n).op ≫ l.hom) := by simp only [Category.assoc]
    _ = (d' ≫ F.map e'.inv.op) ≫ (l'.hom ≫ projectiveTorHomPrecomp R L I g n) := by rw [hL]
    _ = _ := by simp only [Category.assoc]

/-- The existing native Ext coefficient map corresponds to
precomposition with the existing native Tor coefficient map. -/
@[reassoc]
theorem projectiveExtIsoTorHom_naturality_coefficient
    (g : N ⟶ N') (n : ℕ) :
    (projectiveLeftExtFunctor R L n).map
        (ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U g I) ≫
      (projectiveExtIsoTorHom R L N I n).hom =
    (projectiveExtIsoTorHom R L N' I n).hom ≫ projectiveTorHomPrecomp R L I g n := by
  apply (cancel_epi (leftCoefficientHomologyIsoExtOfProjective R L
    (ModuleCat.BalancedTensor.rightCoefficientHom R U N' I) n).hom).1
  rw [← Category.assoc, ← leftCoefficientHomologyIsoExtOfProjective_naturality,
    Category.assoc, projectiveExtIsoTorHom_comp_cohomology,
    ← Category.assoc, projectiveExtIsoTorHom_comp_cohomology]
  exact projectiveCoefficientCohomologyIsoTorHom_naturality R L I g n

/-- Postcomposition with an actual ground target morphism on Tor Hom. -/
def projectiveTorHomPostcomp (N : ModuleCat.{max u v w z} Uᵐᵒᵖ)
    {I' : ModuleCat.{max u v w z} R} (h : I ⟶ I') (n : ℕ) :
    ModuleCat.of R (projectiveDualityTor R L N n →ₗ[R] I) ⟶
      ModuleCat.of R (projectiveDualityTor R L N n →ₗ[R] I') :=
  ModuleCat.ofHom
    { toFun := fun f => h.hom.comp f
      map_add' f g := by ext t; exact h.hom.map_add (f t) (g t)
      map_smul' r f := by ext t; exact h.hom.map_smul r (f t) }

/-- The native dual-homology comparison is covariant in every injective
ground target, with actual coefficient postcomposition on the left. -/
@[reassoc]
theorem projectiveCoefficientDualCohomologyIso_naturality_target
    (N : ModuleCat.{max u v w z} Uᵐᵒᵖ)
    {I' : ModuleCat.{max u v w z} R} [Injective I'] (h : I ⟶ I') (n : ℕ) :
    HomologicalComplex.homologyMap
        (projectiveCoefficientCochainMap R L
          (ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N h)) n ≫
      (projectiveCoefficientDualCohomologyIso R L N I' n).hom =
    (projectiveCoefficientDualCohomologyIso R L N I n).hom ≫
      ((linearYoneda R (ModuleCat.{max u v w z} R)).map h).app
        (op ((rightEnvelopingCoefficientComplex R L N).homology n)) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{max u v w z} R) (ComplexShape.up ℕ) n
  let a := projectiveCoefficientCochainMap R L
    (ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N h)
  let e := projectiveCoefficientDualCochainIso R L N I
  let e' := projectiveCoefficientDualCochainIso R L N I'
  have hE : H.map a ≫ H.map e'.hom = H.map e.hom ≫ H.map
      (HomologicalComplex.linearDualTargetMap R (ModuleCat.{max u v w z} R) I (ComplexShape.down ℕ)
        h (rightEnvelopingCoefficientComplex R L N)) := by
    simpa only [Functor.map_comp] using congrArg (fun f => H.map f)
      (projectiveCoefficientDualCochainIso_naturality_target R L N I h)
  have hD := HomologicalComplex.linearDualHomologyIso_naturality_target R
    (ModuleCat.{max u v w z} R) I (ComplexShape.down ℕ) h (rightEnvelopingCoefficientComplex R L N) n
  change H.map a ≫ (H.map e'.hom ≫ _) = (H.map e.hom ≫ _) ≫ _
  rw [← Category.assoc, hE, Category.assoc, hD]
  simp only [Category.assoc]

/-- The CE/Tor functional comparison is covariant in the actual ground
target, after both native homology and tensor-coordinate comparisons. -/
@[reassoc]
theorem projectiveCoefficientCohomologyIsoTorHom_naturality_target
    (N : ModuleCat.{max u v w z} Uᵐᵒᵖ)
    {I' : ModuleCat.{max u v w z} R} [Injective I'] (h : I ⟶ I') (n : ℕ) :
    HomologicalComplex.homologyMap
        (projectiveCoefficientCochainMap R L
          (ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N h)) n ≫
      (projectiveCoefficientCohomologyIsoTorHom R L N I' n).hom =
    (projectiveCoefficientCohomologyIsoTorHom R L N I n).hom ≫
      projectiveTorHomPostcomp R L I N h n := by
  let F := (linearYoneda R (ModuleCat.{max u v w z} R)).obj I
  let G := (linearYoneda R (ModuleCat.{max u v w z} R)).obj I'
  let τ := (linearYoneda R (ModuleCat.{max u v w z} R)).map h
  let a := HomologicalComplex.homologyMap
    (projectiveCoefficientCochainMap R L
      (ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N h)) n
  let d := (projectiveCoefficientDualCohomologyIso R L N I n).hom
  let d' := (projectiveCoefficientDualCohomologyIso R L N I' n).hom
  let e := projectiveRightCoefficientHomologyIsoTorAt.{u, v, z, w} R L N n
  let l := (ModuleCat.homLinearEquiv (S := R) :
    (projectiveDualityTor R L N n ⟶ I) ≃ₗ[R] (projectiveDualityTor R L N n →ₗ[R] I)).toModuleIso
  let l' := (ModuleCat.homLinearEquiv (S := R) :
    (projectiveDualityTor R L N n ⟶ I') ≃ₗ[R] (projectiveDualityTor R L N n →ₗ[R] I')).toModuleIso
  have hD : a ≫ d' = d ≫ τ.app (op ((rightEnvelopingCoefficientComplex R L N).homology n)) :=
    projectiveCoefficientDualCohomologyIso_naturality_target R L I N h n
  have hT : τ.app (op ((rightEnvelopingCoefficientComplex R L N).homology n)) ≫
      G.map e.inv.op = F.map e.inv.op ≫ τ.app (op (projectiveDualityTor R L N n)) :=
    (τ.naturality e.inv.op).symm
  have hL : τ.app (op (projectiveDualityTor R L N n)) ≫ l'.hom =
      l.hom ≫ projectiveTorHomPostcomp R L I N h n := by
    apply ModuleCat.hom_ext
    ext f t
    rfl
  change a ≫ (d' ≫ G.map e.inv.op ≫ l'.hom) =
    (d ≫ F.map e.inv.op ≫ l.hom) ≫ projectiveTorHomPostcomp R L I N h n
  calc
    _ = (a ≫ d') ≫ G.map e.inv.op ≫ l'.hom := by simp only [Category.assoc]
    _ = (d ≫ τ.app (op ((rightEnvelopingCoefficientComplex R L N).homology n))) ≫
        G.map e.inv.op ≫ l'.hom := by rw [hD]
    _ = d ≫ (τ.app (op ((rightEnvelopingCoefficientComplex R L N).homology n)) ≫
        G.map e.inv.op) ≫ l'.hom := by simp only [Category.assoc]
    _ = d ≫ (F.map e.inv.op ≫ τ.app (op (projectiveDualityTor R L N n))) ≫ l'.hom := by rw [hT]
    _ = (d ≫ F.map e.inv.op) ≫ (τ.app (op (projectiveDualityTor R L N n)) ≫ l'.hom) := by
        simp only [Category.assoc]
    _ = (d ≫ F.map e.inv.op) ≫ (l.hom ≫ projectiveTorHomPostcomp R L I N h n) := by rw [hL]
    _ = _ := by simp only [Category.assoc]

/-- The actual native Ext coefficient map for a ground target morphism
is ordinary postcomposition on the corresponding Tor functionals. -/
@[reassoc]
theorem projectiveExtIsoTorHom_naturality_target
    (N : ModuleCat.{max u v w z} Uᵐᵒᵖ)
    {I' : ModuleCat.{max u v w z} R} [Injective I'] (h : I ⟶ I') (n : ℕ) :
    (projectiveLeftExtFunctor R L n).map
        (ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N h) ≫
      (projectiveExtIsoTorHom R L N I' n).hom =
    (projectiveExtIsoTorHom R L N I n).hom ≫ projectiveTorHomPostcomp R L I N h n := by
  apply (cancel_epi (leftCoefficientHomologyIsoExtOfProjective R L
    (ModuleCat.BalancedTensor.rightCoefficientHom R U N I) n).hom).1
  rw [← Category.assoc, ← leftCoefficientHomologyIsoExtOfProjective_naturality,
    Category.assoc, projectiveExtIsoTorHom_comp_cohomology,
    ← Category.assoc, projectiveExtIsoTorHom_comp_cohomology]
  exact projectiveCoefficientCohomologyIsoTorHom_naturality_target R L I N h n

end ChevalleyEilenberg
