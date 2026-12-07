/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionComposition
public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarExtensionPureFunctor
public import MathlibExt.Algebra.Homology.ShortComplex.LeftHomologyFunctorIso
public import MathlibExt.Algebra.Homology.ShortComplex.LeftHomologyCompositionOfPreservedData

/-!
# Actual homology comparison in a nonflat scalar tower

Pure nonnegative complexes remain pure after either native scalar
extension. The direct and successive scalar-extension homology
comparisons agree through actual native balanced cancellation.
Only the actual term flatness and actual native homology flatness
of the original complex are supplied.

The intermediate scalar extension need not be exact on all modules.
Its preservation at the actual intermediate complex is earned.
Original scalar and carrier universes remain independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w x

namespace HomologicalComplex.ScalarBaseChange

variable {R : Type u} {S : Type v} {T : Type w}
  [CommRing R] [CommRing S] [CommRing T]
local notation "MR" => ModuleCat.{max u v w x} R
local notation "MS" => ModuleCat.{max u v w x} S
local notation "MT" => ModuleCat.{max u v w x} T
local notation "ChR" => ChainComplex MR ℕ
local notation "E" => ModuleCat.extendScalars

/-- The actual direct and successive scalar extensions of a native nonnegative complex agree. -/
def extensionCompComplexIso (f : R →+* S) (g : S →+* T) (K : ChR) :
    (extension (g.comp f)).obj K ≅ (extension g).obj ((extension f).obj K) :=
  Hom.isoOfComponents
    (fun n => (ModuleCat.ScalarBaseChange.extensionCompIso f g).app (K.X n))
    (fun i j _ => ((ModuleCat.ScalarBaseChange.extensionCompIso f g).hom.naturality
      (K.d i j)).symm)

/-- Its actual component is the original native balanced cancellation comparison. -/
@[simp] theorem extensionCompComplexIso_hom_f (f : R →+* S) (g : S →+* T)
    (K : ChR) (n : ℕ) :
    (extensionCompComplexIso f g K).hom.f n =
      (ModuleCat.ScalarBaseChange.extensionCompIso f g).hom.app (K.X n) := rfl

/-- The inverse comparison retains the actual inverse balanced cancellation component. -/
@[simp] theorem extensionCompComplexIso_inv_f (f : R →+* S) (g : S →+* T)
    (K : ChR) (n : ℕ) :
    (extensionCompComplexIso f g K).inv.f n =
      (ModuleCat.ScalarBaseChange.extensionCompIso f g).inv.app (K.X n) := rfl

/-- The actual direct-to-successive complex comparison is natural in original chain maps. -/
@[reassoc]
theorem extensionCompComplexIso_naturality (f : R →+* S) (g : S →+* T)
    {K L : ChR} (h : K ⟶ L) :
    (extension (g.comp f)).map h ≫ (extensionCompComplexIso f g L).hom =
      (extensionCompComplexIso f g K).hom ≫ (extension g).map ((extension f).map h) := by
  ext n
  exact (ModuleCat.ScalarBaseChange.extensionCompIso f g).hom.naturality (h.f n)

variable (f : R →+* S) (g : S →+* T) (K : ChR)
  (hX : ∀ n : ℕ, Module.Flat R (K.X n))
  (hH : ∀ n : ℕ, Module.Flat R (K.homology n))

/-- The actual intermediate term family is flat over its original intermediate scalar ring. -/
theorem intermediate_terms_flat (n : ℕ) : Module.Flat S (((extension f).obj K).X n) :=
  extension_terms_flat f K hX n

/-- The actual intermediate native homology is flat, earned by the first comparison. -/
theorem intermediate_homology_flat (n : ℕ) :
    Module.Flat S (((extension f).obj K).homology n) :=
  scalarExtension_homology_flat f K hX hH n

/-- The actual composite functor preserves original left homology by direct pure-complex comparison. -/
theorem scalarTower_preservesLeftHomology (n : ℕ) :
    ((E f : MR ⥤ MS) ⋙ (E g : MS ⥤ MT)).PreservesLeftHomologyOf (K.sc n) := by
  letI := extension_preservesLeftHomology (g.comp f) K hX hH n
  exact ShortComplex.preservesLeftHomologyOf_natIso (K.sc n)
    (ModuleCat.ScalarBaseChange.extensionCompIso f g)

/-- Direct and successive native scalar-extension homology comparisons have the same actual value. -/
@[reassoc]
theorem scalarExtensionHomologyIso_comp (n : ℕ) :
    homologyMap (extensionCompComplexIso f g K).hom n ≫
        (scalarExtensionHomologyIso g ((extension f).obj K)
          (intermediate_terms_flat f K hX) (intermediate_homology_flat f K hX hH) n).hom ≫
        (E g).map (scalarExtensionHomologyIso f K hX hH n).hom =
      (scalarExtensionHomologyIso (g.comp f) K hX hH n).hom ≫
        (ModuleCat.ScalarBaseChange.extensionCompIso f g).hom.app (K.homology n) := by
  letI := extension_preservesLeftHomology f K hX hH n
  letI := extension_preservesLeftHomology g ((extension f).obj K)
    (intermediate_terms_flat f K hX) (intermediate_homology_flat f K hX hH) n
  letI := scalarTower_preservesLeftHomology f g K hX hH n
  letI := extension_preservesLeftHomology (g.comp f) K hX hH n
  have h := ShortComplex.mapHomologyIso_natIso_hom (K.sc n)
    (ModuleCat.ScalarBaseChange.extensionCompIso f g)
  rw [ShortComplex.mapHomologyIso_comp_hom_of_preservesLeft] at h
  exact h

/-- The actual direct and successive cycles comparisons agree in the same scalar tower. -/
@[reassoc]
theorem scalarExtensionCyclesIso_comp (n : ℕ) :
    cyclesMap (extensionCompComplexIso f g K).hom n ≫
        (scalarExtensionCyclesIso g ((extension f).obj K)
          (intermediate_terms_flat f K hX) (intermediate_homology_flat f K hX hH) n).hom ≫
        (E g).map (scalarExtensionCyclesIso f K hX hH n).hom =
      (scalarExtensionCyclesIso (g.comp f) K hX hH n).hom ≫
        (ModuleCat.ScalarBaseChange.extensionCompIso f g).hom.app (K.cycles n) := by
  letI := extension_preservesLeftHomology f K hX hH n
  letI := extension_preservesLeftHomology g ((extension f).obj K)
    (intermediate_terms_flat f K hX) (intermediate_homology_flat f K hX hH) n
  letI := scalarTower_preservesLeftHomology f g K hX hH n
  letI := extension_preservesLeftHomology (g.comp f) K hX hH n
  have h := ShortComplex.mapCyclesIso_natIso_hom (K.sc n)
    (ModuleCat.ScalarBaseChange.extensionCompIso f g)
  rw [ShortComplex.mapCyclesIso_comp_hom_of_preservesLeft] at h
  exact h

/-- The same actual comparison is an equality of complete native isomorphism paths. -/
theorem scalarExtensionHomologyIso_comp_path (n : ℕ) :
    (HomologicalComplex.homologyFunctor MT (.down ℕ) n).mapIso (extensionCompComplexIso f g K) ≪≫
        scalarExtensionHomologyIso g ((extension f).obj K)
          (intermediate_terms_flat f K hX) (intermediate_homology_flat f K hX hH) n ≪≫
        (E g).mapIso (scalarExtensionHomologyIso f K hX hH n) =
      scalarExtensionHomologyIso (g.comp f) K hX hH n ≪≫
        (ModuleCat.ScalarBaseChange.extensionCompIso f g).app (K.homology n) := by
  apply Iso.ext
  exact scalarExtensionHomologyIso_comp f g K hX hH n

/-- The actual inverse homology path is the inverse of the same earned path. -/
theorem scalarExtensionHomologyIso_comp_inverse_path (n : ℕ) :
    (E g).map (scalarExtensionHomologyIso f K hX hH n).inv ≫
        (scalarExtensionHomologyIso g ((extension f).obj K)
          (intermediate_terms_flat f K hX) (intermediate_homology_flat f K hX hH) n).inv ≫
        homologyMap (extensionCompComplexIso f g K).inv n =
      (ModuleCat.ScalarBaseChange.extensionCompIso f g).inv.app (K.homology n) ≫
        (scalarExtensionHomologyIso (g.comp f) K hX hH n).inv := by
  have h := congrArg Iso.inv (scalarExtensionHomologyIso_comp_path f g K hX hH n)
  exact h

end HomologicalComplex.ScalarBaseChange
