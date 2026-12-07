/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntRowSplitting
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntColumnQuasiIsoReduction
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitProjectiveComparisonLift

/-!
# The strict augmentation-row comparison of integer CE resolutions

The stored CE homology resolutions make the homology of every nonnegative
resolution row projective. The existing row splitting exhibits its cycles
as retracts of projective terms. Consequently the stored cycle augmentation
is an ordinary projective resolution, not an assumed exactness certificate.

The original degree-zero CE augmentation is epimorphic on terms and on
horizontal cycles. The strict split-projective lifting construction then
produces an actual chain map between the augmentation rows for any input
chain map, with its literal augmentation equation. This is the first row of
the full CE comparison; higher-resolution rows must still be constructed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B : ChainComplex C ℤ}

/-- The actual CE homology-resolution component is the projective homology of the original row. -/
theorem row_homology_projective (P : CartanEilenbergResolutionInt A) (n : ℕ) (q : ℤ) :
    Projective (((P.bicomplex.flip).X (n : ℤ)).homology q) := by
  obtain ⟨R, hR, _⟩ := P.homology_resolution q
  have h : Projective ((hHomologyCx P.bicomplex q).X n) := by
    rw [← hR]
    exact R.projective n
  exact h

/-- The existing row splitting makes cycles a retract of a projective CE term. -/
theorem row_cycles_projective (P : CartanEilenbergResolutionInt A) (n : ℕ) (q : ℤ) :
    Projective (((P.bicomplex.flip).X (n : ℤ)).cycles q) := by
  let K := (P.bicomplex.flip).X (n : ℤ)
  let s := P.rowSplittingNat n
  haveI : Projective (K.X q) := P.projective q (n : ℤ)
  refine ⟨?_⟩
  intro E X f e he
  letI := he
  refine ⟨K.iCycles q ≫ Projective.factorThru (s.cyclesRetraction q ≫ f) e, ?_⟩
  rw [Category.assoc, Projective.factorThru_comp,
    ← Category.assoc, s.iCycles_cyclesRetraction, Category.id_comp]

/-- The original cycle complex and augmentation form an earned native projective resolution. -/
def cyclesResolution (P : CartanEilenbergResolutionInt A) (q : ℤ) :
    ProjectiveResolution (A.cycles q) where
  complex := hCycles P.bicomplex q
  projective n := row_cycles_projective P n q
  π := P.cyclesAugmentation q
  quasiIso := P.quasiIso_cyclesAugmentation q

/-- The augmentation on the original row is epimorphic in every actual term. -/
instance augmentation_term_epi (P : CartanEilenbergResolutionInt A) (q : ℤ) :
    Epi (P.aug.f q) := by
  rw [← P.columnAugmentation_f_zero q]
  change Epi ((P.columnResolution q).π.f 0)
  infer_instance

/-- The same original row augmentation is epimorphic on horizontal cycles. -/
instance augmentation_cycles_epi (P : CartanEilenbergResolutionInt A) (q : ℤ) :
    Epi (cyclesMap P.aug q) := by
  rw [← P.cyclesAugmentation_f_zero q]
  change Epi ((P.cyclesResolution q).π.f 0)
  infer_instance

/-- Construct the actual horizontal chain map on resolution row zero for an arbitrary input map. -/
def augmentationRowComparison (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) :
    (P.bicomplex.flip).X 0 ⟶ (Q.bicomplex.flip).X 0 := by
  haveI (q : ℤ) : Projective (((P.bicomplex.flip).X 0).X q) := P.projective q 0
  haveI (q : ℤ) : Projective (((P.bicomplex.flip).X 0).homology q) :=
    row_homology_projective P 0 q
  exact HomologicalComplex.liftFromSplitProjective (P.rowSplitting 0) Q.aug (P.aug ≫ f)

/-- This constructed row map satisfies the original CE augmentation equation strictly. -/
@[reassoc]
theorem augmentationRowComparison_augmentation (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) :
    augmentationRowComparison P Q f ≫ Q.aug = P.aug ≫ f := by
  haveI (q : ℤ) : Projective (((P.bicomplex.flip).X 0).X q) := P.projective q 0
  haveI (q : ℤ) : Projective (((P.bicomplex.flip).X 0).homology q) :=
    row_homology_projective P 0 q
  exact HomologicalComplex.liftFromSplitProjective_comp (P.rowSplitting 0) Q.aug (P.aug ≫ f)

end CategoryTheory.CartanEilenbergResolutionInt
