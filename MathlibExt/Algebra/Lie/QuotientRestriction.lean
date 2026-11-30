/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.QuotientUniversal
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Restriction of Lie coefficients and their native quotients

Restriction along a Lie homomorphism uses the native pulled-back action. A stable submodule
retains its underlying ground-linear submodule, and restriction of coefficient maps retains
their values. The quotient comparison uses the native quotient equivalence and intertwines
the actual quotient actions. Identity, composition and coefficient naturality hold on these
same quotient carriers, without choosing a comparison as input.
-/

@[expose] public section
noncomputable section

universe u v v' v'' w w' w''

namespace LieSubmodule

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L' M]

/-- A stable submodule remains stable for the native action pulled back along f. -/
def restrictLieHom (f : L →ₗ⁅R⁆ L') (S : LieSubmodule R L' M) :
    letI := LieRingModule.compLieHom M f
    LieSubmodule R L M := by
  letI := LieRingModule.compLieHom M f
  exact
    { S.toSubmodule with
      lie_mem := by
        intro x m hm
        exact S.lie_mem (x := f x) hm }

/-- Lie restriction retains the original ground-linear submodule and coefficient carrier. -/
theorem restrictLieHom_toSubmodule (f : L →ₗ⁅R⁆ L') (S : LieSubmodule R L' M) :
    letI := LieRingModule.compLieHom M f
    (restrictLieHom f S).toSubmodule = S.toSubmodule := rfl

/-- Restriction retains actual membership in the stable coefficient submodule. -/
theorem mem_restrictLieHom (f : L →ₗ⁅R⁆ L') (S : LieSubmodule R L' M) (m : M) :
    letI := LieRingModule.compLieHom M f
    m ∈ restrictLieHom f S ↔ m ∈ S := Iff.rfl

/-- The quotient of restricted coefficients identifies through the native quotient carrier. -/
def restrictQuotientLinearEquiv (f : L →ₗ⁅R⁆ L') (S : LieSubmodule R L' M) :
    letI := LieRingModule.compLieHom M f
    (M ⧸ restrictLieHom f S) ≃ₗ[R] M ⧸ S := by
  letI := LieRingModule.compLieHom M f
  exact Submodule.quotEquivOfEq (restrictLieHom f S).toSubmodule S.toSubmodule rfl

/-- Restriction and quotient comparison retain every represented coefficient. -/
theorem restrictQuotientLinearEquiv_mk (f : L →ₗ⁅R⁆ L')
    (S : LieSubmodule R L' M) (m : M) :
    letI := LieRingModule.compLieHom M f
    restrictQuotientLinearEquiv f S (Submodule.Quotient.mk m) =
      (Submodule.Quotient.mk m : M ⧸ S) :=
  Submodule.quotEquivOfEq_mk _ _ rfl m

/-- The inverse quotient comparison retains the same represented coefficient. -/
theorem restrictQuotientLinearEquiv_symm_mk (f : L →ₗ⁅R⁆ L')
    (S : LieSubmodule R L' M) (m : M) :
    letI := LieRingModule.compLieHom M f
    (restrictQuotientLinearEquiv f S).symm (Submodule.Quotient.mk m) =
      (Submodule.Quotient.mk m : M ⧸ restrictLieHom f S) := by
  letI := LieRingModule.compLieHom M f
  apply (restrictQuotientLinearEquiv f S).injective
  rw [LinearEquiv.apply_symm_apply, restrictQuotientLinearEquiv_mk]

/-- The quotient comparison for the identity Lie homomorphism is the actual identity. -/
theorem restrictQuotientLinearEquiv_id (S : LieSubmodule R L' M) :
    restrictQuotientLinearEquiv (LieHom.id : L' →ₗ⁅R⁆ L') S = LinearEquiv.refl R (M ⧸ S) := by
  apply LinearEquiv.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ m => rfl

section QuotientActions

variable [LieModule R L' M]

/-- Native quotient actions commute with the restriction comparison at every Lie generator. -/
theorem restrictQuotientLinearEquiv_action (f : L →ₗ⁅R⁆ L')
    (S : LieSubmodule R L' M) (x : L) :
    letI := LieRingModule.compLieHom M f
    letI := LieModule.compLieHom M f
    (restrictQuotientLinearEquiv f S).toLinearMap.comp
        (LieSubmodule.Quotient.actionAsEndoMap (restrictLieHom f S) x) =
      (LieSubmodule.Quotient.actionAsEndoMap S (f x)).comp
        (restrictQuotientLinearEquiv f S).toLinearMap := by
  letI := LieRingModule.compLieHom M f
  letI := LieModule.compLieHom M f
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ m => rfl

end QuotientActions

section Composition

variable {L'' : Type v''} [LieRing L''] [LieAlgebra R L'']
  {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L'' P]

/-- Successive restrictions retain the same native stable submodule under Lie composition. -/
theorem restrictLieHom_comp_toSubmodule (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'')
    (S : LieSubmodule R L'' P) :
    letI := LieRingModule.compLieHom P g
    letI := LieRingModule.compLieHom P (g.comp f)
    (restrictLieHom f (restrictLieHom g S)).toSubmodule =
      (restrictLieHom (g.comp f) S).toSubmodule := rfl

/-- Successive quotient comparisons agree with comparison along the composite Lie map. -/
theorem restrictQuotientLinearEquiv_comp (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'')
    (S : LieSubmodule R L'' P) :
    letI := LieRingModule.compLieHom P g
    restrictQuotientLinearEquiv (g.comp f) S =
      (restrictQuotientLinearEquiv f (restrictLieHom g S)).trans
        (restrictQuotientLinearEquiv g S) := by
  letI := LieRingModule.compLieHom P g
  apply LinearEquiv.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ m => rfl

end Composition

end LieSubmodule

namespace LieModuleHom

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L' M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L' N]

/-- A coefficient Lie map is equivariant for the actual restricted source and target actions. -/
def restrictLieHom (f : L →ₗ⁅R⁆ L') (g : M →ₗ⁅R,L'⁆ N) :
    letI := LieRingModule.compLieHom M f
    letI := LieRingModule.compLieHom N f
    M →ₗ⁅R,L⁆ N := by
  letI := LieRingModule.compLieHom M f
  letI := LieRingModule.compLieHom N f
  exact
    { g.toLinearMap with
      map_lie' := by
        intro x m
        exact g.map_lie (f x) m }

/-- Restricting coefficient actions retains the actual ground-linear coefficient map. -/
theorem restrictLieHom_toLinearMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ⁅R,L'⁆ N) :
    letI := LieRingModule.compLieHom M f
    letI := LieRingModule.compLieHom N f
    (restrictLieHom f g).toLinearMap = g.toLinearMap := rfl

/-- Restriction of the identity coefficient map is the actual identity. -/
theorem restrictLieHom_id (f : L →ₗ⁅R⁆ L') :
    letI := LieRingModule.compLieHom M f
    restrictLieHom f (LieModuleHom.id : M →ₗ⁅R,L'⁆ M) = LieModuleHom.id := by
  letI := LieRingModule.compLieHom M f
  apply LieModuleHom.ext
  intro m
  rfl

section Composition

variable {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L' P]

/-- Restriction respects composition of actual coefficient maps in independent universes. -/
theorem restrictLieHom_comp (f : L →ₗ⁅R⁆ L') (g : M →ₗ⁅R,L'⁆ N)
    (h : N →ₗ⁅R,L'⁆ P) :
    letI := LieRingModule.compLieHom M f
    letI := LieRingModule.compLieHom N f
    letI := LieRingModule.compLieHom P f
    restrictLieHom f (h.comp g) = (restrictLieHom f h).comp (restrictLieHom f g) := by
  letI := LieRingModule.compLieHom M f
  letI := LieRingModule.compLieHom N f
  letI := LieRingModule.compLieHom P f
  apply LieModuleHom.ext
  intro m
  rfl

end Composition

end LieModuleHom

namespace LieSubmodule

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L' M] [LieModule R L' M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]

/-- Quotient coefficient change commutes with the actual restriction quotient comparisons. -/
theorem restrictQuotientLinearEquiv_naturality (f : L →ₗ⁅R⁆ L')
    (g : M →ₗ⁅R,L'⁆ N) (S : LieSubmodule R L' M) (T : LieSubmodule R L' N)
    (h : S ≤ T.comap g) :
    letI := LieRingModule.compLieHom M f
    letI := LieModule.compLieHom M f
    letI := LieRingModule.compLieHom N f
    letI := LieModule.compLieHom N f
    let h' : restrictLieHom f S ≤
        (restrictLieHom f T).comap (LieModuleHom.restrictLieHom f g) := by
      intro m hm
      change g m ∈ T
      change m ∈ S at hm
      exact h hm
    (restrictQuotientLinearEquiv f T).toLinearMap.comp
        (mapQ (restrictLieHom f S) (restrictLieHom f T)
          (LieModuleHom.restrictLieHom f g) h').toLinearMap =
      (mapQ S T g h).toLinearMap.comp (restrictQuotientLinearEquiv f S).toLinearMap := by
  letI := LieRingModule.compLieHom M f
  letI := LieModule.compLieHom M f
  letI := LieRingModule.compLieHom N f
  letI := LieModule.compLieHom N f
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ m => rfl

end LieSubmodule
