/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.QuotientIsomorphisms
public import MathlibExt.Algebra.Lie.QuotientRestriction

/-!
# Coherence of the native Lie quotient isomorphisms

Postcomposition of a coefficient map induces canonical maps on its kernel quotient and its
range. The first isomorphisms commute with those maps. For nested submodules, the third
isomorphism commutes with further quotienting and coefficient change. Every preservation
condition for a map on an intermediate quotient is derived from the original coefficient
map and submodule inclusions, rather than supplied as a comparison square.
-/

@[expose] public section
noncomputable section

universe u v v' w w' w'' w3

namespace LieModuleHom

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N]
  {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L P]

/-- Postcomposition sends the actual range of f into the actual range of g composed with f. -/
def rangeCompMap (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ P) :
    f.range →ₗ⁅R,L⁆ (g.comp f).range :=
  LieModuleHom.codRestrict (g.comp f).range (g.comp f.range.incl) (by
    intro n
    obtain ⟨m, hm⟩ := (LieModuleHom.mem_range f (n : N)).mp n.property
    refine (LieModuleHom.mem_range (g.comp f) (g n)).mpr ⟨m, ?_⟩
    change g (f m) = g (n : N)
    exact congrArg g hm)

/-- The range map is the original coefficient map evaluated on the represented range vector. -/
theorem rangeCompMap_apply (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ P) (n : f.range) :
    (rangeCompMap f g n : P) = g (n : N) := rfl

/-- Identity postcomposition gives the identity on the actual coefficient range. -/
theorem rangeCompMap_id (f : M →ₗ⁅R,L⁆ N) :
    rangeCompMap f LieModuleHom.id = LieModuleHom.id := by
  apply LieModuleHom.ext
  intro n
  apply Subtype.ext
  rfl

section Composition

variable {Q : Type w3} [AddCommGroup Q] [Module R Q] [LieRingModule L Q]

/-- Canonical maps on coefficient ranges respect a second postcomposition. -/
theorem rangeCompMap_comp (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ P)
    (h : P →ₗ⁅R,L⁆ Q) :
    rangeCompMap f (h.comp g) = (rangeCompMap (g.comp f) h).comp (rangeCompMap f g) := by
  apply LieModuleHom.ext
  intro n
  apply Subtype.ext
  rfl

end Composition

section FirstIsomorphism

variable [LieModule R L M]

/-- The first Lie isomorphisms commute with the canonical maps induced by postcomposition. -/
theorem quotKerEquivRange_comp_naturality (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ P) :
    let hK : f.ker ≤ (g.comp f).ker.comap LieModuleHom.id := by
      intro m hm
      change g (f m) = 0
      have h : f m = 0 := hm
      rw [h, map_zero]
    (rangeCompMap f g).comp (quotKerEquivRange f).toLieModuleHom =
      (quotKerEquivRange (g.comp f)).toLieModuleHom.comp
        (LieSubmodule.mapQ f.ker (g.comp f).ker LieModuleHom.id hK) := by
  apply LieModuleHom.ext
  intro q
  obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' f.ker q
  apply Subtype.ext
  change g (quotKerEquivRange f (LieSubmodule.Quotient.mk' f.ker m) : N) =
    (quotKerEquivRange (g.comp f) (LieSubmodule.Quotient.mk' (g.comp f).ker m) : P)
  rw [quotKerEquivRange_mk, quotKerEquivRange_mk]
  rfl

/-- First-isomorphism postcomposition keeps the actual original double coefficient image. -/
theorem quotKerEquivRange_comp_mk (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ P) (m : M) :
    (rangeCompMap f g (quotKerEquivRange f (LieSubmodule.Quotient.mk' f.ker m)) : P) =
      g (f m) := by
  rw [rangeCompMap_apply, quotKerEquivRange_mk]

end FirstIsomorphism

end LieModuleHom

namespace LieSubmodule

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Further quotienting commutes with the actual third-isomorphism comparisons. -/
theorem quotientQuotientEquivQuotient_tower (S T U : LieSubmodule R L M)
    (hST : S ≤ T) (hTU : T ≤ U) :
    let hSU := hST.trans hTU
    let hTUq : T.map (Quotient.mk' S) ≤
        (U.map (Quotient.mk' S)).comap LieModuleHom.id := by
      intro q hq
      obtain ⟨m, hm, hmq⟩ := hq
      exact ⟨m, hTU hm, hmq⟩
    (mapQ T U LieModuleHom.id hTU).comp
        (quotientQuotientEquivQuotient S T hST).toLieModuleHom =
      (quotientQuotientEquivQuotient S U hSU).toLieModuleHom.comp
        (mapQ (T.map (Quotient.mk' S)) (U.map (Quotient.mk' S))
          LieModuleHom.id hTUq) := by
  apply LieModuleHom.ext
  intro q
  obtain ⟨n, rfl⟩ := Quotient.surjective_mk' (T.map (Quotient.mk' S)) q
  obtain ⟨m, rfl⟩ := Quotient.surjective_mk' S n
  rfl

section CoefficientNaturality

variable {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- Raw coefficient preservation gives preservation of the intermediate image submodules. -/
theorem mapQ_preserves_quotient_image (f : M →ₗ⁅R,L⁆ N)
    (S T : LieSubmodule R L M) (S' T' : LieSubmodule R L N)
    (hS : S ≤ S'.comap f) (hT : T ≤ T'.comap f) :
    T.map (Quotient.mk' S) ≤ (T'.map (Quotient.mk' S')).comap (mapQ S S' f hS) := by
  intro q hq
  obtain ⟨m, hm, rfl⟩ := hq
  exact ⟨f m, hT hm, rfl⟩

/-- Third Lie isomorphisms commute with actual coefficient maps preserving the original pair. -/
theorem quotientQuotientEquivQuotient_naturality (f : M →ₗ⁅R,L⁆ N)
    (S T : LieSubmodule R L M) (S' T' : LieSubmodule R L N)
    (hST : S ≤ T) (hS'T' : S' ≤ T') (hS : S ≤ S'.comap f) (hT : T ≤ T'.comap f) :
    (mapQ T T' f hT).comp (quotientQuotientEquivQuotient S T hST).toLieModuleHom =
      (quotientQuotientEquivQuotient S' T' hS'T').toLieModuleHom.comp
        (mapQ (T.map (Quotient.mk' S)) (T'.map (Quotient.mk' S'))
          (mapQ S S' f hS) (mapQ_preserves_quotient_image f S T S' T' hS hT)) := by
  apply LieModuleHom.ext
  intro q
  obtain ⟨n, rfl⟩ := Quotient.surjective_mk' (T.map (Quotient.mk' S)) q
  obtain ⟨m, rfl⟩ := Quotient.surjective_mk' S n
  rfl

/-- The inverse third-isomorphism comparisons satisfy the same actual coefficient square. -/
theorem quotientQuotientEquivQuotient_symm_naturality (f : M →ₗ⁅R,L⁆ N)
    (S T : LieSubmodule R L M) (S' T' : LieSubmodule R L N)
    (hST : S ≤ T) (hS'T' : S' ≤ T') (hS : S ≤ S'.comap f) (hT : T ≤ T'.comap f) :
    (quotientQuotientEquivQuotient S' T' hS'T').symm.toLieModuleHom.comp
        (mapQ T T' f hT) =
      (mapQ (T.map (Quotient.mk' S)) (T'.map (Quotient.mk' S'))
        (mapQ S S' f hS) (mapQ_preserves_quotient_image f S T S' T' hS hT)).comp
          (quotientQuotientEquivQuotient S T hST).symm.toLieModuleHom := by
  apply LieModuleHom.ext
  intro q
  obtain ⟨m, rfl⟩ := Quotient.surjective_mk' T q
  change (quotientQuotientEquivQuotient S' T' hS'T').symm (Quotient.mk' T' (f m)) =
    mapQ (T.map (Quotient.mk' S)) (T'.map (Quotient.mk' S')) (mapQ S S' f hS)
      (mapQ_preserves_quotient_image f S T S' T' hS hT)
        ((quotientQuotientEquivQuotient S T hST).symm (Quotient.mk' T m))
  simp only [quotientQuotientEquivQuotient_symm_mk, mapQ_mk]

end CoefficientNaturality

end LieSubmodule

namespace LieModuleHom

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L' M] [LieModule R L' M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L' N]

/-- The first-isomorphism linear comparison is unchanged by actual Lie restriction. -/
theorem quotKerEquivRange_restrictLieHom (f : L →ₗ⁅R⁆ L') (g : M →ₗ⁅R,L'⁆ N) :
    letI := LieRingModule.compLieHom M f
    letI := LieModule.compLieHom M f
    letI := LieRingModule.compLieHom N f
    (quotKerEquivRange (restrictLieHom f g)).toLinearEquiv =
      (quotKerEquivRange g).toLinearEquiv := by
  letI := LieRingModule.compLieHom M f
  letI := LieModule.compLieHom M f
  letI := LieRingModule.compLieHom N f
  simp only [quotKerEquivRange_toLinearEquiv, restrictLieHom_toLinearMap]
  rfl

/-- Restriction preserves the native surjective first-isomorphism comparison and its values. -/
theorem quotKerEquivOfSurjective_restrictLieHom (f : L →ₗ⁅R⁆ L')
    (g : M →ₗ⁅R,L'⁆ N) (hg : Function.Surjective g) :
    letI := LieRingModule.compLieHom M f
    letI := LieModule.compLieHom M f
    letI := LieRingModule.compLieHom N f
    let hg' : Function.Surjective (restrictLieHom f g) := by
      intro n
      obtain ⟨m, hm⟩ := hg n
      exact ⟨m, hm⟩
    (quotKerEquivOfSurjective (restrictLieHom f g) hg').toLinearEquiv =
      (quotKerEquivOfSurjective g hg).toLinearEquiv := by
  letI := LieRingModule.compLieHom M f
  letI := LieModule.compLieHom M f
  letI := LieRingModule.compLieHom N f
  simp only [quotKerEquivOfSurjective_toLinearEquiv, restrictLieHom_toLinearMap]
  rfl

end LieModuleHom

namespace LieSubmodule

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L' M] [LieModule R L' M]

/-- Native third-isomorphism comparisons commute with restriction of the Lie action. -/
theorem quotientQuotientEquivQuotient_restrictLieHom (f : L →ₗ⁅R⁆ L')
    (S T : LieSubmodule R L' M) (h : S ≤ T) :
    letI := LieRingModule.compLieHom M f
    letI := LieModule.compLieHom M f
    let h' : restrictLieHom f S ≤ restrictLieHom f T := by
      intro m hm
      exact h hm
    (quotientQuotientEquivQuotient (restrictLieHom f S) (restrictLieHom f T) h').toLinearEquiv =
      (quotientQuotientEquivQuotient S T h).toLinearEquiv := by
  letI := LieRingModule.compLieHom M f
  letI := LieModule.compLieHom M f
  simp only [quotientQuotientEquivQuotient_toLinearEquiv, restrictLieHom_toSubmodule]
  rfl

end LieSubmodule
