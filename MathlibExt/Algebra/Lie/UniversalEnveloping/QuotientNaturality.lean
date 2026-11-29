/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.QuotientUniversal
public import MathlibExt.Algebra.Lie.QuotientIsomorphisms
public import MathlibExt.Algebra.Lie.UniversalEnveloping.Quotient
public import MathlibExt.Algebra.Lie.UniversalEnveloping.CoefficientTransport

/-!
# Naturality of enveloping quotient transport

Native Lie quotient descent commutes with extension of coefficient actions to the universal
enveloping algebra. The comparison is an equality of the actual quotient maps, not a choice of
an isomorphic target. Joint changes of Lie algebra and coefficient module descend through the
same quotients, using native scalar restriction along the induced enveloping-algebra map.
Every coefficient carrier and Lie algebra may lie in its own universe.
-/

@[expose] public section
noncomputable section

universe u v v' w w' w''

namespace LieModuleEquiv

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- An actual Lie-module equivalence is linear for both extended enveloping actions. -/
def toUniversalEnvelopingLinearEquiv (e : M ≃ₗ⁅R,L⁆ N) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    M ≃ₗ[UniversalEnvelopingAlgebra R L] N := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L N
  exact
    { toLinearMap := LieModuleHom.toUniversalEnvelopingLinearMap e.toLieModuleHom
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }

/-- Extending an equivalence changes the scalar linearity and keeps its actual values. -/
theorem toUniversalEnvelopingLinearEquiv_apply (e : M ≃ₗ⁅R,L⁆ N) (m : M) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    toUniversalEnvelopingLinearEquiv e m = e m := rfl

/-- The inverse of the extended equivalence is the extension of its Lie inverse. -/
theorem toUniversalEnvelopingLinearEquiv_symm (e : M ≃ₗ⁅R,L⁆ N) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    (toUniversalEnvelopingLinearEquiv e).symm = toUniversalEnvelopingLinearEquiv e.symm := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L N
  apply LinearEquiv.ext
  intro n
  rfl

end LieModuleEquiv

namespace LieSubmodule

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- The quotient comparison commutes with the full actual coefficient-change maps. -/
theorem envelopingQuotientEquiv_naturality (S : LieSubmodule R L M)
    (T : LieSubmodule R L N) (f : M →ₗ⁅R,L⁆ N) (h : S ≤ T.comap f) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
    letI := LieModule.universalEnvelopingModule R L (N ⧸ T)
    let hU : toEnvelopingSubmodule S ≤
        (toEnvelopingSubmodule T).comap (LieModuleHom.toUniversalEnvelopingLinearMap f) := by
      have h0 : toEnvelopingSubmodule S ≤ toEnvelopingSubmodule (T.comap f) :=
        (envelopingOrderIso (R := R) (L := L) (M := M)).monotone h
      exact (toEnvelopingSubmodule_comap f T) ▸ h0
    (LieModuleHom.toUniversalEnvelopingLinearMap (mapQ S T f h)).comp
        (envelopingQuotientEquiv S).toLinearMap =
      (envelopingQuotientEquiv T).toLinearMap.comp
        (Submodule.mapQ (toEnvelopingSubmodule S) (toEnvelopingSubmodule T)
          (LieModuleHom.toUniversalEnvelopingLinearMap f) hU) := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L N
  letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
  letI := LieModule.universalEnvelopingModule R L (N ⧸ T)
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ m =>
    change mapQ S T f h (envelopingQuotientEquiv S (Submodule.Quotient.mk m)) =
      envelopingQuotientEquiv T (Submodule.Quotient.mk (f m))
    rw [envelopingQuotientEquiv_mk, envelopingQuotientEquiv_mk]
    exact mapQ_mk S T f h m

/-- Extending Lie quotient descent agrees with native enveloping-linear quotient descent. -/
theorem envelopingQuotientEquiv_liftQ (S : LieSubmodule R L M)
    (f : M →ₗ⁅R,L⁆ N) (h : S ≤ f.ker) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
    (LieModuleHom.toUniversalEnvelopingLinearMap (liftQ S f h)).comp
        (envelopingQuotientEquiv S).toLinearMap =
      (toEnvelopingSubmodule S).liftQ (LieModuleHom.toUniversalEnvelopingLinearMap f) h := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L N
  letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ m =>
    change liftQ S f h (envelopingQuotientEquiv S (Submodule.Quotient.mk m)) = f m
    rw [envelopingQuotientEquiv_mk]
    exact liftQ_mk S f h m

/-- The Lie first-isomorphism comparison remains enveloping-linear on its actual range. -/
theorem envelopingQuotientEquiv_first_mk (f : M →ₗ⁅R,L⁆ N) (m : M) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L (M ⧸ f.ker)
    letI := LieModule.universalEnvelopingModule R L f.range
    (LieModuleEquiv.toUniversalEnvelopingLinearEquiv (LieModuleHom.quotKerEquivRange f))
        (envelopingQuotientEquiv f.ker (Submodule.Quotient.mk m)) =
      ⟨f m, (LieModuleHom.mem_range f (f m)).mpr ⟨m, rfl⟩⟩ := by
  letI := LieModule.universalEnvelopingModule R L M
  apply Subtype.ext
  change (LieModuleHom.quotKerEquivRange f
    (envelopingQuotientEquiv f.ker (Submodule.Quotient.mk m)) : N) = f m
  rw [envelopingQuotientEquiv_mk]
  exact LieModuleHom.quotKerEquivRange_mk f m

end LieSubmodule

namespace LieHom

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]

/-- Joint Lie/coefficient change descends as an actual restricted enveloping-linear map. -/
def restrictedQuotientMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆)
    (S : LieSubmodule R L M) (T : LieSubmodule R L' N)
    (h : S.toSubmodule ≤ T.toSubmodule.comap g) :
    letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
    letI := LieModule.universalEnvelopingModule R L' (N ⧸ T)
    letI : Module (UniversalEnvelopingAlgebra R L) (N ⧸ T) :=
      Module.compHom (N ⧸ T) (UniversalEnvelopingAlgebra.map R f).toRingHom
    M ⧸ S →ₗ[UniversalEnvelopingAlgebra R L] N ⧸ T := by
  letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
  letI := LieModule.universalEnvelopingModule R L' (N ⧸ T)
  letI : Module (UniversalEnvelopingAlgebra R L) (N ⧸ T) :=
    Module.compHom (N ⧸ T) (UniversalEnvelopingAlgebra.map R f).toRingHom
  let gQ : M ⧸ S →ₗ[R] N ⧸ T := Submodule.mapQ S.toSubmodule T.toSubmodule g h
  have hQ (x : L) (q : M ⧸ S) : gQ ⁅x, q⁆ = ⁅f x, gQ q⁆ := by
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S q
    change LieSubmodule.Quotient.mk' T (g ⁅x, m⁆) =
      LieSubmodule.Quotient.mk' T ⁅f x, g m⁆
    exact congrArg (LieSubmodule.Quotient.mk' T) (hg x m)
  exact toRestrictedEnvelopingLinearMap f gQ hQ

/-- Joint quotient transport sends a represented coefficient to its genuine target class. -/
theorem restrictedQuotientMap_mk (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆)
    (S : LieSubmodule R L M) (T : LieSubmodule R L' N)
    (h : S.toSubmodule ≤ T.toSubmodule.comap g) (m : M) :
    letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
    letI := LieModule.universalEnvelopingModule R L' (N ⧸ T)
    letI : Module (UniversalEnvelopingAlgebra R L) (N ⧸ T) :=
      Module.compHom (N ⧸ T) (UniversalEnvelopingAlgebra.map R f).toRingHom
    restrictedQuotientMap f g hg S T h (LieSubmodule.Quotient.mk' S m) =
      LieSubmodule.Quotient.mk' T (g m) := rfl

/-- Every enveloping operator acts naturally after joint quotient coefficient change. -/
theorem restrictedQuotientMap_action (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆)
    (S : LieSubmodule R L M) (T : LieSubmodule R L' N)
    (h : S.toSubmodule ≤ T.toSubmodule.comap g)
    (a : UniversalEnvelopingAlgebra R L) (q : M ⧸ S) :
    letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
    letI := LieModule.universalEnvelopingModule R L' (N ⧸ T)
    letI : Module (UniversalEnvelopingAlgebra R L) (N ⧸ T) :=
      Module.compHom (N ⧸ T) (UniversalEnvelopingAlgebra.map R f).toRingHom
    restrictedQuotientMap f g hg S T h (a • q) =
      LieModule.universalEnvelopingAction R L' (N ⧸ T)
        (UniversalEnvelopingAlgebra.map R f a) (restrictedQuotientMap f g hg S T h q) := by
  letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
  letI := LieModule.universalEnvelopingModule R L' (N ⧸ T)
  letI : Module (UniversalEnvelopingAlgebra R L) (N ⧸ T) :=
    Module.compHom (N ⧸ T) (UniversalEnvelopingAlgebra.map R f).toRingHom
  exact (restrictedQuotientMap f g hg S T h).map_smul a q

end LieHom
