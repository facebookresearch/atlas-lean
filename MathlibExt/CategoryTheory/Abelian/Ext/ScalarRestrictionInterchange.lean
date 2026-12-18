/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SemilinearGradedInterchange
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractExactFunctor
public import MathlibExt.CategoryTheory.Preadditive.FunctorEnd
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Canonical restriction of base scalars and intrinsic Ext source coefficients

For an arbitrary ring homomorphism \(f:R\to S\), native restriction of scalars
is additive and exact. Its native map on Ext is semilinear over the actual
source-End ring map. Graded products, original source retracts, composition
and identity of scalar restrictions retain their canonical native maps.

Neither flatness nor an expected Ext isomorphism is assumed. No scalar
restriction, Ext map, module action or comparison factory is redefined.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CategoryTheory.Abelian.Ext.CoefficientInterchange

universe uR uS uT v wS wR wT

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
  {T : Type uT} [Ring T]
  [HasExt.{wS} (ModuleCat.{v} S)] [HasExt.{wR} (ModuleCat.{v} R)]
  [HasExt.{wT} (ModuleCat.{v} T)]
  (f : R →+* S)

local notation "F" => ModuleCat.restrictScalars.{v} f

/-- **Native base scalar restriction is semilinear for the actual source-End ring map.**
For arbitrary `f : R → S`, `M,N : ModuleCat S`, `n` and `a : (End M)ᵐᵒᵖ`,
\(F_*(a\alpha)=(F_{End})^{op}(a)F_*\alpha\) on the existing source-End modules.

Source: derived here.
-/
theorem scalarRestriction_source_semilinear (M N : ModuleCat.{v} S) (n : ℕ)
    (a : (End M)ᵐᵒᵖ) (α : SourceEnd.object M n N) :
    (show SourceEnd.object (F.obj M) n (F.obj N) from
      (show Ext.{wS} M N n from a • α).mapExactFunctor F) =
        (F.mapEndRingHom M).op a • (show SourceEnd.object (F.obj M) n (F.obj N) from
          (show Ext.{wS} M N n from α).mapExactFunctor F) := by
  change ((mk₀ a.unop.asHom).comp (show Ext.{wS} M N n from α)
      (zero_add n)).mapExactFunctor F =
    (mk₀ (F.map a.unop.asHom)).comp
      (show Ext.{wS} M N n from α).mapExactFunctor F (zero_add n)
  rw [mapExactFunctor_comp, mapExactFunctor_mk₀]

/-- **The actual source projector has its canonical restricted End image.**
For `r : Retract M P`, the existing source projector satisfies
\(F_{End}(p_r)=p_{Fr}\).

Source: derived here.
-/
theorem scalarRestriction_projector {M P : ModuleCat.{v} S} (r : Retract M P) :
    F.mapEndRingHom P (retractEndProjector r) = retractEndProjector (r.map F) := by
  apply End.ext
  change F.map (r.r ≫ r.i) = F.map r.r ≫ F.map r.i
  exact F.map_comp r.r r.i

/-- **An actual source centralizer coefficient restricts into the actual new centralizer.**
For `a` commuting with the original projector `p_r`, its existing End image
commutes with `p_{Fr}`. This is a structural consequence, not a new centralizer factory.

Source: derived here.
-/
theorem scalarRestriction_centralizer {M P : ModuleCat.{v} S} (r : Retract M P)
    (a : Subring.centralizer ({retractEndProjector r} : Set (End P))) :
    F.mapEndRingHom P a.val ∈
      Subring.centralizer ({retractEndProjector (r.map F)} : Set (End (F.obj P))) := by
  apply Subring.mem_centralizer_iff.mpr
  intro b hb
  obtain rfl := Set.mem_singleton_iff.mp hb
  have h := congrArg (F.mapEndRingHom P)
    ((Subring.mem_centralizer_iff.mp a.property) (retractEndProjector r) (by simp))
  simpa only [map_mul, scalarRestriction_projector] using h

/-- **Composing base scalar restrictions gives the canonical native Ext comparison square.**
For arbitrary `f : R → S`, `g : S → T` and `α : Ext M N n`, the actual
`restrictScalarsComp f g` isomorphism intertwines direct restriction and two-step restriction.

Source: derived here.
-/
theorem scalarRestriction_comp_square (g : S →+* T)
    {M N : ModuleCat.{v} T} {n : ℕ} (α : Ext.{wT} M N n) :
    (α.mapExactFunctor (ModuleCat.restrictScalars (g.comp f))).comp
        (mk₀ ((ModuleCat.restrictScalarsComp f g).hom.app N)) (add_zero n) =
      (mk₀ ((ModuleCat.restrictScalarsComp f g).hom.app M)).comp
        ((α.mapExactFunctor (ModuleCat.restrictScalars g)).mapExactFunctor F) (zero_add n) := by
  have h := mapExactFunctor_comp_mk₀_natTransApp α (ModuleCat.restrictScalarsComp f g).hom
  simpa only [comp_mapExactFunctor] using h

/-- **Identity base scalar restriction retains its canonical native unit square on Ext.**
For `M,N : ModuleCat R` and `α : Ext M N n`, the native
`restrictScalarsId R` comparison identifies the scalar-restricted class with `α`.

Source: derived here.
-/
theorem scalarRestriction_id_square {M N : ModuleCat.{v} R} {n : ℕ}
    (α : Ext.{wR} M N n) :
    (α.mapExactFunctor (ModuleCat.restrictScalars (RingHom.id R))).comp
        (mk₀ ((ModuleCat.restrictScalarsId R).hom.app N)) (add_zero n) =
      (mk₀ ((ModuleCat.restrictScalarsId R).hom.app M)).comp α (zero_add n) := by
  have h := mapExactFunctor_comp_mk₀_natTransApp α (ModuleCat.restrictScalarsId R).hom
  simpa only [id_mapExactFunctor] using h

end CategoryTheory.Abelian.Ext.CoefficientInterchange
