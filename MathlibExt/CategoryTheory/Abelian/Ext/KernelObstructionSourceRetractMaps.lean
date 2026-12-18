/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionDiagramFunctors
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractComparison

/-!
# Independent original source-retract maps on the obstruction quotient

A native retract of source arrows reindexes the original kernel classes
contravariantly. The actual coefficient and right-Yoneda naturality equations
preserve killed classes, image/boundary range membership and the first-stage
image. Native quotient mapping gives the source comparison, and the earned
obstruction equivalences retain the original source square.

The source comparison is an actual `RetractArrow`; no expected quotient
comparison or source-kernel exactness is supplied as a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.KernelObstructionDiagram

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
  (a : RetractArrow f g) (S : KernelObstructionDiagram C)

/-- **An actual source-retract arrow preserves original killed coefficient classes.**
For actual `a,S` and degree `m`, \(T_{a.right,S}\to T_{a.left,S}\)
is the original source-kernel comparison.

Source: the published native source comparison/coefficient square.
-/
def sourceKilledMap (m : ℕ) :
    SourceKernelObstruction.killedClasses a.right S.p S.j m →+
      SourceKernelObstruction.killedClasses a.left S.p S.j m where
  toFun k := ⟨sourceKernelComparison a m k.val, by
    have hk : sourceKernelCoefficient a.right m (S.p ≫ S.j) k.val = 0 := k.property
    rw [sourceKernelComparison_coefficient, hk, (sourceKernelComparison a m).map_zero]⟩
  map_zero' := by apply Subtype.ext; exact (sourceKernelComparison a m).map_zero
  map_add' k ℓ := by
    apply Subtype.ext
    exact (sourceKernelComparison a m).map_add k.val ℓ.val

/-- **The actual source comparison preserves both original obstruction-range witnesses.**
For actual `a,S` and `n+1=m`, \(J_{a.right,S}\to J_{a.left,S}\)
is the same native source-kernel comparison in degree `m`.

Source: actual source/coefficient and source/right-Yoneda naturality.
-/
def sourceRangeMap {n m : ℕ} (h : n + 1 = m) :
    SourceKernelObstruction.obstructionClasses a.right S.p S.j S.q S.jq S.secondExact h →+
      SourceKernelObstruction.obstructionClasses a.left S.p S.j S.q S.jq S.secondExact h where
  toFun z := ⟨sourceKernelComparison a m z.val, by
    obtain ⟨k, hk⟩ := z.property.1
    obtain ⟨b, hb⟩ := z.property.2
    constructor
    · refine ⟨sourceKernelComparison a m k, ?_⟩
      calc
        _ = sourceKernelComparison a m (sourceKernelCoefficient a.right m S.p k) :=
          sourceKernelComparison_coefficient a m S.p k
        _ = _ := congrArg (sourceKernelComparison a m) hk
    · refine ⟨sourceKernelComparison a n b, ?_⟩
      calc
        _ = sourceKernelComparison a m
            (sourceKernelRightComp a.right n S.secondExact.extClass h b) :=
          sourceKernelComparison_comp a n b S.secondExact.extClass h
        _ = _ := congrArg (sourceKernelComparison a m) hb⟩
  map_zero' := by apply Subtype.ext; exact (sourceKernelComparison a m).map_zero
  map_add' k ℓ := by
    apply Subtype.ext
    exact (sourceKernelComparison a m).map_add k.val ℓ.val

/-- **The actual source comparison preserves the original first-stage representative.**
For actual `a,S,m` and `b ∈ K_{a.right}ᵐ(S.A)`,
\(T(a)(\widehat C_i(b))=\widehat C_i(A_a(b))\).

Source: the original native coefficient/source comparison square.
-/
theorem sourceFirstStageMap (m : ℕ) (b : sourceKernel a.right m S.A) :
    sourceKilledMap a S m (SourceKernelObstruction.firstStageMap a.right S.i S.p S.j S.ip
      S.firstExact m b) =
      SourceKernelObstruction.firstStageMap a.left S.i S.p S.j S.ip S.firstExact m
        (sourceKernelComparison a m b) := by
  apply Subtype.ext
  exact (sourceKernelComparison_coefficient a m S.i b).symm

/-- **The actual independent source-retract arrow induces the native quotient source map.**
For actual `a,S,m`, \(Q_{a.right,S}^m\to Q_{a.left,S}^m\)
is induced by the original source-kernel comparison, using proved first-stage containment.

Source: native quotient mapping of the actual source comparison.
-/
def sourceQuotientMap (m : ℕ) :
    (quotientFunctor a.right m).obj S →+ (quotientFunctor a.left m).obj S :=
  QuotientAddGroup.map _ _ (sourceKilledMap a S m) (by
    intro k hk
    obtain ⟨b, rfl⟩ := hk
    exact ⟨sourceKernelComparison a m b, (sourceFirstStageMap a S m b).symm⟩)

/-- **The actual quotient source map retains the original killed-class representative.**
For actual `a,S,m` and `k ∈ T_right`, \(Q(a)([k])=[T(a)(k)]\).

Source: the native quotient-map representative equation.
-/
theorem sourceQuotientMap_mk (m : ℕ)
    (k : SourceKernelObstruction.killedClasses a.right S.p S.j m) :
    sourceQuotientMap a S m (QuotientAddGroup.mk k) =
      QuotientAddGroup.mk (sourceKilledMap a S m k) := QuotientAddGroup.map_mk _ _ _ _ _

/-- **The earned obstruction equivalences retain the actual independent-source square.**
For actual `a,S`, `n+1=m` and original `z ∈ Q_right`,
\(\bar\omega_{left} Q(a)(z)=J(a)\bar\omega_{right}(z)\).

Source: the original source/coefficient comparison equation and quotient representatives.
-/
theorem sourceQuotientMap_square {n m : ℕ} (h : n + 1 = m)
    (z : (quotientFunctor a.right m).obj S) :
    ((quotientRangeIso a.left h).hom.app S).hom (sourceQuotientMap a S m z) =
      sourceRangeMap a S h (((quotientRangeIso a.right h).hom.app S).hom z) := by
  refine Quotient.inductionOn' z ?_
  intro k
  rw [sourceQuotientMap_mk, SourceKernelObstruction.quotientComparison_mk,
    SourceKernelObstruction.quotientComparison_mk]
  apply Subtype.ext
  exact sourceKernelComparison_coefficient a m S.p k.val

end CategoryTheory.Abelian.Ext.KernelObstructionDiagram
