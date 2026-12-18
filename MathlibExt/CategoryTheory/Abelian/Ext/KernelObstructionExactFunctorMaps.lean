/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionDiagramFunctors
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelBoundaryNaturality

/-!
# Actual exact-functor transport of the obstruction quotients

An exact additive functor maps the two original short exact sequences and
the source retract. Native Ext transport sends actual killed classes and
image/boundary memberships to their mapped counterparts. The original
first-stage image is preserved, so native quotient mapping gives an actual
quotient map intertwined by the earned obstruction equivalences.

The original and mapped categories have independent object, Hom and Ext worlds.
No expected image Iso or positive-degree injectivity is supplied as a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.KernelObstructionDiagram

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y) (S : KernelObstructionDiagram C)

/-- **The exact functor maps the original two short exact sequences.**
For exact additive `F : C ⥤ D` and actual `S`, the mapped diagram has
objects \(F(A),F(B),F(I),F(D),F(Q)\), maps `F(i),F(p),F(j),F(q)` and native mapped exactness.

Source: the actual native short-exact functor transport.
-/
def exactDiagram : KernelObstructionDiagram D where
  A := F.obj S.A
  B := F.obj S.B
  I := F.obj S.I
  D := F.obj S.D
  Q := F.obj S.Q
  i := F.map S.i
  p := F.map S.p
  j := F.map S.j
  q := F.map S.q
  ip := by rw [← F.map_comp, S.ip, F.map_zero]
  jq := by rw [← F.map_comp, S.jq, F.map_zero]
  firstExact := S.firstExact.map_of_exact F
  secondExact := S.secondExact.map_of_exact F

/-- **The original native kernel map transports actual killed classes.**
For independent C/D worlds, exact `F`, original `r,S` and degree `m`,
\(T_{r,S}\to T_{Fr,FS},\ k\mapsto F_*^{\ker}(k)\).
Membership is earned from the actual coefficient square for `S.p ≫ S.j`.

Source: the published kernel exact-functor coefficient map.
-/
def exactKilledMap (m : ℕ) :
    SourceKernelObstruction.killedClasses r S.p S.j m →+
      SourceKernelObstruction.killedClasses (r.map F) (F.map S.p) (F.map S.j) m where
  toFun k := ⟨sourceKernelMapExactFunctor F r m k.val, by
    have hk : sourceKernelCoefficient r m (S.p ≫ S.j) k.val = 0 := k.property
    have hn := sourceKernelMapExactFunctor_coefficient F r m (S.p ≫ S.j) k.val
    rw [hk, (sourceKernelMapExactFunctor F r m).map_zero, F.map_comp] at hn
    exact hn.symm⟩
  map_zero' := by apply Subtype.ext; exact (sourceKernelMapExactFunctor F r m).map_zero
  map_add' k ℓ := by
    apply Subtype.ext
    exact (sourceKernelMapExactFunctor F r m).map_add k.val ℓ.val

/-- **The actual native kernel map preserves both original obstruction-range memberships.**
For exact `F`, original `r,S`, and `n+1=m`,
\(J_{r,S}^{n,m}\to J_{Fr,FS}^{n,m},\ z\mapsto F_*^{\ker}(z)\).
Image membership uses native coefficient transport; boundary membership uses actual mapped Ext
classes.

Source: the published exact-functor coefficient and boundary squares.
-/
def exactRangeMap {n m : ℕ} (h : n + 1 = m) :
    SourceKernelObstruction.obstructionClasses r S.p S.j S.q S.jq S.secondExact h →+
      SourceKernelObstruction.obstructionClasses (r.map F) (F.map S.p) (F.map S.j) (F.map S.q)
        (exactDiagram F S).jq (exactDiagram F S).secondExact h where
  toFun z := ⟨sourceKernelMapExactFunctor F r m z.val, by
    obtain ⟨k, hk⟩ := z.property.1
    obtain ⟨a, ha⟩ := z.property.2
    constructor
    · refine ⟨sourceKernelMapExactFunctor F r m k, ?_⟩
      calc
        _ = sourceKernelMapExactFunctor F r m (sourceKernelCoefficient r m S.p k) :=
          (sourceKernelMapExactFunctor_coefficient F r m S.p k).symm
        _ = _ := congrArg (sourceKernelMapExactFunctor F r m) hk
    · refine ⟨sourceKernelMapExactFunctor F r n a, ?_⟩
      calc
        _ = sourceKernelMapExactFunctor F r m
            (sourceKernelRightComp r n S.secondExact.extClass h a) :=
          (SourceKernelExact.boundary_mapExactFunctor F r S.secondExact h a).symm
        _ = _ := congrArg (sourceKernelMapExactFunctor F r m) ha⟩
  map_zero' := by apply Subtype.ext; exact (sourceKernelMapExactFunctor F r m).map_zero
  map_add' k ℓ := by
    apply Subtype.ext
    exact (sourceKernelMapExactFunctor F r m).map_add k.val ℓ.val

/-- **Exact transport preserves the actual first-stage representative.**
For exact `F`, original `r,S`, degree `m` and `a ∈ K_rᵐ(S.A)`,
\(T(F)(\widehat C_i(a))=\widehat C_{F(i)}(F_*^{\ker}a)\).

Source: the original native kernel coefficient square.
-/
theorem exactFirstStageMap (m : ℕ) (a : sourceKernel r m S.A) :
    exactKilledMap F r S m (SourceKernelObstruction.firstStageMap r S.i S.p S.j S.ip
      S.firstExact m a) =
      SourceKernelObstruction.firstStageMap (r.map F) (F.map S.i) (F.map S.p) (F.map S.j)
        (exactDiagram F S).ip (exactDiagram F S).firstExact m
        (sourceKernelMapExactFunctor F r m a) := by
  apply Subtype.ext
  exact sourceKernelMapExactFunctor_coefficient F r m S.i a

/-- **The actual exact-functor killed map induces the original quotient map.**
For exact `F`, original `r,S` and degree `m`,
\(Q_{r,S}^m\to Q_{Fr,FS}^m\) is the native quotient of the actual kernel map.
First-stage containment is earned from the original coefficient square.

Source: native quotient mapping and actual first-stage preservation.
-/
def exactQuotientMap (m : ℕ) :
    SourceKernelObstruction.killedClasses r S.p S.j m ⧸
      SourceKernelObstruction.firstStageImage r S.i S.p S.j S.ip S.firstExact m →+
    SourceKernelObstruction.killedClasses (r.map F) (F.map S.p) (F.map S.j) m ⧸
      SourceKernelObstruction.firstStageImage (r.map F) (F.map S.i) (F.map S.p) (F.map S.j)
        (exactDiagram F S).ip (exactDiagram F S).firstExact m :=
  QuotientAddGroup.map _ _ (exactKilledMap F r S m) (by
    intro k hk
    obtain ⟨a, rfl⟩ := hk
    exact ⟨sourceKernelMapExactFunctor F r m a, (exactFirstStageMap F r S m a).symm⟩)

/-- **The actual exact quotient map retains the original killed-class representative.**
For exact `F`, original `r,S` and `k ∈ T`, \(Q(F)([k])=[T(F)(k)]\).

Source: the native quotient-map representative formula.
-/
theorem exactQuotientMap_mk (m : ℕ)
    (k : SourceKernelObstruction.killedClasses r S.p S.j m) :
    exactQuotientMap F r S m (QuotientAddGroup.mk k) =
      QuotientAddGroup.mk (exactKilledMap F r S m k) :=
  QuotientAddGroup.map_mk _ _ _ _ _

/-- **The earned obstruction equivalences intertwine the actual exact-functor quotient map.**
For exact `F`, original `r,S`, `n+1=m` and `z ∈ Q_rᵐ(S)`,
\(\bar\omega_{Fr,FS}(Q(F)z)=J(F)(\bar\omega_{r,S}z)\).
This is an actual coefficient square, not an expected image comparison Iso.

Source: original native kernel coefficient transport and earned quotient representatives.
-/
theorem exactQuotientMap_square {n m : ℕ} (h : n + 1 = m)
    (z : (quotientFunctor r m).obj S) :
    ((quotientRangeIso (r.map F) h).hom.app (exactDiagram F S)).hom
        (exactQuotientMap F r S m z) =
      exactRangeMap F r S h (((quotientRangeIso r h).hom.app S).hom z) := by
  refine Quotient.inductionOn' z ?_
  intro k
  rw [exactQuotientMap_mk, SourceKernelObstruction.quotientComparison_mk,
    SourceKernelObstruction.quotientComparison_mk]
  apply Subtype.ext
  exact (sourceKernelMapExactFunctor_coefficient F r m S.p k.val).symm

end CategoryTheory.Abelian.Ext.KernelObstructionDiagram
