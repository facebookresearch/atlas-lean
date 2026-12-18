/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionExactFunctorMaps

/-!
# Actual identity and composition coherence of exact quotient transport

The original exact-functor killed and quotient maps retain native identity
and composition in independent category worlds. The composed mapped short
exact diagram is the actual iterated diagram; proof fields are irrelevant.
All equations are proved on original source-kernel or quotient representatives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.KernelObstructionDiagram

universe uC vC wC uD vD wD uE vE wE

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {X Y : C} (r : Retract X Y) (S : KernelObstructionDiagram C)

/-- **The original killed-class transport by the actual identity functor is identity.**
For actual `r,S,m` and `k ∈ T`, \(T(\mathrm{id})(k)=k\).

Source: native identity exact-functor Ext transport.
-/
theorem exactKilledMap_id (m : ℕ)
    (k : SourceKernelObstruction.killedClasses r S.p S.j m) :
    exactKilledMap (𝟭 C) r S m k = k := by
  apply Subtype.ext
  apply Subtype.ext
  exact id_mapExactFunctor k.val.val

/-- **The original range transport by the actual identity functor is identity.**
For actual `r,S`, `n+1=m` and `z ∈ J`, \(J(\mathrm{id})(z)=z\).

Source: native identity exact-functor Ext transport.
-/
theorem exactRangeMap_id {n m : ℕ} (h : n + 1 = m)
    (z : SourceKernelObstruction.obstructionClasses r S.p S.j S.q S.jq S.secondExact h) :
    exactRangeMap (𝟭 C) r S h z = z := by
  apply Subtype.ext
  apply Subtype.ext
  exact id_mapExactFunctor z.val.val

/-- **The original quotient transport by the actual identity functor is identity.**
For actual `r,S,m` and `z ∈ Q`, \(Q(\mathrm{id})(z)=z\).

Source: the actual quotient representative map and killed-class identity.
-/
theorem exactQuotientMap_id (m : ℕ) (z : (quotientFunctor r m).obj S) :
    exactQuotientMap (𝟭 C) r S m z = z := by
  refine Quotient.inductionOn' z ?_
  intro k
  rw [exactQuotientMap_mk, exactKilledMap_id]

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Two actual exact functors compose on original killed source-kernel classes.**
For independent C/D/E worlds, actual `F,G,r,S,m` and `k ∈ T`,
\(T(G\circ F)(k)=T(G)(T(F)(k))\).

Source: the published native kernel exact-functor composition law.
-/
theorem exactKilledMap_comp (m : ℕ)
    (k : SourceKernelObstruction.killedClasses r S.p S.j m) :
    exactKilledMap (F ⋙ G) r S m k =
      exactKilledMap G (r.map F) (exactDiagram F S) m (exactKilledMap F r S m k) := by
  apply Subtype.ext
  exact sourceKernelMapExactFunctor_functorComp F r m G k.val

/-- **Two actual exact functors compose on the original obstruction intersection.**
For independent C/D/E worlds, actual `F,G,r,S`, `n+1=m` and `z ∈ J`,
\(J(G\circ F)(z)=J(G)(J(F)(z))\).

Source: original native kernel exact-functor composition on the actual range class.
-/
theorem exactRangeMap_comp {n m : ℕ} (h : n + 1 = m)
    (z : SourceKernelObstruction.obstructionClasses r S.p S.j S.q S.jq S.secondExact h) :
    exactRangeMap (F ⋙ G) r S h z =
      exactRangeMap G (r.map F) (exactDiagram F S) h (exactRangeMap F r S h z) := by
  apply Subtype.ext
  exact sourceKernelMapExactFunctor_functorComp F r m G z.val

/-- **Two actual exact functors compose on the original obstruction quotient.**
For independent C/D/E worlds, actual `F,G,r,S,m` and `z ∈ Q`,
\(Q(G\circ F)(z)=Q(G)(Q(F)(z))\).
The two maps use the actual composed and iterated mapped short exact diagrams.

Source: native quotient representatives and actual killed-class composition.
-/
theorem exactQuotientMap_comp (m : ℕ) (z : (quotientFunctor r m).obj S) :
    exactQuotientMap (F ⋙ G) r S m z =
      exactQuotientMap G (r.map F) (exactDiagram F S) m (exactQuotientMap F r S m z) := by
  refine Quotient.inductionOn' z ?_
  intro k
  rw [exactQuotientMap_mk, exactQuotientMap_mk, exactQuotientMap_mk, exactKilledMap_comp]

end CategoryTheory.Abelian.Ext.KernelObstructionDiagram
