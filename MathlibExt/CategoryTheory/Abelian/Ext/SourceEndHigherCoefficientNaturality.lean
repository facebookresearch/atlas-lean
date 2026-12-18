/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndHigherLiftFunctorLaws
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Actual additive source-coefficient maps of higher Ext lift quotients

An arbitrary original source morphism induces native Ext precomposition and
preserves the target projection-lift subgroup. Native additive quotient maps
therefore give source-coefficient transport, without asserting a scalar map
between the two End rings. Identity, composition, original-sequence naturality,
and actual source-retract inverses are proved on original representatives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (M : C) (S : ShortComplex C) (n : ℕ)

/-- **Arbitrary actual source-coefficient morphisms induce additive higher lift quotient maps.**
For actual `M,S,n,u:M'→M`, native Ext precomposition sends each original
projection lift to another actual projection lift before additive quotient descent.

Source: native Ext precomposition, original projection-lift image, and additive quotient mapping.
-/
def shortExactLiftSourceMap {M' : C} (u : M' ⟶ M) :
    shortExactLiftQuotient M S n →+ shortExactLiftQuotient M' S n :=
  QuotientAddGroup.map
    (((functor M n).map S.g).hom.range.toAddSubgroup)
    (((functor M' n).map S.g).hom.range.toAddSubgroup)
    ((Ext.mk₀ u).precomp S.X₃ (zero_add n)) (by
      rintro α ⟨β, rfl⟩
      refine ⟨(Ext.mk₀ u).comp β (zero_add n), ?_⟩
      exact Ext.comp_assoc (Ext.mk₀ u) β (Ext.mk₀ S.g)
        (zero_add n) (add_zero n) (by simp))

/-- **The actual source-coefficient quotient map retains original Ext precomposition.**
For actual `M,S,n,u:M'→M,α`, the additive quotient representative is the native
degree-zero source product `mk₀(u) ; α` modulo the target's actual projection-lift image.

Source: native additive quotient representative formula and actual Ext precomposition.
-/
theorem shortExactLiftSourceMap_mk {M' : C} (u : M' ⟶ M) (α : Ext M S.X₃ n) :
    shortExactLiftSourceMap M S n u (Submodule.Quotient.mk α) =
      Submodule.Quotient.mk ((Ext.mk₀ u).comp α (zero_add n)) := rfl

/-- **The actual higher quotient/boundary chart retains arbitrary source-coefficient naturality.**
For actual `M,S,n,u:M'→M,hS,q`, its target boundary-image value is native
precomposition of the original source boundary-image value, as an additive equation.

Source: earned higher quotient representatives and actual native boundary precomposition.
-/
theorem shortExactLiftQuotientEquiv_precomp
    {M' : C} (u : M' ⟶ M) (hS : S.ShortExact) (q : shortExactLiftQuotient M S n) :
    (shortExactLiftQuotientEquiv M' S hS n (shortExactLiftSourceMap M S n u q)).val =
      (Ext.mk₀ u).comp (shortExactLiftQuotientEquiv M S hS n q).val (zero_add (n + 1)) := by
  refine Quotient.inductionOn' q ?_
  intro α
  change (shortExactLiftQuotientEquiv M' S hS n
    (Submodule.Quotient.mk ((Ext.mk₀ u).comp α (zero_add n)))).val = _
  rw [shortExactLiftQuotientEquiv_mk, shortExactLiftQuotientEquiv_mk]
  exact shortExactBoundary_precomp M S hS n u α

/-- **The actual higher quotient/kernel chart retains arbitrary source-coefficient naturality.**
For actual `M,S,n,u:M'→M,hS,q`, the original adjacent injection-kernel value
is transported by native Ext source precomposition of that same actual class.

Source: earned higher kernel quotient representatives and native actual boundary precomposition.
-/
theorem shortExactLiftQuotientKernelEquiv_precomp
    {M' : C} (u : M' ⟶ M) (hS : S.ShortExact) (q : shortExactLiftQuotient M S n) :
    (shortExactLiftQuotientKernelEquiv M' S hS n (shortExactLiftSourceMap M S n u q)).val =
      (Ext.mk₀ u).comp (shortExactLiftQuotientKernelEquiv M S hS n q).val (zero_add (n + 1)) := by
  refine Quotient.inductionOn' q ?_
  intro α
  change (shortExactLiftQuotientKernelEquiv M' S hS n
    (Submodule.Quotient.mk ((Ext.mk₀ u).comp α (zero_add n)))).val = _
  rw [shortExactLiftQuotientKernelEquiv_mk, shortExactLiftQuotientKernelEquiv_mk]
  exact shortExactBoundary_precomp M S hS n u α

/-- **The actual source-coefficient quotient map retains the original identity.**
For actual `M,S,n,q`, the native degree-zero source identity product fixes
every original Ext quotient representative.

Source: native Yoneda source identity and actual additive quotient representatives.
-/
theorem shortExactLiftSourceMap_id (q : shortExactLiftQuotient M S n) :
    shortExactLiftSourceMap M S n (𝟙 M) q = q := by
  refine Quotient.inductionOn' q ?_
  intro α
  change Submodule.Quotient.mk ((Ext.mk₀ (𝟙 M)).comp α (zero_add n)) = Submodule.Quotient.mk α
  rw [Ext.mk₀_id_comp]

/-- **The actual source-coefficient quotient maps retain original contravariant composition.**
For actual `M,S,n,u:M'→M,v:M''→M',q`, native source products give the map of
`v≫u` as first precomposition by `u` and then by `v`.

Source: native degree-zero source composition and actual additive quotient representatives.
-/
theorem shortExactLiftSourceMap_comp
    {M' M'' : C} (u : M' ⟶ M) (v : M'' ⟶ M') (q : shortExactLiftQuotient M S n) :
    shortExactLiftSourceMap M S n (v ≫ u) q =
      shortExactLiftSourceMap M' S n v (shortExactLiftSourceMap M S n u q) := by
  refine Quotient.inductionOn' q ?_
  intro α
  change Submodule.Quotient.mk ((Ext.mk₀ (v ≫ u)).comp α (zero_add n)) =
    Submodule.Quotient.mk ((Ext.mk₀ v).comp ((Ext.mk₀ u).comp α (zero_add n)) (zero_add n))
  exact congrArg (fun β : Ext M'' S.X₃ n =>
    (Submodule.Quotient.mk β : shortExactLiftQuotient M'' S n))
      (Ext.mk₀_comp_mk₀_assoc v u α).symm

/-- **Actual source-coefficient transport commutes with original short-complex quotient maps.**
For actual `M,S,n,u:M'→M,φ:S→T,q`, native precomposition commutes with the
original third-arrow target Ext product in the actual two quotient routes.

Source: native Yoneda associativity and original source/target quotient representatives.
-/
theorem shortExactLiftSourceMap_naturality
    {M' : C} {T : ShortComplex C} (u : M' ⟶ M) (φ : S ⟶ T)
    (q : shortExactLiftQuotient M S n) :
    shortExactLiftSourceMap M T n u (shortExactLiftQuotientMap M φ n q) =
      shortExactLiftQuotientMap M' φ n (shortExactLiftSourceMap M S n u q) := by
  refine Quotient.inductionOn' q ?_
  intro α
  change Submodule.Quotient.mk ((Ext.mk₀ u).comp (α.comp (Ext.mk₀ φ.τ₃) (add_zero n))
    (zero_add n)) =
      Submodule.Quotient.mk (((Ext.mk₀ u).comp α (zero_add n)).comp (Ext.mk₀ φ.τ₃) (add_zero n))
  exact congrArg (fun β : Ext M' T.X₃ n =>
    (Submodule.Quotient.mk β : shortExactLiftQuotient M' T n))
      (Ext.comp_assoc (Ext.mk₀ u) α (Ext.mk₀ φ.τ₃) (zero_add n) (add_zero n) (by simp)).symm

/-- **An actual source retract gives the original inverse on higher lift quotient coefficients.**
For actual `M,S,n,r:Retract M M'`, the source retraction followed by inclusion
acts as the identity on the original higher Ext quotient, using the actual equation `r.i≫r.r=𝟙`.

Source: native source-coefficient quotient composition and actual native source retract.
-/
theorem shortExactLiftSourceMap_retract_inverse
    {M' : C} (r : Retract M M') (q : shortExactLiftQuotient M S n) :
    shortExactLiftSourceMap M' S n r.i (shortExactLiftSourceMap M S n r.r q) = q := by
  rw [← shortExactLiftSourceMap_comp, r.retract, shortExactLiftSourceMap_id]

/-- **Actual source retraction precomposition reflects original higher quotient equality.**
For actual `M,S,n,r:Retract M M'`, the original higher quotient map induced
by `r.r` is injective because precomposition by the actual `r.i` is its inverse.

Source: earned source-retract inverse on the actual additive higher lift quotient maps.
-/
theorem shortExactLiftSourceMap_retract_injective
    {M' : C} (r : Retract M M') : Function.Injective (shortExactLiftSourceMap M S n r.r) := by
  intro q q' hq
  have he := congrArg (shortExactLiftSourceMap M' S n r.i) hq
  rw [shortExactLiftSourceMap_retract_inverse, shortExactLiftSourceMap_retract_inverse] at he
  exact he

/-- **Actual source inclusion precomposition is onto the original higher lift quotient.**
For actual `M,S,n,r:Retract M M'`, each original higher quotient class has the
source-retraction preimage under the actual inclusion coefficient map.

Source: earned source-retract inverse on the actual additive higher lift quotient maps.
-/
theorem shortExactLiftSourceMap_retract_surjective
    {M' : C} (r : Retract M M') : Function.Surjective (shortExactLiftSourceMap M' S n r.i) := by
  intro q
  exact ⟨shortExactLiftSourceMap M S n r.r q, shortExactLiftSourceMap_retract_inverse M S n r q⟩

end CategoryTheory.Abelian.Ext.SourceEnd
