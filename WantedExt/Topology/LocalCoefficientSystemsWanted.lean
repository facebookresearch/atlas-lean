/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Functor.Const

@[expose] public section

namespace MathlibExt.Topology.LocalCoefficientSystemsWanted

open CategoryTheory

universe u v

/-- A local system of abelian groups, written multiplicatively using `CommGroup`. -/
abbrev LocalSystem (X : Type u) [TopologicalSpace X] :=
  FundamentalGroupoid.fundamentalGroupoidFunctor.obj (TopCat.of X) ⥤ CommGrpCat.{v}

/-- Restriction to the basepoint fibre and its action by loop classes. -/
noncomputable def monodromy (X : Type u) [TopologicalSpace X] (x₀ : X) :
    LocalSystem.{u, v} X ⥤ Action CommGrpCat.{v} (FundamentalGroup X x₀) :=
  (Functor.whiskeringLeft _ _ _).obj
      (SingleObj.functor (MonoidHom.id (End (FundamentalGroupoid.mk x₀)))) ⋙
    (Action.functorCategoryEquivalence CommGrpCat.{v} (FundamentalGroup X x₀)).inverse

/-- The constant local system with fibre `A`. -/
noncomputable def constantSystem (X : Type u) [TopologicalSpace X] (A : CommGrpCat.{v}) :
    LocalSystem.{u, v} X :=
  (Functor.const (FundamentalGroupoid X)).obj A

/-- Local coefficient systems are functors from the fundamental groupoid to abelian groups.
The objects are points and the arrows are endpoint-relative homotopy classes of paths, using
Mathlib's fundamental groupoid. Transport is invertible and concatenation transports first along
`p`, then along `q`. Restriction to a chosen basepoint records precisely its fibre and the
fundamental-group action, and is an equivalence of categories when `X` is path-connected.
The constant system has fibre `A` everywhere and identity transport.

Source: Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H,
“Local Coefficients”, the bundle/monodromy description,
https://pi.math.cornell.edu/~hatcher/AT/AT.pdf.
Mathlib's product `g * h` in `FundamentalGroup X x₀` traverses `h` first, so the resulting
monodromy is a left action by group automorphisms. No local path-connectedness assumption is
needed for the functor description or its basepoint classification. -/
public theorem_wanted localCoefficientSystems_holds (X : Type u) [TopologicalSpace X] :
    (∀ (L : LocalSystem.{u, v} X) (x y : X) (p : Path.Homotopic.Quotient x y),
      ∃ e : L.obj (FundamentalGroupoid.mk x) ≅ L.obj (FundamentalGroupoid.mk y),
        e.hom = L.map p) ∧
    (∀ (L : LocalSystem.{u, v} X) (x y z : X)
        (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
      L.map (p.trans q) = L.map p ≫ L.map q) ∧
    (∀ (x₀ : X) (L : LocalSystem.{u, v} X),
      ((monodromy X x₀).obj L).V = L.obj (FundamentalGroupoid.mk x₀) ∧
      ∀ g : FundamentalGroup X x₀,
        (((monodromy X x₀).obj L).ρAut g).asIso.hom = L.map g.asHom) ∧
    (∀ [PathConnectedSpace X] (x₀ : X), (monodromy.{u, v} X x₀).IsEquivalence) ∧
    (∀ (A : CommGrpCat.{v}),
      (∀ x : X, (constantSystem X A).obj (FundamentalGroupoid.mk x) = A) ∧
      ∀ (x y : X) (p : Path.Homotopic.Quotient x y),
        (constantSystem X A).map p = 𝟙 A)

end MathlibExt.Topology.LocalCoefficientSystemsWanted
