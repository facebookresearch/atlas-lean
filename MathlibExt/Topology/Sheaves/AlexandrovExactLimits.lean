/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module

public import MathlibExt.Topology.Sheaves.AlexandrovEquivalence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Algebra.Category.Grp.AB

/-!
# Exact limits on upper Alexandrov sheaves

Exact limits in a coefficient category are computed pointwise in its preorder-diagram
category. The earned Alexandrov sheaf equivalence transports this exactness to sheaves.
In particular, products of abelian-group sheaves on an upper Alexandrov space are exact.
-/

@[expose] public noncomputable section

universe v u w vJ uJ z

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace Alexandrov

variable {X : Type v} [TopologicalSpace X] [Preorder X] [Topology.IsUpperSet X]
variable {C : Type u} [Category.{w} C] [HasLimitsOfSize.{v, v} C]

/-- Exact limits of any specified shape pass from coefficients to upper Alexandrov
sheaves through the diagram equivalence. The shape universes are independent of the
preorder and of the coefficient category. -/
lemma hasExactLimitsOfShape (J : Type uJ) [Category.{vJ} J]
    [HasLimitsOfShape J C] [HasExactLimitsOfShape J C] [HasFiniteColimits C] :
    HasExactLimitsOfShape J (TopCat.Sheaf C (TopCat.of X)) :=
  HasExactLimitsOfShape.of_codomain_equivalence J (sheafDiagramEquivalence X C).symm

/-- Exact products of a stated size pass to upper Alexandrov sheaves. -/
lemma ab4StarOfSize [HasFiniteColimits C] [HasProducts.{z} C] [AB4StarOfSize.{z} C] :
    letI : HasProducts.{z} (TopCat.Sheaf C (TopCat.of X)) := fun _ => inferInstance
    AB4StarOfSize.{z} (TopCat.Sheaf C (TopCat.of X)) := by
  letI : HasProducts.{z} (TopCat.Sheaf C (TopCat.of X)) := fun _ => inferInstance
  exact ⟨fun I => hasExactLimitsOfShape (X := X) (C := C) (Discrete I)⟩

variable (P : Type v) [Preorder P]

/-- Abelian-group sheaves on the upper Alexandrov space of any small preorder have
exact products of the same size. This follows from native exact products in abelian
groups and the proved sheaf–diagram equivalence. -/
lemma addCommGrp_upperSet_ab4Star :
    AB4StarOfSize.{v}
      (TopCat.Sheaf AddCommGrpCat.{v} (TopCat.of (WithUpperSet P))) :=
  ab4StarOfSize (X := WithUpperSet P) (C := AddCommGrpCat.{v})

end Alexandrov
