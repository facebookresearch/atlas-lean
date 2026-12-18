/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosSnakePoints
public import MathlibExt.Algebra.Homology.ShortComplex.PointwiseShortExact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Actual product splittings of objectwise split inverse-system sequences

Let \(S\) be a short complex of inverse systems in an abelian category with
countable products. At each index, choose an actual native splitting of the
original component sequence. These splittings need not commute with bonding maps.
Their sections and retractions still assemble into maps between the countable
products, and the product short complex is natively split.

The construction retains all original component maps. Its identities follow
from the actual component splitting equations, with no exact-product premise.
Objectwise splitting also earns original short exactness in the functor category.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]

/-- **Actual objectwise splitting data.** For a short complex of inverse
systems \(S\), this is a native splitting of its original component sequence
at each \(n\in\mathbb N\). The sections and retractions need not form natural
transformations of towers. The category is arbitrary abelian with countable products.

Source: derived here. -/
abbrev SequentialObjectwiseSplitting (S : ShortComplex (ℕᵒᵖ ⥤ C)) :=
  ∀ n : ℕ, (S.map ((evaluation ℕᵒᵖ C).obj (op n))).Splitting

/-- **The actual product section.** For objectwise splitting \(h\), its
component sections assemble to \(\prod C_n\to\prod B_n\) by the native
product universal property. This construction uses no bonding-map compatibility
of the chosen sections and retains the displayed category contexts.

Source: derived here. -/
def sequentialSplitProductSection (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) : sequentialProduct S.X₃ ⟶ sequentialProduct S.X₂ :=
  Pi.lift (fun n : ℕ => Pi.π (fun n : ℕ => S.X₃.obj (op n)) n ≫ (h n).s)

/-- **The actual product retraction.** For objectwise splitting \(h\), the
component retractions assemble to \(\prod B_n\to\prod A_n\). Only the actual
component maps and the native countable product projections are used.
The category is arbitrary abelian with countable products.

Source: derived here. -/
def sequentialSplitProductRetraction (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) : sequentialProduct S.X₂ ⟶ sequentialProduct S.X₁ :=
  Pi.lift (fun n : ℕ => Pi.π (fun n : ℕ => S.X₂.obj (op n)) n ≫ (h n).r)

/-- **Product-section coordinates are the original component sections.**
For every \(n\), projection after the product section is projection to
\(C_n\) followed by the given section. All original maps and displayed
category contexts are retained.

Source: derived here. -/
theorem sequentialSplitProductSection_π (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) (n : ℕ) :
    sequentialSplitProductSection S h ≫ Pi.π (fun n : ℕ => S.X₂.obj (op n)) n =
      Pi.π (fun n : ℕ => S.X₃.obj (op n)) n ≫ (h n).s :=
  Pi.lift_π _ _

/-- **Product-retraction coordinates are the original component retractions.**
For every \(n\), projection after the product retraction is projection to
\(B_n\) followed by the actual retraction. The category has the displayed
abelian and countable-product contexts.

Source: derived here. -/
theorem sequentialSplitProductRetraction_π (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) (n : ℕ) :
    sequentialSplitProductRetraction S h ≫ Pi.π (fun n : ℕ => S.X₁.obj (op n)) n =
      Pi.π (fun n : ℕ => S.X₂.obj (op n)) n ≫ (h n).r :=
  Pi.lift_π _ _

/-- **The product section is a genuine section of the original quotient.**
The composite \(\prod C_n\to\prod B_n\to\prod C_n\) is identity, because
all original component sections satisfy their native splitting equation.
No naturality of the chosen splittings is assumed.

Source: derived here. -/
theorem sequentialSplitProductSection_g (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) :
    sequentialSplitProductSection S h ≫ sequentialProductMap S.g = 𝟙 _ := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, sequentialProductMap_π, ← Category.assoc,
    sequentialSplitProductSection_π]
  change (Pi.π (fun n : ℕ => S.X₃.obj (op n)) n ≫ (h n).s) ≫
    (S.g.app (op n)) = 𝟙 _ ≫ Pi.π (fun n : ℕ => S.X₃.obj (op n)) n
  rw [Category.assoc, (h n).s_g, Category.comp_id, Category.id_comp]

/-- **The product retraction is a genuine retraction of the original inclusion.**
The composite \(\prod A_n\to\prod B_n\to\prod A_n\) is identity.
It uses the native component retraction equations, under the displayed contexts.

Source: derived here. -/
theorem sequentialProduct_f_splitRetraction (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) :
    sequentialProductMap S.f ≫ sequentialSplitProductRetraction S h = 𝟙 _ := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, sequentialSplitProductRetraction_π, ← Category.assoc,
    sequentialProductMap_π]
  change (Pi.π (fun n : ℕ => S.X₁.obj (op n)) n ≫ S.f.app (op n)) ≫
    (h n).r = 𝟙 _ ≫ Pi.π (fun n : ℕ => S.X₁.obj (op n)) n
  rw [Category.assoc, (h n).f_r, Category.comp_id, Category.id_comp]

/-- **The product splitting retains the actual additive decomposition.**
The product retraction followed by the original inclusion, plus the original
quotient followed by the product section, is identity on \(\prod B_n\).
This is the component native splitting decomposition at every index.

Source: derived here. -/
theorem sequentialSplitProduct_decomposition (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) :
    sequentialSplitProductRetraction S h ≫ sequentialProductMap S.f +
      sequentialProductMap S.g ≫ sequentialSplitProductSection S h = 𝟙 _ := by
  apply Pi.hom_ext
  intro n
  rw [Preadditive.add_comp, Category.assoc, sequentialProductMap_π,
    ← Category.assoc, sequentialSplitProductRetraction_π, Category.assoc,
    Category.assoc, sequentialSplitProductSection_π, ← Category.assoc,
    sequentialProductMap_π, Category.assoc]
  change Pi.π (fun n : ℕ => S.X₂.obj (op n)) n ≫
      ((h n).r ≫ S.f.app (op n)) +
    Pi.π (fun n : ℕ => S.X₂.obj (op n)) n ≫
      (S.g.app (op n) ≫ (h n).s) =
    𝟙 _ ≫ Pi.π (fun n : ℕ => S.X₂.obj (op n)) n
  rw [← Preadditive.comp_add, (h n).id, Category.comp_id, Category.id_comp]

/-- **The canonical product short complex has its actual native splitting.**
The original objectwise splitting assembles to a splitting of the published
product row. Its section, retraction and all three native equations are retained.
No exactness of the countable-product functor is required for this construction.

Source: derived here. -/
def sequentialProductRowSplitting (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) : (sequentialProductRow S).Splitting where
  r := sequentialSplitProductRetraction S h
  s := sequentialSplitProductSection S h
  f_r := sequentialProduct_f_splitRetraction S h
  s_g := sequentialSplitProductSection_g S h
  id := sequentialSplitProduct_decomposition S h

/-- **Objectwise splitting earns original functor-category short exactness.**
For an actual splitting of every original component sequence, the same natural
transformation short complex \(S\) is short exact. This uses the published
pointwise criterion and native component splitting theorem.

Source: derived here. -/
theorem sequentialShortExact_of_objectwiseSplitting (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) : S.ShortExact := by
  apply ShortComplex.shortExact_of_evaluations
  intro n
  exact (h n.unop).shortExact

/-- **The actual split product row is short exact.** For the same objectwise
split \(S\), the published product row is natively short exact. The proof uses
its constructed splitting, rather than an exact-product outcome premise.

Source: derived here. -/
theorem sequentialProductRow_shortExact_of_objectwiseSplitting
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S) :
    (sequentialProductRow S).ShortExact :=
  (sequentialProductRowSplitting S h).shortExact

end CategoryTheory.Limits
