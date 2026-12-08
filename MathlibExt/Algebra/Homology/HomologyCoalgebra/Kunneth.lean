/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.GradedHomology.Monoidal
public import MathlibExt.CategoryTheory.Monoidal.ComonObjKunnethFunctor
public import MathlibExt.CategoryTheory.Monoidal.ComonObjKunnethCoderivation

/-!
# Homology coalgebras from the canonical Künneth tensorator

The canonical cycle tensorator maps `H(K) ⊗ H(L)` to `H(K ⊗ L)`.
For a chain coalgebra, local invertibility of its tensor square and
one triple comparison constructs a coalgebra on graded homology.
The coproduct is `H(Δ)` followed by the inverse tensorator; the counit
is `H(ε)` followed by the inverse canonical unit map. Their laws come
from the chain coalgebra and the existing tensorator coherences.

The comparison data contain no output coalgebra and no chosen map on
homology. The hypotheses that establish invertibility, including
coefficient flatness and projectivity when required, remain with the
comparison certificate.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal

universe u v

namespace HomologicalComplex.HomologyCoalgebra.Kunneth

variable {V : Type u} [Category.{v} V] [Preadditive V]
  [CategoryWithHomology V] [HasZeroObject V] [HasFiniteColimits V]
  [MonoidalCategory V] [MonoidalPreadditive V]
  [∀ X : V, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : V, PreservesFiniteColimits (tensorRight X)]

local notation "Ch" => ChainComplex V ℕ
local notation "Gr" => GradedObject ℕ V
local notation "H" => GradedHomology.homologyFunctor (V := V)

local instance homology_lax : H.LaxMonoidal := GradedHomology.laxMonoidal

local instance unit_isIso : IsIso (ε H) := by
  change IsIso (GradedHomology.unitMap (V := V))
  infer_instance

/-- The two actual canonical tensorators whose invertibility receives this chain coalgebra. -/
structure Data (K : Ch) : Prop where
  /-- The canonical square comparison is a Künneth isomorphism. -/
  square : IsIso (GradedHomology.tensorator K K)
  /-- The right-associated triple comparison is a Künneth isomorphism. -/
  triple : IsIso (GradedHomology.tensorator K (K ⊗ K))

variable (K : Ch) [ComonObj K] (k : Data K)

local instance square_isIso : IsIso (μ H K K) := k.square
local instance triple_isIso : IsIso (μ H K (K ⊗ K)) := k.triple

/-- The actual graded homology coalgebra built from the source chain coalgebra. -/
def homologyCoalgebra : Comon Gr := ComonObj.LaxImage.coalgebra H K

/-- The constructed graded homology coalgebra has the existing native graded homology carrier. -/
@[simp] theorem homologyCoalgebra_X : (homologyCoalgebra K k).X = H.obj K := rfl

/-- The native comonoid structure constructed on the actual graded homology object. -/
def comonObj : ComonObj (H.obj K) := ComonObj.LaxImage.comonObj H K

/-- The coproduct is the actual homology image followed by the inverse canonical tensorator. -/
def comul : H.obj K ⟶ H.obj K ⊗ H.obj K := ComonObj.LaxImage.comul H K

/-- The counit uses the actual homology image and the inverse canonical unit map. -/
include k in
def counit : H.obj K ⟶ 𝟙_ Gr := ComonObj.LaxImage.counit H K

/-- The constructed coproduct recovers the source image under the canonical Künneth tensorator. -/
@[reassoc (attr := simp)] theorem comul_tensorator :
    comul K k ≫ GradedHomology.tensorator K K = H.map (ComonObj.comul (X := K)) :=
  ComonObj.LaxImage.comul_tensorator H K

/-- The constructed counit recovers the source image under the canonical unit map. -/
@[reassoc (attr := simp)] theorem counit_unitMap :
    counit K k ≫ GradedHomology.unitMap (V := V) = H.map (ComonObj.counit (X := K)) :=
  ComonObj.LaxImage.counit_unitMap H K

/-- The left counit law is proved from the chain counit law and tensorator coherence. -/
theorem counit_comul : comul K k ≫ (counit K k ⊗ₘ 𝟙 (H.obj K)) = (λ_ (H.obj K)).inv :=
  ComonObj.LaxImage.counit_comul H K

/-- The right counit law is proved from the source coalgebra with the same comparison data. -/
theorem comul_counit : comul K k ≫ (𝟙 (H.obj K) ⊗ₘ counit K k) = (ρ_ (H.obj K)).inv :=
  ComonObj.LaxImage.comul_counit H K

/-- Coassociativity is proved using the source law and the invertible triple comparison. -/
theorem comul_assoc :
    comul K k ≫ (comul K k ⊗ₘ 𝟙 (H.obj K)) ≫
        (α_ (H.obj K) (H.obj K) (H.obj K)).hom =
      comul K k ≫ (𝟙 (H.obj K) ⊗ₘ comul K k) := ComonObj.LaxImage.comul_assoc H K

section Morphisms

variable {K L : Ch} [ComonObj K] [ComonObj L] (k : Data K) (l : Data L)
  (f : K ⟶ L) [IsComonHom f]

/-- A chain coalgebra map gives the actual native map of the constructed homology coalgebras. -/
def homologyMap : homologyCoalgebra K k ⟶ homologyCoalgebra L l := by
  letI : IsIso (μ H K K) := k.square
  letI : IsIso (μ H K (K ⊗ K)) := k.triple
  letI : IsIso (μ H L L) := l.square
  letI : IsIso (μ H L (L ⊗ L)) := l.triple
  exact Comon.Hom.mk' (H.map f) (ComonObj.LaxImage.map_counit H f)
    (ComonObj.LaxImage.map_comul H f)

/-- Forgetting the homology coalgebra map gives the existing degreewise homology map. -/
@[simp] theorem homologyMap_hom : (homologyMap k l f).hom = H.map f := rfl

/-- The actual homology map preserves the constructed counits. -/
theorem homologyMap_counit : H.map f ≫ counit L l = counit K k :=
  ComonObj.LaxImage.map_counit H f

/-- The actual homology map preserves the constructed coproducts. -/
theorem homologyMap_comul : H.map f ≫ comul L l = comul K k ≫ (H.map f ⊗ₘ H.map f) := by
  letI : IsIso (μ H K K) := k.square
  letI : IsIso (μ H L L) := l.square
  exact ComonObj.LaxImage.map_comul H f

end Morphisms

end HomologicalComplex.HomologyCoalgebra.Kunneth
