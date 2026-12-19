/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementOuterComposition
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceCocycle
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions

/-!
# Exact chosen composition comparison clients

The first example changes both actual replacement maps at an original bifibrant
middle object and checks the whole tensor of Hom objects. The second computes
the composition followed by two successive changes in the final coordinates,
using the original enriched `eComp`, final counit, and final unit as the expected result.
-/

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite HomotopicalAlgebra
open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso
open EnrichedReplacementChoiceNaturality EnrichedHomClassesFromAdjunctions

namespace MathlibExtTest.EnrichedReplacementMiddleComposition

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)
local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

variable (d : PointsetData (V := V) (C := C))
  (q q₂ : CofibrantReplacementData (C := C)) (r r₂ : FibrantReplacementData (C := C))

local notation "h" => compatibility d

private abbrev chosen (X Y Z : C) :=
  @eComp HV _ _ HC (enrichment q r h) ((γC).obj X) ((γC).obj Y) ((γC).obj Z)

private abbrev cmp (X Y : C) :=
  ((derivedChoiceIso q q₂ r r₂ h).hom.app (op ((γC).obj X))).app ((γC).obj Y)

private def twistQ (a : q.Q ≅ q.Q) : CofibrantReplacementData (C := C) where
  Q := q.Q
  q := a.hom ≫ q.q
  q_cofibrant := q.q_cofibrant
  q_trivialFibration X := by
    change trivialFibrations C (a.hom.app X ≫ q.q.app X)
    exact (trivialFibrations C).comp_mem _ _ (mem_trivialFibrations _) (q.q_trivialFibration X)

private def twistR (b : r.R ≅ r.R) : FibrantReplacementData (C := C) where
  R := r.R
  r := r.r ≫ b.hom
  r_fibrant := r.r_fibrant
  r_trivialCofibration X := by
    change trivialCofibrations C (r.r.app X ≫ b.hom.app X)
    exact (trivialCofibrations C).comp_mem _ _ (r.r_trivialCofibration X)
      (mem_trivialCofibrations _)

example (X Y Z : C) [IsCofibrant Y] [IsFibrant Y]
    (a : q.Q ≅ q.Q) (b : r.R ≅ r.R)
    (differentQ : a.hom.app Y ≫ q.q.app Y ≠ q.q.app Y)
    (differentR : r.r.app Y ≫ b.hom.app Y ≠ r.r.app Y) :
    twistQ q a ≠ q ∧ twistR r b ≠ r ∧
      chosen d q r X Y Z ≫ cmp d q (twistQ q a) r (twistR r b) X Z =
        (cmp d q (twistQ q a) r (twistR r b) X Y ⊗ₘ
          cmp d q (twistQ q a) r (twistR r b) Y Z) ≫ chosen d (twistQ q a) (twistR r b) X Y Z := by
  refine ⟨?_, ?_, derivedChoiceIso_map_comp_bifibrant_middle q r h
    (twistQ q a) (twistR r b) X Y Z⟩
  · intro eq
    have same : ∀ (l t : CofibrantReplacementData (C := C)), l = t → HEq l.q t.q := by
      intro lhs rhs he
      subst rhs
      rfl
    exact differentQ (congrArg (fun t : q.Q ⟶ 𝟭 C => t.app Y)
      (eq_of_heq (same (twistQ q a) q eq)))
  · intro eq
    have same : ∀ (l t : FibrantReplacementData (C := C)), l = t → HEq l.r t.r := by
      intro lhs rhs he
      subst rhs
      rfl
    exact differentR (congrArg (fun t : 𝟭 C ⟶ r.R => t.app Y)
      (eq_of_heq (same (twistR r b) r eq)))

private abbrev orig (X Y : C) : (γV).obj (X ⟶[V] Y) ⟶
    ((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y) :=
  ((originalToDerived q r h).app (op X)).app Y

-- Change the counit and the unit successively, and read the entire composite in the final Hom.
example (X Y Z : C) [IsFibrant Y] :
    ((orig d q r X Y ⊗ₘ orig d q r Y Z) ≫ chosen d q r X Y Z) ≫
      cmp d q q₂ r r X Z ≫ cmp d q₂ q₂ r r₂ X Z ≫ (valueIso q₂ r₂ h X Z).hom =
    Functor.LaxMonoidal.μ γV _ _ ≫ (γV).map (eComp V X Y Z ≫
      eHomWhiskerRight V (q₂.q.app X) Z ≫ eHomWhiskerLeft V (q₂.Q.obj X) (r₂.r.app Z)) := by
  let projected := Enriched.ProjectedComposition.comp γV X Y Z
  let finish := valueIso q₂ r₂ h X Z
  let first := cmp d q q₂ r r X Z
  let second := cmp d q₂ q₂ r r₂ X Z
  let direct := cmp d q q₂ r r₂ X Z
  have successive : first ≫ second = direct :=
    congrArg (fun t => (t.hom.app (op ((γC).obj X))).app ((γC).obj Z))
      (derivedChoiceIso_trans q q₂ q₂ r r r₂ h)
  have sq : orig d q r X Z ≫ direct = orig d q₂ r₂ X Z :=
    congrArg (fun t => (t.app (op X)).app Z) (originalToDerived_choice q q₂ r r₂ h)
  let word : (X ⟶[V] Z) ⟶ (q₂.Q.obj X ⟶[V] r₂.R.obj Z) :=
    eHomWhiskerRight V (q₂.q.app X) Z ≫ eHomWhiskerLeft V (q₂.Q.obj X) (r₂.r.app Z)
  have coord : orig d q₂ r₂ X Z ≫ finish.hom = (γV).map word := by
    change ((γV).map word ≫ finish.inv) ≫ finish.hom = _
    exact (Category.assoc _ _ _).trans ((congrArg ((γV).map word ≫ ·) finish.inv_hom_id).trans
      (Category.comp_id _))
  calc
    _ = (projected ≫ orig d q r X Z) ≫ first ≫ second ≫ finish.hom :=
      congrArg (fun k => k ≫ first ≫ second ≫ finish.hom)
        (originalToDerived_map_comp q r h X Y Z).symm
    _ = projected ≫ (orig d q r X Z ≫ (first ≫ second)) ≫ finish.hom := by
      simp only [Category.assoc]
    _ = projected ≫ (orig d q r X Z ≫ direct) ≫ finish.hom :=
      congrArg (fun k => projected ≫ (orig d q r X Z ≫ k) ≫ finish.hom) successive
    _ = projected ≫ orig d q₂ r₂ X Z ≫ finish.hom :=
      congrArg (fun k => projected ≫ k ≫ finish.hom) sq
    _ = projected ≫ (γV).map word := congrArg (projected ≫ ·) coord
    _ = _ := by
      change (Functor.LaxMonoidal.μ γV _ _ ≫ (γV).map (eComp V X Y Z)) ≫ (γV).map word = _
      rw [Category.assoc, ← (γV).map_comp]

#print axioms EnrichedReplacementChoiceNaturality.originalToDerived_map_comp
#print axioms EnrichedReplacementChoiceNaturality.derivedChoiceIso_map_comp_at_bifibrant_middle
#print axioms EnrichedReplacementChoiceNaturality.derivedChoiceIso_map_comp_bifibrant_middle

end MathlibExtTest.EnrichedReplacementMiddleComposition
