/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.CofinalIntegerProductTailRoos
public import MathlibExt.CategoryTheory.Limits.Shapes.IntegerProductTailFunctorComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosProductComparison

/-!
# Additive transport of the original cofinal-tail finite inverse

The native comparisons on the individual tails form an actual tower
morphism. Composing its product map with the existing Roos product
comparison gives the comparison on the two chosen products. It retains
every original integer coordinate and intertwines the original
identity-minus-bonding-map differences.

The resulting square carries the finite cofinal-tail inverse through
any additive functor. No preservation of countable products is assumed.
The general Roos difference square is reused from its existing owner.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
    (H : C ⥤ D) [H.Additive] (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)

local notation "HA" => fun s : ℤ => H.obj (A s)
local notation "T" => cofinalIntegerProductTailTower A c hc
local notation "HT" => cofinalIntegerProductTailTower HA c hc
local notation "π" N => Pi.π (fun N : ℕ => T.obj (op N)) N
local notation "πH" N => Pi.π (fun N : ℕ => HT.obj (op N)) N

/-- The native comparisons on the original tails form an actual tower morphism. -/
def cofinalIntegerProductTailFunctorComparison : T ⋙ H ⟶ HT where
  app i := piComparison H (fun m : ℕ => A (c i.unop + (m : ℤ)))
  naturality i j f := integerProductTail_piComparison_cutoff H A
    (c j.unop) (c i.unop) (hc (leOfHom f.unop))

local notation "γ" => cofinalIntegerProductTailFunctorComparison H A c hc

/-- Each component retains the image of the same original integer coordinate. -/
@[reassoc]
theorem cofinalIntegerProductTailFunctorComparison_coordinate (N : ℕ) (s : ℤ) :
    γ.app (op N) ≫ integerProductTailCoordinate HA (c N) s =
      H.map (integerProductTailCoordinate A (c N) s) :=
  integerProductTail_piComparison_coordinate H A (c N) s

/-- The native outer product comparison followed by the tail-comparison product map. -/
def cofinalIntegerProductTailProductComparison :
    H.obj (sequentialProduct T) ⟶ sequentialProduct HT :=
  SequentialRoos.productComparison H T ≫ sequentialProductMap γ

local notation "β" => cofinalIntegerProductTailProductComparison H A c hc

/-- The outer projection is the image of the original projection followed by its tail map. -/
@[reassoc]
theorem cofinalIntegerProductTailProductComparison_π (N : ℕ) :
    β ≫ πH N = H.map (π N) ≫ γ.app (op N) := by
  rw [cofinalIntegerProductTailProductComparison, Category.assoc,
    sequentialProductMap_π, ← Category.assoc, SequentialRoos.productComparison_π]

/-- Both chosen product levels retain the image of the same original integer coordinate. -/
@[reassoc]
theorem cofinalIntegerProductTailProductComparison_coordinate (N : ℕ) (s : ℤ) :
    β ≫ πH N ≫ integerProductTailCoordinate HA (c N) s =
      H.map (π N ≫ integerProductTailCoordinate A (c N) s) := by
  rw [← Category.assoc, cofinalIntegerProductTailProductComparison_π, Category.assoc,
    cofinalIntegerProductTailFunctorComparison_coordinate, ← H.map_comp]

/-- The existing Roos square and the actual tower morphism give the difference square. -/
theorem cofinalIntegerProductTailProductComparison_difference :
    H.map (sequentialDifference T) ≫ β = β ≫ sequentialDifference HT := by
  unfold cofinalIntegerProductTailProductComparison
  rw [← Category.assoc, SequentialRoos.productComparison_difference, Category.assoc,
    ← sequentialDifference_naturality, ← Category.assoc]

variable (hcofinal : ∀ s : ℤ, ∃ N : ℕ, s < c N)

/-- The actual finite inverse transports through the native double product comparison. -/
theorem cofinalIntegerProductTailProductComparison_inverse :
    H.map (cofinalIntegerProductTailRoosInverse A c hc hcofinal) ≫ β =
      β ≫ cofinalIntegerProductTailRoosInverse HA c hc hcofinal := by
  apply (cancel_mono (cofinalIntegerProductTailDifferenceIso HA c hc hcofinal).hom).1
  rw [Category.assoc, ← cofinalIntegerProductTailProductComparison_difference,
    ← Category.assoc, ← H.map_comp, cofinalIntegerProductTailInverse_difference,
    H.map_id, Category.id_comp, Category.assoc,
    cofinalIntegerProductTailInverse_difference, Category.comp_id]

variable {A} {B : ℤ → C}

/-- The actual tower comparisons commute with arbitrary original family coefficients. -/
theorem cofinalIntegerProductTailFunctorComparison_coefficient
    (α : ∀ s, A s ⟶ B s) :
    Functor.whiskerRight (cofinalIntegerProductTailCoefficientMap c hc α) H ≫
        cofinalIntegerProductTailFunctorComparison H B c hc =
      γ ≫ cofinalIntegerProductTailCoefficientMap c hc (fun s => H.map (α s)) := by
  ext i
  exact integerProductTail_piComparison_coefficient H α (c i.unop)

variable (A) (d : ℕ → ℤ) (hd : Monotone d) (hcd : ∀ N, c N ≤ d N)

/-- Pointwise cutoff refinements commute with the same native tower comparison. -/
theorem cofinalIntegerProductTailFunctorComparison_refinement :
    Functor.whiskerRight
        (cofinalIntegerProductTailRefinementMap (A := A) c hc d hd hcd) H ≫ γ =
      cofinalIntegerProductTailFunctorComparison H A d hd ≫
        cofinalIntegerProductTailRefinementMap (A := HA) c hc d hd hcd := by
  ext i
  exact integerProductTail_piComparison_cutoff H A (c i.unop) (d i.unop) (hcd i.unop)

end CategoryTheory.Limits
