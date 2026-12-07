/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Closed.PointwiseRing
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZero

/-!
# The Kock–Lawvere axiom

Let `R` be a commutative ring object in a cartesian monoidal category `C`. A morphism
`ε : E ⟶ R`, a coordinate on `E`, has unique affine expansions (`HasUniqueAffineExpansion ε`)
when for every parameter object `T` every morphism `F : T ⊗ E ⟶ R` is
`fst ≫ a + (snd ≫ ε) * (fst ≫ b)` for unique `a b : T ⟶ R`, that is
`F (t, e) = a t + ε e * b t`. This needs no closed structure. When `E` has one, the affine map
`affineMap ε : R ⊗ R ⟶ (ihom E).obj R` sends `(a, b)` to the function `e ↦ a + ε e * b`, and it
is an isomorphism exactly when `ε` has unique affine expansions (`isIso_affineMap_iff`). Both
properties are invariant under isomorphisms of the coordinate's domain, and expansions are
preserved by every change of parameters.

For the object of first-order infinitesimals `D` with coordinate `ι`, the Kock–Lawvere axiom
`KockLawvere R` says that `α = affineMap ι : R ⊗ R ⟶ (ihom D).obj R`, `α (a, b) d = a + d * b`,
is an isomorphism; equivalently, `ι` has unique affine expansions (`kockLawvere_iff`), so every
`F : T ⊗ D ⟶ R` is `F (t, d) = a t + d * b t` for unique `a` and `b`, where `a t = F (t, 0_D)`.
Under the axiom, the constant part `KockLawvere.constantPart R = inv α ≫ fst R R` is evaluation
at `0_D`, the slope is `KockLawvere.slope R = inv α ≫ snd R R`, every function family is the sum
of its constant part and its slope times `d`, and `d * b₁ = d * b₂` for all infinitesimals `d`,
uniformly in the parameters, implies `b₁ = b₂`. An equalizer of the same pair supplied in place
of `D` satisfies the axiom exactly when `D` does.

The chosen equalizer, `Closed D` and the closed structures named in each statement are the
only limit and closedness assumptions.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Math. Soc. Lecture Note Ser. 333,
  Cambridge University Press, 2006, §I.1, Axiom 1, (1.1) and (1.3); §II.5, Proposition 5.1 and
  Exercises 5.1–5.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonoidalClosed
open scoped AddMonObj RingObj CommRingObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Affine

variable {R : C} [RingObj R] {E : C} (ε : E ⟶ R)

/-- A morphism `ε : E ⟶ R`, a coordinate on `E`, has unique affine expansions when for every
parameter object `T` and every morphism `F : T ⊗ E ⟶ R` there are unique `a b : T ⟶ R` with
`fst T E ≫ a + (snd T E ≫ ε) * (fst T E ≫ b) = F`, that is `F (t, e) = a t + ε e * b t`. -/
def HasUniqueAffineExpansion : Prop :=
  ∀ (T : C) (F : T ⊗ E ⟶ R), ∃! p : (T ⟶ R) × (T ⟶ R),
    fst T E ≫ p.1 + (snd T E ≫ ε) * (fst T E ≫ p.2) = F

variable {ε} in
/-- An affine expansion is an equality of morphisms, so it is preserved by every change of
parameters `q : T' ⟶ T`: restricting `F (t, e) = a t + ε e * b t` along `q` gives the expansion
with coefficients `q ≫ a` and `q ≫ b`. -/
theorem whiskerRight_comp_affine {T T' : C} (q : T' ⟶ T) (a b : T ⟶ R) :
    (q ▷ E) ≫ (fst T E ≫ a + (snd T E ≫ ε) * (fst T E ≫ b)) =
      fst T' E ≫ (q ≫ a) + (snd T' E ≫ ε) * (fst T' E ≫ (q ≫ b)) := by
  rw [AddMonObj.comp_add, MonObj.comp_mul, whiskerRight_fst_assoc, whiskerRight_snd_assoc,
    whiskerRight_fst_assoc]

variable {ε} in
/-- Unique affine expansions are invariant under isomorphism of the domain of the coordinate:
for `e : E' ≅ E`, the coordinate `e.hom ≫ ε` has them exactly when `ε` has. -/
theorem hasUniqueAffineExpansion_iff_of_iso {E' : C} (e : E' ≅ E) :
    HasUniqueAffineExpansion (e.hom ≫ ε) ↔ HasUniqueAffineExpansion ε := by
  have key (T : C) (p : (T ⟶ R) × (T ⟶ R)) :
      fst T E' ≫ p.1 + (snd T E' ≫ e.hom ≫ ε) * (fst T E' ≫ p.2) =
        (T ◁ e.hom) ≫ (fst T E ≫ p.1 + (snd T E ≫ ε) * (fst T E ≫ p.2)) := by
    rw [AddMonObj.comp_add, MonObj.comp_mul, whiskerLeft_fst_assoc, whiskerLeft_snd_assoc,
      whiskerLeft_fst_assoc]
  have hcancel {T : C} (F G : T ⊗ E ⟶ R) : (T ◁ e.hom) ≫ F = (T ◁ e.hom) ≫ G ↔ F = G :=
    cancel_epi _
  constructor
  · intro h T F
    obtain ⟨p, hp, hu⟩ := h T ((T ◁ e.hom) ≫ F)
    exact ⟨p, (hcancel _ _).1 ((key T p).symm.trans hp),
      fun q hq ↦ hu q ((key T q).trans (by rw [hq]))⟩
  · intro h T F
    obtain ⟨p, hp, hu⟩ := h T ((T ◁ e.inv) ≫ F)
    have hF : (T ◁ e.hom) ≫ (T ◁ e.inv) ≫ F = F := by
      rw [← Category.assoc, ← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id, Category.id_comp]
    refine ⟨p, ?_, fun q hq ↦ hu q ((hcancel _ _).1 ?_)⟩
    · dsimp only
      rw [key, hp, hF]
    · dsimp only at hq ⊢
      rw [← key, hq, hF]

variable [Closed E]

/-- For a coordinate `ε : E ⟶ R` on an object `E` with a closed structure, the affine map
`R ⊗ R ⟶ (ihom E).obj R` sends `(a, b)` to the function `e ↦ a + ε e * b`: it is the transpose
`curry (snd ≫ fst R R + (fst ≫ ε) * (snd ≫ snd R R))` of `(e, (a, b)) ↦ a + ε e * b`. -/
def affineMap : R ⊗ R ⟶ (ihom E).obj R :=
  curry (snd E (R ⊗ R) ≫ fst R R + (fst E (R ⊗ R) ≫ ε) * (snd E (R ⊗ R) ≫ snd R R))

variable {ε} in
/-- For generalized elements `a b : T ⟶ R`, the family `lift a b ≫ affineMap ε` is the function
`(e, t) ↦ a t + ε e * b t`. -/
@[simp]
theorem uncurry_lift_comp_affineMap {T : C} (a b : T ⟶ R) :
    uncurry (lift a b ≫ affineMap ε) = snd E T ≫ a + (fst E T ≫ ε) * (snd E T ≫ b) := by
  rw [affineMap, uncurry_natural_left, uncurry_curry, AddMonObj.comp_add, MonObj.comp_mul]
  simp

/-- The affine map of `ε` is an isomorphism if and only if `ε` has unique affine expansions. -/
theorem isIso_affineMap_iff : IsIso (affineMap ε) ↔ HasUniqueAffineExpansion ε := by
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun T ↦ ?_
  let e₂ : (T ⟶ (ihom E).obj R) ≃ (T ⊗ E ⟶ R) :=
    ((ihom.adjunction E).homEquiv T R).symm.trans
      { toFun F := (β_ T E).hom ≫ F
        invFun F := (β_ T E).inv ≫ F
        left_inv F := by simp
        right_inv F := by simp }
  have h : (e₂ ∘ fun x : T ⟶ R ⊗ R ↦ x ≫ affineMap ε) ∘ liftEquiv =
      fun p ↦ fst T E ≫ p.1 + (snd T E ≫ ε) * (fst T E ≫ p.2) := by
    funext p
    change (β_ T E).hom ≫ uncurry (lift p.1 p.2 ≫ affineMap ε) = _
    rw [uncurry_lift_comp_affineMap, AddMonObj.comp_add, MonObj.comp_mul, braiding_hom_snd_assoc,
      braiding_hom_fst_assoc, braiding_hom_snd_assoc]
  rw [← Equiv.comp_bijective _ e₂, ← Equiv.bijective_comp liftEquiv, h,
    Function.bijective_iff_existsUnique]

variable {ε} in
/-- Restricting the affine functions of `ε` along `h : E' ⟶ E` gives those of `h ≫ ε`:
`affineMap ε ≫ (pre h).app R = affineMap (h ≫ ε)`. -/
theorem affineMap_comp_pre {E' : C} [Closed E'] (h : E' ⟶ E) :
    affineMap ε ≫ (pre h).app R = affineMap (h ≫ ε) := by
  apply uncurry_injective
  rw [uncurry_pre_app, affineMap, affineMap, uncurry_curry, uncurry_curry, AddMonObj.comp_add,
    MonObj.comp_mul, whiskerRight_snd_assoc, whiskerRight_fst_assoc, whiskerRight_snd_assoc]

variable {ε} in
/-- The affine map of `ε` is an isomorphism exactly when that of `e.hom ≫ ε` is, for an
isomorphism `e : E' ≅ E` and a closed structure on `E'`. -/
theorem isIso_affineMap_iff_of_iso {E' : C} [Closed E'] (e : E' ≅ E) :
    IsIso (affineMap (e.hom ≫ ε)) ↔ IsIso (affineMap ε) := by
  rw [isIso_affineMap_iff, isIso_affineMap_iff, hasUniqueAffineExpansion_iff_of_iso]

end Affine

section KockLawvere

variable (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

/-- The Kock–Lawvere axiom for a commutative ring object `R`, with a chosen object of
first-order infinitesimals `D = firstOrderInfinitesimals R` (the equalizer of `𝟙 R * 𝟙 R` and
`0`, with coordinate `ι`) carrying a closed structure: the canonical map
`α = affineMap ι : R ⊗ R ⟶ (ihom D).obj R`, which sends `(a, b)` to the function
`d ↦ a + d * b`, is an isomorphism. -/
class KockLawvere [Closed (firstOrderInfinitesimals R)] : Prop where
  isIso_affineMap : IsIso (affineMap (firstOrderInfinitesimals.ι R))

attribute [instance] KockLawvere.isIso_affineMap

/-- The parametric form of the Kock–Lawvere axiom: a commutative ring object `R`, with a chosen
object of first-order infinitesimals `D` (coordinate `ι`) carrying a closed structure, satisfies
the axiom exactly when for every parameter object `T` every morphism `F : T ⊗ D ⟶ R` is
`F (t, d) = a t + d * b t` for unique `a b : T ⟶ R`, as an equality
`fst ≫ a + (snd ≫ ι) * (fst ≫ b) = F` of morphisms `T ⊗ D ⟶ R`. -/
theorem kockLawvere_iff [Closed (firstOrderInfinitesimals R)] :
    KockLawvere R ↔ HasUniqueAffineExpansion (firstOrderInfinitesimals.ι R) :=
  ⟨fun h ↦ (isIso_affineMap_iff _).1 h.isIso_affineMap, fun h ↦ ⟨(isIso_affineMap_iff _).2 h⟩⟩

/-- An equalizer `c` of `𝟙 R * 𝟙 R` and `0` supplied in place of `D`, with a closed structure on
its vertex, gives the same axiom: `R` satisfies the Kock–Lawvere axiom exactly when the affine map
of the coordinate `c.ι` is an isomorphism. -/
theorem kockLawvere_iff_isIso_affineMap_of_isLimit [Closed (firstOrderInfinitesimals R)]
    {c : Fork (𝟙 R * 𝟙 R) (0 : R ⟶ R)} (hc : IsLimit c) [Closed c.pt] :
    KockLawvere R ↔ IsIso (affineMap c.ι) := by
  rw [← firstOrderInfinitesimals.isoOfIsLimit_hom_ι hc, isIso_affineMap_iff_of_iso]
  exact ⟨fun h ↦ h.isIso_affineMap, fun h ↦ ⟨h⟩⟩

variable {R} in
/-- In an affine expansion `F = fst ≫ a + (snd ≫ ι) * (fst ≫ b)` of `F : T ⊗ D ⟶ R`, the constant
coefficient is the value of `F` at `0_D`: `a = lift (𝟙 T) (toUnit T ≫ 0_D) ≫ F`. -/
theorem eq_lift_zero_comp_of_eq {T : C} {F : T ⊗ firstOrderInfinitesimals R ⟶ R} {a b : T ⟶ R}
    (h : fst T _ ≫ a + (snd T _ ≫ firstOrderInfinitesimals.ι R) * (fst T _ ≫ b) = F) :
    a = lift (𝟙 T) (toUnit T ≫ firstOrderInfinitesimals.zero R) ≫ F := by
  rw [← h, AddMonObj.comp_add, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc, lift_fst_assoc,
    Category.id_comp, Category.id_comp, firstOrderInfinitesimals.toUnit_zero_ι, zero_mul,
    add_zero]

variable {R} in
/-- Rescaling the infinitesimal variable by a scalar `r : T ⟶ R` that may depend on the
parameters: if `F (t, d) = a t + d * b t`, then `F (t, r t * d) = a t + d * (r t * b t)`, where
`(t, d) ↦ (t, r t * d)` is `lift (fst T D) ((fst T D ≫ r) • snd T D)` for the action of `R` on
`D`. -/
theorem lift_smul_comp_of_eq {T : C} {F : T ⊗ firstOrderInfinitesimals R ⟶ R} {a b : T ⟶ R}
    (r : T ⟶ R)
    (h : fst T _ ≫ a + (snd T _ ≫ firstOrderInfinitesimals.ι R) * (fst T _ ≫ b) = F) :
    lift (fst T _) ((fst T (firstOrderInfinitesimals R) ≫ r) • snd T _) ≫ F =
      fst T _ ≫ a + (snd T _ ≫ firstOrderInfinitesimals.ι R) * (fst T _ ≫ (r * b)) := by
  rw [← h, AddMonObj.comp_add, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc,
    firstOrderInfinitesimals.smul_comp_ι, lift_fst_assoc, MonObj.comp_mul, mul_assoc,
    mul_left_comm]

variable [Closed (firstOrderInfinitesimals R)] [KockLawvere R]

namespace KockLawvere

/-- Under the Kock–Lawvere axiom, the constant-part morphism
`β = inv α ≫ fst R R : (ihom D).obj R ⟶ R`, the first coordinate of the inverse of `α`. -/
def constantPart : (ihom (firstOrderInfinitesimals R)).obj R ⟶ R :=
  inv (affineMap (firstOrderInfinitesimals.ι R)) ≫ fst R R

/-- Under the Kock–Lawvere axiom, the slope morphism `γ = inv α ≫ snd R R : (ihom D).obj R ⟶ R`,
the second coordinate of the inverse of `α`. -/
def slope : (ihom (firstOrderInfinitesimals R)).obj R ⟶ R :=
  inv (affineMap (firstOrderInfinitesimals.ι R)) ≫ snd R R

/-- Under the Kock–Lawvere axiom, the inverse of `α` is the pair of the constant part and the
slope. -/
theorem lift_constantPart_slope :
    lift (constantPart R) (slope R) = inv (affineMap (firstOrderInfinitesimals.ι R)) :=
  lift_comp_fst_snd _

/-- Under the Kock–Lawvere axiom, the constant part of the affine function `d ↦ a + d * b` is `a`.
-/
@[reassoc (attr := simp)]
theorem affineMap_comp_constantPart :
    affineMap (firstOrderInfinitesimals.ι R) ≫ constantPart R = fst R R := by
  rw [constantPart, IsIso.hom_inv_id_assoc]

/-- Under the Kock–Lawvere axiom, the slope of the affine function `d ↦ a + d * b` is `b`. -/
@[reassoc (attr := simp)]
theorem affineMap_comp_slope :
    affineMap (firstOrderInfinitesimals.ι R) ≫ slope R = snd R R := by
  rw [slope, IsIso.hom_inv_id_assoc]

variable {R} in
/-- Under the Kock–Lawvere axiom, every function family `f : T ⟶ (ihom D).obj R` is the affine
family of its constant part and its slope. -/
@[reassoc (attr := simp)]
theorem lift_comp_constantPart_slope_comp_affineMap {T : C}
    (f : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    lift (f ≫ constantPart R) (f ≫ slope R) ≫ affineMap (firstOrderInfinitesimals.ι R) = f := by
  rw [← comp_lift, lift_constantPart_slope, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable {R} in
/-- Under the Kock–Lawvere axiom, every function family `f : T ⟶ (ihom D).obj R` is, as a
morphism `D ⊗ T ⟶ R`, the function `(d, t) ↦ a t + d * b t` with `a = f ≫ constantPart R` and
`b = f ≫ slope R`. -/
theorem uncurry_eq_constantPart_add_slope {T : C}
    (f : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    uncurry f = snd _ T ≫ (f ≫ constantPart R) +
      (fst _ T ≫ firstOrderInfinitesimals.ι R) * (snd _ T ≫ (f ≫ slope R)) := by
  conv_lhs => rw [← lift_comp_constantPart_slope_comp_affineMap f]
  exact uncurry_lift_comp_affineMap _ _

/-- Under the Kock–Lawvere axiom, the constant part is evaluation at the point `0_D`. -/
theorem constantPart_eq_evalAt : constantPart R = evalAt (firstOrderInfinitesimals.zero R) R := by
  apply (cancel_epi (affineMap (firstOrderInfinitesimals.ι R))).1
  rw [affineMap_comp_constantPart, comp_evalAt, affineMap, uncurry_curry, AddMonObj.comp_add,
    MonObj.comp_mul, lift_snd_assoc, lift_fst_assoc, lift_snd_assoc, Category.id_comp,
    Category.id_comp, firstOrderInfinitesimals.toUnit_zero_ι, zero_mul, add_zero]

variable {R} in
/-- Under the Kock–Lawvere axiom, first-order infinitesimals cancel: if `d * b₁ = d * b₂` for all
first-order infinitesimals `d`, uniformly in the parameters, as morphisms `T ⊗ D ⟶ R`, then
`b₁ = b₂`. -/
theorem eq_of_ι_mul_eq {T : C} {b₁ b₂ : T ⟶ R}
    (h : (snd T _ ≫ firstOrderInfinitesimals.ι R) * (fst T _ ≫ b₁) =
      (snd T _ ≫ firstOrderInfinitesimals.ι R) * (fst T _ ≫ b₂)) : b₁ = b₂ := by
  obtain ⟨p, -, hu⟩ := (kockLawvere_iff R).1 inferInstance T
    ((snd T _ ≫ firstOrderInfinitesimals.ι R) * (fst T _ ≫ b₂))
  have h₁ := hu (0, b₁) (by simp [h])
  have h₂ := hu (0, b₂) (by simp)
  exact congrArg (·.2) (h₁.trans h₂.symm)

end KockLawvere

end KockLawvere

end CategoryTheory
