/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SBISequence.LimitTransport
public import MathlibExt.Algebra.Homology.SBISequence.LimitReindexCoherence
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Algebra.Group.TypeTags.Basic
public meta import Lean.Elab.Tactic.Omega
public meta import Mathlib.Tactic.FinCases

/-!
# Genuine coefficient and initial-reindex limit values

The native group-category tower fixes three integer coordinates and doubles
the fourth. Compatible cone points are formed before comparison. The coefficient
functor is literally X↦X×X, with preservation earned from the native constant
functor and product limits. An initial tail shift is earned by taking the opposite
of the actual predecessor/successor adjunction.

Actual cone projections retain I2, S3 and B5 exactly once. Source/target points,
the two exchange routes, inverse controls and an equalizer use native universal
lifts. No preadditivity, output isomorphism or inverse-limit exactness is assumed.
-/

noncomputable section
open CategoryTheory Limits

namespace SBILimitTransportValueTests

private abbrev C := GrpCat.{0}
private abbrev trivial : C := GrpCat.of PUnit
private abbrev htrivial := GrpCat.isZero_of_subsingleton trivial
private instance : HasZeroMorphisms C := htrivial.hasZeroMorphisms

private theorem zero_apply (X Y : C) (x : X) : (0 : X ⟶ Y) x = 1 := by
  change (htrivial.to_ Y).hom ((htrivial.from_ X).hom x) = 1
  have h : (htrivial.from_ X).hom x = 1 := Subsingleton.elim _ _
  rw [h, map_one]

private abbrev A (n : ℕ) : C := GrpCat.of (Multiplicative (Fin (n + 3) → ℤ))

private def axis (n : ℕ) (i : Fin 3) : A n ⟶ A n := GrpCat.ofHom
  { toFun x := Multiplicative.ofAdd
      (fun q => if q.val = i.val then Multiplicative.toAdd x q else 0)
    map_one' := by funext q; simp
    map_mul' := by
      intro x y
      funext q
      by_cases h : q.val = i.val <;> simp [h] }

private theorem axis_comp_zero (n : ℕ) (i j : Fin 3) (hij : i ≠ j) :
    axis n i ≫ axis n j = 0 := by
  apply GrpCat.ext
  intro x
  rw [zero_apply]
  funext q
  by_cases hq : q.val = j.val
  · have hi : q.val ≠ i.val := by
      intro h
      exact hij (Fin.ext (h.symm.trans hq))
    simp [axis, hq, hi]
  · simp [axis, hq]

private def raw (n : ℕ) : NatSBIDiagram (A := C) where
  H _ := A n
  HC _ := A n
  I _ := axis n 0
  S _ := axis n 1
  B _ := axis n 2
  S_comp_B _ := axis_comp_zero n 1 2 (by decide)
  B_comp_I _ := axis_comp_zero n 2 0 (by decide)
  I_comp_S _ := axis_comp_zero n 0 1 (by decide)

private def pad : A 0 ⟶ A 1 := GrpCat.ofHom
  { toFun x := Multiplicative.ofAdd
      (fun q => if h : q.val < 3 then Multiplicative.toAdd x ⟨q.val, h⟩ else 0)
    map_one' := by funext q; split_ifs <;> rfl
    map_mul' := by
      intro x y
      funext q
      by_cases h : q.val < 3 <;> simp [h] }

private theorem axis_pad (i : Fin 3) : axis 0 i ≫ pad = pad ≫ axis 1 i := by
  apply GrpCat.ext
  intro x
  funext q
  by_cases h : q.val < 3 <;> by_cases hi : q.val = i.val <;>
    simp [axis, pad, GrpCat.comp_apply, h, hi]

private def seed : raw 0 ⟶ raw 1 where
  hMap _ := pad
  hcMap _ := pad
  I_naturality _ := axis_pad 0
  S_naturality _ := axis_pad 1
  B_naturality _ := axis_pad 2

private def tailScale (r : ℤ) : A 1 ⟶ A 1 := GrpCat.ofHom
  { toFun x := Multiplicative.ofAdd
      (fun q => if q = (3 : Fin 4) then r * Multiplicative.toAdd x q else Multiplicative.toAdd x q)
    map_one' := by funext q; simp
    map_mul' := by
      intro x y
      funext q
      by_cases h : q = (3 : Fin 4) <;> simp [h, mul_add] }

private theorem tailScale_comp (r s : ℤ) : tailScale r ≫ tailScale s = tailScale (s * r) := by
  apply GrpCat.ext
  intro x
  funext q
  by_cases h : q = (3 : Fin 4) <;> simp [tailScale, GrpCat.comp_apply, h, mul_assoc]

private theorem tailScale_one : tailScale 1 = 𝟙 (A 1) := by
  apply GrpCat.ext
  intro x
  funext q
  simp [tailScale]

private theorem axis_tailScale (i : Fin 3) (r : ℤ) :
    axis 1 i ≫ tailScale r = tailScale r ≫ axis 1 i := by
  apply GrpCat.ext
  intro x
  funext q
  by_cases h : q = (3 : Fin 4)
  · subst q
    have hi : (3 : ℕ) ≠ i.val := by omega
    simp [axis, tailScale, hi]
  · by_cases hi : q.val = i.val <;> simp [axis, tailScale, GrpCat.comp_apply, h, hi]

private theorem pad_tailScale (r : ℤ) : pad ≫ tailScale r = pad := by
  apply GrpCat.ext
  intro x
  funext q
  by_cases h : q = (3 : Fin 4)
  · subst q
    simp [pad, tailScale, GrpCat.comp_apply]
  · simp [pad, tailScale, GrpCat.comp_apply, h]

private def transition (n : ℕ) : raw 1 ⟶ raw 1 where
  hMap _ := tailScale (2 ^ n)
  hcMap _ := tailScale (2 ^ n)
  I_naturality _ := axis_tailScale 0 _
  S_naturality _ := axis_tailScale 1 _
  B_naturality _ := axis_tailScale 2 _

private theorem transition_zero : transition 0 = 𝟙 (raw 1) := by
  apply NatSBIDiagram.hom_ext <;> intro n <;>
    simpa only [transition, pow_zero, NatSBIDiagram.id_hMap,
      NatSBIDiagram.id_hcMap] using tailScale_one

private theorem transition_comp (n m : ℕ) : transition n ≫ transition m = transition (n + m) := by
  apply NatSBIDiagram.hom_ext <;> intro k <;>
    simp only [transition, NatSBIDiagram.comp_hMap, NatSBIDiagram.comp_hcMap,
      tailScale_comp, ← pow_add, Nat.add_comm]

private theorem seed_transition (n : ℕ) : seed ≫ transition n = seed := by
  apply NatSBIDiagram.hom_ext <;> intro k <;> exact pad_tailScale (2 ^ n)

private abbrev J := ℕᵒᵖ
private def tower : J ⥤ NatSBIDiagram (A := C) where
  obj _ := raw 1
  map {r s} _ := transition (r.unop - s.unop)
  map_id r := by rw [Nat.sub_self, transition_zero]
  map_comp {r s t} f g := by
    have hrs : s.unop ≤ r.unop := leOfHom f.unop
    have hst : t.unop ≤ s.unop := leOfHom g.unop
    have h : r.unop - t.unop = (r.unop - s.unop) + (s.unop - t.unop) := by omega
    change transition (r.unop - t.unop) =
      transition (r.unop - s.unop) ≫ transition (s.unop - t.unop)
    rw [transition_comp, h]

private def step (n : ℕ) : Opposite.op (n + 1) ⟶ Opposite.op n :=
  (homOfLE (Nat.le_succ n)).op

private def vector : A 0 := Multiplicative.ofAdd
  (fun q => if q = 0 then 2 else if q = 1 then 3 else 5)
private def missingTail : A 1 := Multiplicative.ofAdd
  (fun q => if q = (3 : Fin 4) then 1 else 0)

private def seedCone : Cone tower where
  pt := raw 0
  π :=
    { app _ := seed
      naturality := fun {r s} f => by
        change (𝟙 _) ≫ seed = seed ≫ transition (r.unop - s.unop)
        rw [Category.id_comp, seed_transition] }

private instance : HasLimitsOfShape J C := by infer_instance
private abbrev L := NatSBIDiagram.limitDiagram tower
private abbrev liftSeed := NatSBIDiagram.limitLift seedCone
private def point : L.HC 0 := liftSeed.hcMap 0 vector
private def periodPoint : L.HC 2 := liftSeed.hcMap 2 vector
private def ordinaryPoint : L.H 0 := liftSeed.hMap 0 vector

private theorem point_projection (n : ℕ) :
    (NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 0 point = pad vector := by
  have h := congrArg (fun f => f.hcMap 0)
    (NatSBIDiagram.limit_lift_π seedCone (Opposite.op n))
  exact ConcreteCategory.congr_hom h vector

private theorem B_projection (n : ℕ) :
    (NatSBIDiagram.πLimit tower (Opposite.op n)).hMap 1 (L.B 0 point) = axis 1 2 (pad vector) := by
  have h := ConcreteCategory.congr_hom
    ((NatSBIDiagram.πLimit tower (Opposite.op n)).B_naturality 0) point
  change (NatSBIDiagram.πLimit tower (Opposite.op n)).hMap 1 (L.B 0 point) =
    axis 1 2 ((NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 0 point) at h
  rw [point_projection] at h
  exact h

private theorem S_projection (n : ℕ) :
    (NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 0 (L.S 0 periodPoint) =
      axis 1 1 (pad vector) := by
  have h := ConcreteCategory.congr_hom
    ((NatSBIDiagram.πLimit tower (Opposite.op n)).S_naturality 0) periodPoint
  have hp := congrArg (fun f => f.hcMap 2)
    (NatSBIDiagram.limit_lift_π seedCone (Opposite.op n))
  have hv := ConcreteCategory.congr_hom hp vector
  change (NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 2 periodPoint = pad vector at hv
  change (NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 0 (L.S 0 periodPoint) =
    axis 1 1 ((NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 2 periodPoint) at h
  rw [hv] at h
  exact h

private theorem I_projection (n : ℕ) :
    (NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 0 (L.I 0 ordinaryPoint) =
      axis 1 0 (pad vector) := by
  have h := ConcreteCategory.congr_hom
    ((NatSBIDiagram.πLimit tower (Opposite.op n)).I_naturality 0) ordinaryPoint
  have hp := congrArg (fun f => f.hMap 0)
    (NatSBIDiagram.limit_lift_π seedCone (Opposite.op n))
  have hv := ConcreteCategory.congr_hom hp vector
  change (NatSBIDiagram.πLimit tower (Opposite.op n)).hMap 0 ordinaryPoint = pad vector at hv
  change (NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 0 (L.I 0 ordinaryPoint) =
    axis 1 0 ((NatSBIDiagram.πLimit tower (Opposite.op n)).hMap 0 ordinaryPoint) at h
  rw [hv] at h
  exact h
private abbrev E := WalkingParallelPair
private abbrev equalizerDiagram : E ⥤ NatSBIDiagram (A := C) :=
  parallelPair (𝟙 (raw 1)) (transition 1)
private instance : HasLimitsOfShape E C := by infer_instance
private def equalizerCone : Cone equalizerDiagram :=
  Fork.ofι seed (by rw [Category.comp_id, seed_transition])
private abbrev EL := NatSBIDiagram.limitDiagram equalizerDiagram
private def equalizerPoint : EL.HC 0 :=
  (NatSBIDiagram.limitLift equalizerCone).hcMap 0 vector

private theorem equalizer_projection :
    (NatSBIDiagram.πLimit equalizerDiagram WalkingParallelPair.zero).hcMap 0 equalizerPoint =
      pad vector := by
  have h := congrArg (fun f => f.hcMap 0)
    (NatSBIDiagram.limit_lift_π equalizerCone WalkingParallelPair.zero)
  exact ConcreteCategory.congr_hom h vector

private def doubling : C ⥤ C where
  obj X := GrpCat.of (X × X)
  map f := GrpCat.ofHom (f.hom.prodMap f.hom)
  map_id X := by apply GrpCat.ext; intro x; rfl
  map_comp f g := by apply GrpCat.ext; intro x; rfl

private instance : doubling.PreservesZeroMorphisms where
  map_zero X Y := by
    apply GrpCat.ext
    intro x
    change ((0 : X ⟶ Y) x.1, (0 : X ⟶ Y) x.2) =
      (0 : GrpCat.of (X × X) ⟶ GrpCat.of (Y × Y)) x
    rw [zero_apply, zero_apply, zero_apply]
    rfl

private abbrev B := Discrete Bool
private instance : HasLimitsOfShape B C := by infer_instance
private abbrev constantProductFunctor : C ⥤ C :=
  Functor.const B ⋙ (lim (J := B) (C := C))

private def productCone (X : C) : Cone ((Functor.const B).obj X) where
  pt := GrpCat.of (X × X)
  π := Discrete.natTrans (fun p => if p.as then GrpCat.ofHom (MonoidHom.snd X X)
    else GrpCat.ofHom (MonoidHom.fst X X))

private def productConeIsLimit (X : C) : IsLimit (productCone X) where
  lift s := GrpCat.ofHom ((s.π.app ⟨false⟩).hom.prod (s.π.app ⟨true⟩).hom)
  fac s p := by
    rcases p with ⟨b⟩
    cases b <;> apply GrpCat.ext <;> intro x <;> rfl
  uniq s m w := by
    apply GrpCat.ext
    intro x
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (w ⟨false⟩) x
    · exact ConcreteCategory.congr_hom (w ⟨true⟩) x

private def productIso (X : C) : doubling.obj X ≅ constantProductFunctor.obj X :=
  (productConeIsLimit X).conePointUniqueUpToIso
    (limit.isLimit ((Functor.const B).obj X))

private theorem product_iso_π (X : C) (p : B) :
    (productIso X).hom ≫ limit.π ((Functor.const B).obj X) p = (productCone X).π.app p :=
  IsLimit.conePointUniqueUpToIso_hom_comp (productConeIsLimit X)
    (limit.isLimit ((Functor.const B).obj X)) p

private theorem product_iso_naturality {X Y : C} (f : X ⟶ Y) :
    doubling.map f ≫ (productIso Y).hom =
      (productIso X).hom ≫ constantProductFunctor.map f := by
  apply limit.hom_ext
  intro p
  rw [Category.assoc, product_iso_π]
  change doubling.map f ≫ (productCone Y).π.app p =
    (productIso X).hom ≫ limMap ((Functor.const B).map f) ≫
      limit.π ((Functor.const B).obj Y) p
  rw [limMap_π, ← Category.assoc, product_iso_π]
  rcases p with ⟨b⟩
  cases b <;> apply GrpCat.ext <;> intro x <;> rfl

private def doublingNativeIso : doubling ≅ constantProductFunctor :=
  NatIso.ofComponents productIso product_iso_naturality

private instance : PreservesLimitsOfShape J constantProductFunctor := by infer_instance
private instance : PreservesLimitsOfShape E constantProductFunctor := by infer_instance
private instance : PreservesLimitsOfShape J doubling :=
  preservesLimitsOfShape_of_natIso doublingNativeIso.symm
private instance : PreservesLimitsOfShape E doubling :=
  preservesLimitsOfShape_of_natIso doublingNativeIso.symm

private def successor : ℕ ⥤ ℕ where
  obj n := n + 1
  map f := homOfLE (Nat.add_le_add_right (leOfHom f) 1)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def predecessor : ℕ ⥤ ℕ where
  obj n := n - 1
  map f := homOfLE (Nat.sub_le_sub_right (leOfHom f) 1)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def predecessorSuccessorAdjunction : predecessor ⊣ successor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun n m =>
        { toFun f := homOfLE (Nat.sub_le_iff_le_add.mp (leOfHom f))
          invFun f := homOfLE (Nat.sub_le_iff_le_add.mpr (leOfHom f))
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

private instance : successor.Final := Functor.final_of_adjunction predecessorSuccessorAdjunction
private abbrev shift : J ⥤ J := successor.op
private instance : shift.Initial := by infer_instance

private abbrev shiftedCone := seedCone.whisker shift
private abbrev shiftedL := NatSBIDiagram.limitDiagram (shift ⋙ tower)
private def shiftedPoint : shiftedL.HC 0 := (NatSBIDiagram.limitLift shiftedCone).hcMap 0 vector
private def shiftedPeriodPoint : shiftedL.HC 2 :=
  (NatSBIDiagram.limitLift shiftedCone).hcMap 2 vector
private def shiftedOrdinaryPoint : shiftedL.H 0 :=
  (NatSBIDiagram.limitLift shiftedCone).hMap 0 vector

private abbrev productTower := tower ⋙ NatSBIDiagram.mapFunctor doubling
private abbrev productConeOfSeed := (NatSBIDiagram.mapFunctor doubling).mapCone seedCone
private abbrev PL := NatSBIDiagram.limitDiagram productTower
private def productPoint : PL.HC 0 :=
  (NatSBIDiagram.limitLift productConeOfSeed).hcMap 0 (vector, vector)
private def productPeriodPoint : PL.HC 2 :=
  (NatSBIDiagram.limitLift productConeOfSeed).hcMap 2 (vector, vector)
private def productOrdinaryPoint : PL.H 0 :=
  (NatSBIDiagram.limitLift productConeOfSeed).hMap 0 (vector, vector)

private abbrev shiftedProductCone := (NatSBIDiagram.mapFunctor doubling).mapCone shiftedCone
private abbrev shiftedPL := NatSBIDiagram.limitDiagram (shift ⋙ productTower)
private def shiftedProductPoint : shiftedPL.HC 0 :=
  (NatSBIDiagram.limitLift shiftedProductCone).hcMap 0 (vector, vector)

private def shiftedProductPeriodPoint : shiftedPL.HC 2 :=
  (NatSBIDiagram.limitLift shiftedProductCone).hcMap 2 (vector, vector)
private def shiftedProductOrdinaryPoint : shiftedPL.H 0 :=
  (NatSBIDiagram.limitLift shiftedProductCone).hMap 0 (vector, vector)

private abbrev coefficientIso := NatSBIDiagram.mapLimitIso doubling tower
private abbrev reindexIso := NatSBIDiagram.limitReindexIso tower shift
private abbrev weakCoefficientIso := NatSBIDiagram.mapReindexedLimitIso doubling tower shift
private abbrev productReindexIso := NatSBIDiagram.limitReindexIso productTower shift

private theorem coefficient_point : coefficientIso.hom.hcMap 0 (point, point) = productPoint := by
  have h := congrArg (fun f => f.hcMap 0) (NatSBIDiagram.map_limit_lift doubling seedCone)
  exact ConcreteCategory.congr_hom h (vector, vector)

private theorem coefficient_period_point :
    coefficientIso.hom.hcMap 2 (periodPoint, periodPoint) = productPeriodPoint := by
  have h := congrArg (fun f => f.hcMap 2) (NatSBIDiagram.map_limit_lift doubling seedCone)
  exact ConcreteCategory.congr_hom h (vector, vector)

private theorem coefficient_ordinary_point :
    coefficientIso.hom.hMap 0 (ordinaryPoint, ordinaryPoint) = productOrdinaryPoint := by
  have h := congrArg (fun f => f.hMap 0) (NatSBIDiagram.map_limit_lift doubling seedCone)
  exact ConcreteCategory.congr_hom h (vector, vector)

private theorem reindex_point : reindexIso.hom.hcMap 0 point = shiftedPoint := by
  have h := congrArg (fun f => f.hcMap 0) (NatSBIDiagram.limit_lift_reindex seedCone shift)
  exact ConcreteCategory.congr_hom h vector

private theorem weak_coefficient_point :
    weakCoefficientIso.hom.hcMap 0 (shiftedPoint, shiftedPoint) = shiftedProductPoint := by
  have h := congrArg (fun f => f.hcMap 0)
    (NatSBIDiagram.map_reindexed_limit_lift doubling shift shiftedCone)
  exact ConcreteCategory.congr_hom h (vector, vector)

private theorem weak_coefficient_period_point :
    weakCoefficientIso.hom.hcMap 2 (shiftedPeriodPoint, shiftedPeriodPoint) =
      shiftedProductPeriodPoint := by
  have h := congrArg (fun f => f.hcMap 2)
    (NatSBIDiagram.map_reindexed_limit_lift doubling shift shiftedCone)
  exact ConcreteCategory.congr_hom h (vector, vector)

private theorem weak_coefficient_ordinary_point :
    weakCoefficientIso.hom.hMap 0 (shiftedOrdinaryPoint, shiftedOrdinaryPoint) =
      shiftedProductOrdinaryPoint := by
  have h := congrArg (fun f => f.hMap 0)
    (NatSBIDiagram.map_reindexed_limit_lift doubling shift shiftedCone)
  exact ConcreteCategory.congr_hom h (vector, vector)

private theorem product_reindex_point :
    productReindexIso.hom.hcMap 0 productPoint = shiftedProductPoint := by
  have h := congrArg (fun f => f.hcMap 0)
    (NatSBIDiagram.limit_lift_reindex productConeOfSeed shift)
  exact ConcreteCategory.congr_hom h (vector, vector)

private theorem product_projection (n : ℕ) :
    (NatSBIDiagram.πLimit productTower (Opposite.op n)).hcMap 0 productPoint =
      (pad vector, pad vector) := by
  have hm := congrArg (fun f => f.hcMap 0)
    (NatSBIDiagram.map_limit_iso_π doubling tower (Opposite.op n))
  have h := ConcreteCategory.congr_hom hm (point, point)
  change (NatSBIDiagram.πLimit productTower (Opposite.op n)).hcMap 0
      (coefficientIso.hom.hcMap 0 (point, point)) =
    ((NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 0 point,
      (NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 0 point) at h
  rw [coefficient_point, point_projection] at h
  exact h

private theorem product_period_projection (n : ℕ) :
    (NatSBIDiagram.πLimit productTower (Opposite.op n)).hcMap 2 productPeriodPoint =
      (pad vector, pad vector) := by
  have h := congrArg (fun f => f.hcMap 2)
    (NatSBIDiagram.limit_lift_π productConeOfSeed (Opposite.op n))
  exact ConcreteCategory.congr_hom h (vector, vector)

private theorem product_ordinary_projection (n : ℕ) :
    (NatSBIDiagram.πLimit productTower (Opposite.op n)).hMap 0 productOrdinaryPoint =
      (pad vector, pad vector) := by
  have h := congrArg (fun f => f.hMap 0)
    (NatSBIDiagram.limit_lift_π productConeOfSeed (Opposite.op n))
  exact ConcreteCategory.congr_hom h (vector, vector)

private theorem product_B_projection (n : ℕ) :
    (NatSBIDiagram.πLimit productTower (Opposite.op n)).hMap 1 (PL.B 0 productPoint) =
      (axis 1 2 (pad vector), axis 1 2 (pad vector)) := by
  have h := ConcreteCategory.congr_hom
    ((NatSBIDiagram.πLimit productTower (Opposite.op n)).B_naturality 0) productPoint
  change (NatSBIDiagram.πLimit productTower (Opposite.op n)).hMap 1 (PL.B 0 productPoint) =
    ((NatSBIDiagram.mapFunctor doubling).obj (raw 1)).B 0
      ((NatSBIDiagram.πLimit productTower (Opposite.op n)).hcMap 0 productPoint) at h
  rw [product_projection] at h
  exact h

private theorem product_S_projection (n : ℕ) :
    (NatSBIDiagram.πLimit productTower (Opposite.op n)).hcMap 0 (PL.S 0 productPeriodPoint) =
      (axis 1 1 (pad vector), axis 1 1 (pad vector)) := by
  have h := ConcreteCategory.congr_hom
    ((NatSBIDiagram.πLimit productTower (Opposite.op n)).S_naturality 0) productPeriodPoint
  change (NatSBIDiagram.πLimit productTower (Opposite.op n)).hcMap 0 (PL.S 0 productPeriodPoint) =
    ((NatSBIDiagram.mapFunctor doubling).obj (raw 1)).S 0
      ((NatSBIDiagram.πLimit productTower (Opposite.op n)).hcMap 2 productPeriodPoint) at h
  rw [product_period_projection] at h
  exact h

private theorem product_I_projection (n : ℕ) :
    (NatSBIDiagram.πLimit productTower (Opposite.op n)).hcMap 0 (PL.I 0 productOrdinaryPoint) =
      (axis 1 0 (pad vector), axis 1 0 (pad vector)) := by
  have h := ConcreteCategory.congr_hom
    ((NatSBIDiagram.πLimit productTower (Opposite.op n)).I_naturality 0) productOrdinaryPoint
  change (NatSBIDiagram.πLimit productTower (Opposite.op n)).hcMap 0 (PL.I 0 productOrdinaryPoint) =
    ((NatSBIDiagram.mapFunctor doubling).obj (raw 1)).I 0
      ((NatSBIDiagram.πLimit productTower (Opposite.op n)).hMap 0 productOrdinaryPoint) at h
  rw [product_ordinary_projection] at h
  exact h

private theorem shifted_projection (n : ℕ) :
    (NatSBIDiagram.πLimit (shift ⋙ tower) (Opposite.op n)).hcMap 0 shiftedPoint = pad vector := by
  have h := congrArg (fun f => f.hcMap 0)
    (NatSBIDiagram.limit_reindex_iso_π tower shift (Opposite.op n))
  have hv := ConcreteCategory.congr_hom h point
  rw [reindex_point] at hv
  exact hv.trans (point_projection (n + 1))

private theorem shifted_product_projection (n : ℕ) :
    (NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).hcMap 0 shiftedProductPoint =
      (pad vector, pad vector) := by
  have h := congrArg (fun f => f.hcMap 0)
    (NatSBIDiagram.limit_reindex_iso_π productTower shift (Opposite.op n))
  have hv := ConcreteCategory.congr_hom h productPoint
  rw [product_reindex_point] at hv
  exact hv.trans (product_projection (n + 1))

private theorem shifted_B_projection (n : ℕ) :
    (NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).hMap 1
      (shiftedPL.B 0 shiftedProductPoint) =
      (axis 1 2 (pad vector), axis 1 2 (pad vector)) := by
  have h := ConcreteCategory.congr_hom
    ((NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).B_naturality 0)
    shiftedProductPoint
  change (NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).hMap 1
      (shiftedPL.B 0 shiftedProductPoint) =
    ((NatSBIDiagram.mapFunctor doubling).obj (raw 1)).B 0
      ((NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).hcMap 0
        shiftedProductPoint) at h
  rw [shifted_product_projection] at h
  exact h

private theorem shifted_S_projection (n : ℕ) :
    (NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).hcMap 0
      (shiftedPL.S 0 shiftedProductPeriodPoint) =
      (axis 1 1 (pad vector), axis 1 1 (pad vector)) := by
  have h := ConcreteCategory.congr_hom
    ((NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).S_naturality 0)
    shiftedProductPeriodPoint
  have hp := congrArg (fun f => f.hcMap 2)
    (NatSBIDiagram.limit_lift_π shiftedProductCone (Opposite.op n))
  have hv := ConcreteCategory.congr_hom hp (vector, vector)
  change (NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).hcMap 2
    shiftedProductPeriodPoint = (pad vector, pad vector) at hv
  rw [hv] at h
  exact h

private theorem shifted_I_projection (n : ℕ) :
    (NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).hcMap 0
      (shiftedPL.I 0 shiftedProductOrdinaryPoint) =
      (axis 1 0 (pad vector), axis 1 0 (pad vector)) := by
  have h := ConcreteCategory.congr_hom
    ((NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).I_naturality 0)
    shiftedProductOrdinaryPoint
  have hp := congrArg (fun f => f.hMap 0)
    (NatSBIDiagram.limit_lift_π shiftedProductCone (Opposite.op n))
  have hv := ConcreteCategory.congr_hom hp (vector, vector)
  change (NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).hMap 0
    shiftedProductOrdinaryPoint = (pad vector, pad vector) at hv
  rw [hv] at h
  exact h

private abbrev productEqualizer := equalizerDiagram ⋙ NatSBIDiagram.mapFunctor doubling
private abbrev productEqualizerCone := (NatSBIDiagram.mapFunctor doubling).mapCone equalizerCone
private def productEqualizerPoint : (NatSBIDiagram.limitDiagram productEqualizer).HC 0 :=
  (NatSBIDiagram.limitLift productEqualizerCone).hcMap 0 (vector, vector)

private theorem equalizer_coefficient_point :
    (NatSBIDiagram.mapLimitIso doubling equalizerDiagram).hom.hcMap 0
      (equalizerPoint, equalizerPoint) = productEqualizerPoint := by
  have h := congrArg (fun f => f.hcMap 0)
    (NatSBIDiagram.map_limit_lift doubling equalizerCone)
  exact ConcreteCategory.congr_hom h (vector, vector)

example (n : ℕ) : ∀ x : A 1, (tower.map (step n)).hcMap 0 x ≠ missingTail := by
  intro x h
  have hv := congrArg (fun y => Multiplicative.toAdd y (3 : Fin 4)) h
  change (2 ^ ((n + 1) - n) : ℤ) * Multiplicative.toAdd x (3 : Fin 4) = 1 at hv
  have he : (n + 1) - n = 1 := by omega
  rw [he, pow_one] at hv
  omega

example : shift.obj (Opposite.op 0) = Opposite.op 1 := rfl
example : shift.Initial := inferInstance

example : coefficientIso.hom.hcMap 0 (point, point) = productPoint := coefficient_point

example : coefficientIso.inv.hcMap 0 productPoint = (point, point) := by
  let e := (NatSBIDiagram.evalHC 0).mapIso coefficientIso
  have h := ConcreteCategory.congr_hom e.hom_inv_id (point, point)
  change coefficientIso.inv.hcMap 0 (coefficientIso.hom.hcMap 0 (point, point)) =
    (point, point) at h
  rw [coefficient_point] at h
  exact h

example : reindexIso.hom.hcMap 0 point = shiftedPoint := reindex_point

example : reindexIso.inv.hcMap 0 shiftedPoint = point := by
  let e := (NatSBIDiagram.evalHC 0).mapIso reindexIso
  have h := ConcreteCategory.congr_hom e.hom_inv_id point
  change reindexIso.inv.hcMap 0 (reindexIso.hom.hcMap 0 point) = point at h
  rw [reindex_point] at h
  exact h

example (n : ℕ) : (NatSBIDiagram.πLimit (shift ⋙ tower) (Opposite.op n)).hcMap 0
    shiftedPoint = pad vector := shifted_projection n

example : weakCoefficientIso.hom.hcMap 0 (shiftedPoint, shiftedPoint) = shiftedProductPoint :=
  weak_coefficient_point

example : weakCoefficientIso.inv.hcMap 0 shiftedProductPoint = (shiftedPoint, shiftedPoint) := by
  let e := (NatSBIDiagram.evalHC 0).mapIso weakCoefficientIso
  have h := ConcreteCategory.congr_hom e.hom_inv_id (shiftedPoint, shiftedPoint)
  change weakCoefficientIso.inv.hcMap 0
    (weakCoefficientIso.hom.hcMap 0 (shiftedPoint, shiftedPoint)) =
    (shiftedPoint, shiftedPoint) at h
  rw [weak_coefficient_point] at h
  exact h

example : productReindexIso.hom.hcMap 0 (coefficientIso.hom.hcMap 0 (point, point)) =
    shiftedProductPoint := by rw [coefficient_point, product_reindex_point]

example : weakCoefficientIso.hom.hcMap 0
    (((NatSBIDiagram.mapFunctor doubling).map reindexIso.hom).hcMap 0 (point, point)) =
      productReindexIso.hom.hcMap 0 (coefficientIso.hom.hcMap 0 (point, point)) := by
  have h := congrArg (fun f => f.hcMap 0)
    (NatSBIDiagram.map_limit_reindex_exchange doubling tower shift)
  exact ConcreteCategory.congr_hom h (point, point)

example (n : ℕ) : Multiplicative.toAdd
    ((NatSBIDiagram.πLimit productTower (Opposite.op n)).hMap 1 (PL.B 0 productPoint)).1 2 =
      (5 : ℤ) := by rw [product_B_projection]; rfl

example (n : ℕ) : Multiplicative.toAdd
    ((NatSBIDiagram.πLimit productTower (Opposite.op n)).hcMap 0
      (PL.S 0 productPeriodPoint)).1 1 = (3 : ℤ) := by rw [product_S_projection]; rfl

example (n : ℕ) : Multiplicative.toAdd
    ((NatSBIDiagram.πLimit productTower (Opposite.op n)).hcMap 0
      (PL.I 0 productOrdinaryPoint)).1 0 = (2 : ℤ) := by rw [product_I_projection]; rfl

example (n : ℕ) : Multiplicative.toAdd
    ((NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).hcMap 0
      shiftedProductPoint).1 3 = (0 : ℤ) := by rw [shifted_product_projection]; rfl

example : PL.B 0 productPoint ≠ 1 := by
  intro h
  have hv := congrArg (fun y => Multiplicative.toAdd
    ((NatSBIDiagram.πLimit productTower (Opposite.op 0)).hMap 1 y).1 (2 : Fin 4)) h
  rw [product_B_projection, map_one] at hv
  change (5 : ℤ) = 0 at hv
  omega

example : PL.S 0 productPeriodPoint ≠ 1 := by
  intro h
  have hv := congrArg (fun y => Multiplicative.toAdd
    ((NatSBIDiagram.πLimit productTower (Opposite.op 0)).hcMap 0 y).1 (1 : Fin 4)) h
  rw [product_S_projection, map_one] at hv
  change (3 : ℤ) = 0 at hv
  omega

example : PL.I 0 productOrdinaryPoint ≠ 1 := by
  intro h
  have hv := congrArg (fun y => Multiplicative.toAdd
    ((NatSBIDiagram.πLimit productTower (Opposite.op 0)).hcMap 0 y).1 (0 : Fin 4)) h
  rw [product_I_projection, map_one] at hv
  change (2 : ℤ) = 0 at hv
  omega

example : (NatSBIDiagram.mapLimitIso doubling equalizerDiagram).hom.hcMap 0
    (equalizerPoint, equalizerPoint) = productEqualizerPoint := equalizer_coefficient_point

example : (NatSBIDiagram.mapLimitIso doubling equalizerDiagram).inv.hcMap 0
    productEqualizerPoint = (equalizerPoint, equalizerPoint) := by
  let e := (NatSBIDiagram.evalHC 0).mapIso (NatSBIDiagram.mapLimitIso doubling equalizerDiagram)
  have h := ConcreteCategory.congr_hom e.hom_inv_id (equalizerPoint, equalizerPoint)
  change (NatSBIDiagram.mapLimitIso doubling equalizerDiagram).inv.hcMap 0
    ((NatSBIDiagram.mapLimitIso doubling equalizerDiagram).hom.hcMap 0
      (equalizerPoint, equalizerPoint)) = (equalizerPoint, equalizerPoint) at h
  rw [equalizer_coefficient_point] at h
  exact h

example (n : ℕ) : Multiplicative.toAdd
    ((NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).hMap 1
      (shiftedPL.B 0 (weakCoefficientIso.hom.hcMap 0 (shiftedPoint, shiftedPoint)))).1 2 =
      (5 : ℤ) := by
  rw [weak_coefficient_point, shifted_B_projection]
  rfl

example (n : ℕ) : Multiplicative.toAdd
    ((NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).hcMap 0
      (shiftedPL.S 0 (weakCoefficientIso.hom.hcMap 2
        (shiftedPeriodPoint, shiftedPeriodPoint)))).1 1 = (3 : ℤ) := by
  rw [weak_coefficient_period_point, shifted_S_projection]
  rfl

example (n : ℕ) : Multiplicative.toAdd
    ((NatSBIDiagram.πLimit (shift ⋙ productTower) (Opposite.op n)).hcMap 0
      (shiftedPL.I 0 (weakCoefficientIso.hom.hMap 0
        (shiftedOrdinaryPoint, shiftedOrdinaryPoint)))).1 0 = (2 : ℤ) := by
  rw [weak_coefficient_ordinary_point, shifted_I_projection]
  rfl

end SBILimitTransportValueTests
