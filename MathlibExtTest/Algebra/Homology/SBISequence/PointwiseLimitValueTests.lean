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

public import MathlibExt.Algebra.Homology.SBISequence.Pointwise
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Algebra.Group.TypeTags.Basic
public meta import Lean.Elab.Tactic.Omega
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.Ring

/-!
# Actual pointwise limits in the nonpreadditive group category

The inverse tower has four integer coordinates. Its transition maps fix the
first three and multiply the fourth by2. These maps are genuinely nonsurjective.
A compatible cone with values(2,3,5,0) is formed before either limit comparison.
The I, S and B maps are coordinate projections, so they retain2,3,5 exactly once.

Native group limits, the joint term comparison and creation, a nontrivial
equalizer and a finite nonconstant colimit are tested on actual universal legs.
No preadditive or abelian structure, output limit isomorphism or inverse-limit
exactness is assumed.
-/

noncomputable section

open CategoryTheory Limits

namespace PointwiseSBILimitValueTests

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

private abbrev joint := tower ⋙ NatSBIDiagram.termsFunctor
private abbrev jointCone := NatSBIDiagram.termsFunctor.mapCone seedCone
private def jointPoint : (Limits.limit joint).obj ⟨(true, 0)⟩ :=
  (Limits.limit.lift joint jointCone).app ⟨(true, 0)⟩ vector

private theorem joint_point_projection (n : ℕ) :
    (Limits.limit.π joint (Opposite.op n)).app ⟨(true, 0)⟩ jointPoint = pad vector := by
  have h := congrArg (fun f => f.app ⟨(true, 0)⟩)
    (limit.lift_π jointCone (Opposite.op n))
  exact ConcreteCategory.congr_hom h vector

private theorem joint_comparison_point :
    (NatSBIDiagram.jointLimitIso tower).hom.app ⟨(true, 0)⟩ point = jointPoint := by
  have h := congrArg (fun f => f.app ⟨(true, 0)⟩)
    (NatSBIDiagram.joint_limit_iso_lift seedCone)
  exact ConcreteCategory.congr_hom h vector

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

private abbrev FJ := Fin 2
private abbrev finalObject : FJ := 1
private abbrev finalTerminal : IsTerminal finalObject := isTerminalTop
private instance : HasColimitsOfShape FJ C where
  has_colimit K := HasColimit.mk
    ⟨coconeOfDiagramTerminal finalTerminal K, colimitOfDiagramTerminal finalTerminal K⟩
private abbrev finiteFamily : FJ ⥤ NatSBIDiagram (A := C) := ComposableArrows.mk₁ seed
private abbrev CL := NatSBIDiagram.colimitDiagram finiteFamily
private abbrev finiteCocone := coconeOfDiagramTerminal finalTerminal finiteFamily
private abbrev finiteDesc := NatSBIDiagram.colimitDesc finiteCocone
private def colimitPoint : CL.HC 0 :=
  (NatSBIDiagram.ιColimit finiteFamily (0 : FJ)).hcMap 0 vector

private theorem colimit_point_value : finiteDesc.hcMap 0 colimitPoint = pad vector := by
  have h := congrArg (fun f => f.hcMap 0)
    (NatSBIDiagram.ι_colimit_desc finiteCocone (0 : FJ))
  exact ConcreteCategory.congr_hom h vector

private abbrev jointFinite := finiteFamily ⋙ NatSBIDiagram.termsFunctor
private def jointColimitPoint : (Limits.colimit jointFinite).obj ⟨(true, 0)⟩ :=
  (Limits.colimit.ι jointFinite (0 : FJ)).app ⟨(true, 0)⟩ vector

private theorem joint_colimit_point :
    (NatSBIDiagram.jointColimitIso finiteFamily).hom.app ⟨(true, 0)⟩ colimitPoint =
      jointColimitPoint := by
  have h := congrArg (fun f => f.app ⟨(true, 0)⟩)
    (NatSBIDiagram.joint_colimit_iso_ι finiteFamily (0 : FJ))
  exact ConcreteCategory.congr_hom h vector

example (n : ℕ) : ∀ x : A 1, (tower.map (step n)).hcMap 0 x ≠ missingTail := by
  intro x h
  have hv := congrArg (fun y => Multiplicative.toAdd y (3 : Fin 4)) h
  change (2 ^ ((n + 1) - n) : ℤ) * Multiplicative.toAdd x (3 : Fin 4) = 1 at hv
  have he : (n + 1) - n = 1 := by omega
  rw [he, pow_one] at hv
  omega

example (n : ℕ) : (NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 0 point = pad vector :=
  point_projection n

example (n : ℕ) : Multiplicative.toAdd
    ((NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 0 point) 3 = (0 : ℤ) := by
  rw [point_projection]
  rfl

example (n : ℕ) : Multiplicative.toAdd
    ((NatSBIDiagram.πLimit tower (Opposite.op n)).hMap 1 (L.B 0 point)) 2 = (5 : ℤ) := by
  rw [B_projection]
  rfl

example (n : ℕ) : Multiplicative.toAdd
    ((NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 0 (L.S 0 periodPoint)) 1 = (3 : ℤ) := by
  rw [S_projection]
  rfl

example (n : ℕ) : Multiplicative.toAdd
    ((NatSBIDiagram.πLimit tower (Opposite.op n)).hcMap 0 (L.I 0 ordinaryPoint)) 0 = (2 : ℤ) := by
  rw [I_projection]
  rfl

example : L.B 0 point ≠ 1 := by
  intro h
  have hv := congrArg (fun y => Multiplicative.toAdd
    ((NatSBIDiagram.πLimit tower (Opposite.op 0)).hMap 1 y) (2 : Fin 4)) h
  rw [B_projection, map_one] at hv
  change (5 : ℤ) = 0 at hv
  omega

example : L.S 0 periodPoint ≠ 1 := by
  intro h
  have hv := congrArg (fun y => Multiplicative.toAdd
    ((NatSBIDiagram.πLimit tower (Opposite.op 0)).hcMap 0 y) (1 : Fin 4)) h
  rw [S_projection, map_one] at hv
  change (3 : ℤ) = 0 at hv
  omega

example : L.I 0 ordinaryPoint ≠ 1 := by
  intro h
  have hv := congrArg (fun y => Multiplicative.toAdd
    ((NatSBIDiagram.πLimit tower (Opposite.op 0)).hcMap 0 y) (0 : Fin 4)) h
  rw [I_projection, map_one] at hv
  change (2 : ℤ) = 0 at hv
  omega

example : L.S 0 ≫ L.B 0 = 0 := L.S_comp_B 0
example : L.B 0 ≫ L.I 1 = 0 := L.B_comp_I 0
example : L.I 2 ≫ L.S 0 = 0 := L.I_comp_S 0

example : CreatesLimitsOfShape J (NatSBIDiagram.termsFunctor (C := C)) := inferInstance

example (n : ℕ) : Multiplicative.toAdd
    ((Limits.limit.π joint (Opposite.op n)).app ⟨(true, 0)⟩ jointPoint) 0 = (2 : ℤ) := by
  rw [joint_point_projection]
  rfl

example : (NatSBIDiagram.jointLimitIso tower).hom.app ⟨(true, 0)⟩ point = jointPoint :=
  joint_comparison_point

example : (NatSBIDiagram.jointLimitIso tower).inv.app ⟨(true, 0)⟩ jointPoint = point := by
  have h := congrArg (fun f => f.app ⟨(true, 0)⟩) (NatSBIDiagram.jointLimitIso tower).hom_inv_id
  have hv := ConcreteCategory.congr_hom h point
  change (NatSBIDiagram.jointLimitIso tower).inv.app ⟨(true, 0)⟩
    ((NatSBIDiagram.jointLimitIso tower).hom.app ⟨(true, 0)⟩ point) = point at hv
  rw [joint_comparison_point] at hv
  exact hv

example : Multiplicative.toAdd
    ((NatSBIDiagram.πLimit equalizerDiagram WalkingParallelPair.zero).hcMap 0 equalizerPoint)
      1 = (3 : ℤ) := by rw [equalizer_projection]; rfl

example : CreatesLimitsOfShape E (NatSBIDiagram.termsFunctor (C := C)) := inferInstance

example : finiteDesc.hcMap 0 colimitPoint = pad vector := colimit_point_value

example : Multiplicative.toAdd (finiteDesc.hcMap 0 colimitPoint) 2 = (5 : ℤ) := by
  rw [colimit_point_value]
  rfl

example : CreatesColimitsOfShape FJ (NatSBIDiagram.termsFunctor (C := C)) := inferInstance

example : (NatSBIDiagram.jointColimitIso finiteFamily).hom.app ⟨(true, 0)⟩ colimitPoint =
    jointColimitPoint := joint_colimit_point

example : (NatSBIDiagram.jointColimitIso finiteFamily).inv.app ⟨(true, 0)⟩ jointColimitPoint =
    colimitPoint := by
  have h := congrArg (fun f => f.app ⟨(true, 0)⟩)
    (NatSBIDiagram.jointColimitIso finiteFamily).hom_inv_id
  have hv := ConcreteCategory.congr_hom h colimitPoint
  change (NatSBIDiagram.jointColimitIso finiteFamily).inv.app ⟨(true, 0)⟩
    ((NatSBIDiagram.jointColimitIso finiteFamily).hom.app ⟨(true, 0)⟩ colimitPoint) =
    colimitPoint at hv
  rw [joint_colimit_point] at hv
  exact hv

end PointwiseSBILimitValueTests
