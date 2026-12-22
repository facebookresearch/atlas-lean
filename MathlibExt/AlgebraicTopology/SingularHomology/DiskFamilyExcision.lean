/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.DiskFamilyCollar
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.MayerVietoris
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.HomotopyInvariance
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact
import Mathlib.Tactic

/-! # Relative homology is unchanged by pushing the disk boundaries onto a new base -/

public noncomputable section
open Set Metric Topology Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.OrderedTwoSetCover
namespace DiskFamily.Glued
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
local notation "D" => closedBall (0 : V) 1
local notation "B" => ball (0 : V) 1
variable {J Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
variable (f : J → C(S, Y)) (g : J → C(S, Z))

@[expose]
def pair : TopPair := TopPair.of (TopCat.ofHom (X := TopCat.of Y) (Y := TopCat.of (Glued f))
  ⟨base, continuous_base f⟩) (base_closedEmbedding f).isEmbedding

@[expose]
def cover : OrderedTwoSetCover where
  X := TopCat.of (Glued f)
  left := {x | 1 / 2 < radius f x}
  right := range (inner f)
  interior_cover := by
    have hl : IsOpen {x | 1 / 2 < radius f x} := isOpen_lt continuous_const (radius f).continuous
    rw [hl.interior_eq, (inner_openEmbedding f).isOpen_range.interior_eq]
    rintro (y | ⟨j, z⟩) _
    · left; change 1 / 2 < radius f (base y); rw [radius_base]; norm_num
    · right; exact ⟨⟨j, z⟩, rfl⟩

@[expose]
def toCollar : pair f ⟶ spaceLeftPairFunctor.obj (cover f) :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom (baseToCollar f)) (by rfl)

variable (a : C(Y, Z)) (ha : ∀ j z, g j z = a (f j z))

def attachMap : C(Glued f, Glued g) := desc f ((⟨base, continuous_base g⟩ : C(Z, Glued g)).comp a)
  (fun j ↦ ⟨param g j, continuous_param g j⟩) (fun j z ↦ (param_boundary g j z).trans
    (congrArg base (ha j z)))

lemma attach_base (y : Y) : attachMap f g a ha (base y) = base (a y) := desc_base ..
lemma attach_param (j : J) (z : D) : attachMap f g a ha (param f j z) = param g j z :=
  desc_param ..
lemma attach_inside (j : J) (z : B) : attachMap f g a ha (inside j z) = inside j z := by
  rw [← param_inside f j z, attach_param, param_inside]
lemma attach_radius (x : Glued f) : radius g (attachMap f g a ha x) = radius f x := by
  rcases reps f x with ⟨y, rfl⟩ | ⟨j, z, rfl⟩
  · rw [attach_base, radius_base, radius_base]
  · rw [attach_param, radius_param, radius_param]

@[expose]
def pairMap : pair f ⟶ pair g := TopPair.ofHom (TopCat.ofHom (attachMap f g a ha))
  (TopCat.ofHom a) (by ext y; exact (attach_base f g a ha y).symm)

@[expose]
def coverMap : cover f ⟶ cover g where
  f := TopCat.ofHom (attachMap f g a ha)
  left_maps := fun x h ↦ lt_of_lt_of_eq (show (1 : ℝ) / 2 < radius f x from h)
    (attach_radius f g a ha x).symm
  right_maps := by rintro _ ⟨⟨j, z⟩, rfl⟩; exact ⟨⟨j, z⟩, (attach_inside f g a ha j z).symm⟩

private def openPartEquiv : (cover f).right ≃ₜ (cover g).right :=
  (inner_openEmbedding f).isEmbedding.toHomeomorph.symm.trans
    (inner_openEmbedding g).isEmbedding.toHomeomorph

private lemma openPart_read (x : (cover f).right) : (openPartEquiv f g x).val =
    attachMap f g a ha x.val := by
  obtain ⟨x, ⟨⟨j, z⟩, rfl⟩⟩ := x
  rw [show attachMap f g a ha (inner f ⟨j, z⟩) = inner g ⟨j, z⟩ from attach_inside ..]
  let e := (inner_openEmbedding f).isEmbedding.toHomeomorph
  change inner g (e.symm (e ⟨j, z⟩)) = inner g ⟨j, z⟩; rw [e.symm_apply_apply]

private lemma right_iso : IsIso (rightFunctor.map (coverMap f g a ha)) := by
  have eq : rightFunctor.map (coverMap f g a ha) = (TopCat.isoOfHomeo (openPartEquiv f g)).hom := by
    apply TopCat.ext; intro x; apply Subtype.ext; exact (openPart_read f g a ha x).symm
  rw [eq]; infer_instance

private def overlapEquiv : (interFunctor.obj (cover f)) ≃ₜ (interFunctor.obj (cover g)) := by
  let e := openPartEquiv f g
  let F (x : interFunctor.obj (cover f)) : interFunctor.obj (cover g) :=
    interFunctor.map (coverMap f g a ha) x
  have he (x : interFunctor.obj (cover f)) : (F x).val = (e ⟨x.val, x.prop.2⟩).val :=
    (openPart_read f g a ha (⟨x.val, x.prop.2⟩ : (cover f).right)).symm
  let G (z : interFunctor.obj (cover g)) : interFunctor.obj (cover f) := by
    let x := e.symm ⟨z.val, z.prop.2⟩
    have hx : attachMap f g a ha x.val = z.val := (openPart_read f g a ha x).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨z.val, z.prop.2⟩))
    refine ⟨x.val, ?_, x.prop⟩; change 1 / 2 < radius f x.val
    rw [← attach_radius f g a ha x.val, hx]; exact z.prop.1
  refine { toFun := F, invFun := G,
           continuous_toFun := (interFunctor.map (coverMap f g a ha)).hom.continuous
           continuous_invFun := ((continuous_subtype_val.comp e.symm.continuous).comp
             (continuous_subtype_val.subtype_mk fun z : interFunctor.obj (cover g) ↦
               z.prop.2)).subtype_mk _
           left_inv := ?_, right_inv := ?_ }
  · intro x; apply Subtype.ext; change (e.symm ⟨(F x).val, (F x).prop.2⟩).val = x.val
    rw [show (⟨(F x).val, (F x).prop.2⟩ : (cover g).right) = e ⟨x.val, x.prop.2⟩ from
      Subtype.ext (he x), e.symm_apply_apply]
  · intro z; apply Subtype.ext; rw [he]; exact congrArg Subtype.val (e.apply_symm_apply _)

private lemma inter_iso : IsIso (interFunctor.map (coverMap f g a ha)) := by
  have eq : interFunctor.map (coverMap f g a ha) =
      (TopCat.isoOfHomeo (overlapEquiv f g a ha)).hom := by rfl
  rw [eq]; infer_instance

variable {C : Type*} [Category C] [Abelian C] (E : TopPair.HomologyTheoryData.{0} C)
variable [E.IsExact] [E.IsHomotopyInvariant] [E.IsExcisive]

omit [E.IsExcisive] in
private lemma collar_iso (n : ℤ) : IsIso ((E.Hₚ n).map (toCollar f)) := by
  have h (i : ℤ) : IsIso ((E.H i).map (TopPair.Hom.snd (toCollar f))) := by
    change IsIso ((E.H i).map (TopCat.ofHom (baseToCollar f)))
    rw [← collarEquiv_toFun]
    exact (E.absoluteIsoOfHomotopyEquiv (X := TopCat.of Y)
       (Y := TopCat.of (collar f)) (collarEquiv f) i).isIso_hom
  have hf (i : ℤ) : IsIso ((E.H i).map (TopPair.Hom.fst (toCollar f))) := by
    change IsIso ((E.H i).map (𝟙 (TopCat.of (Glued f)))); infer_instance
  let := h n; let := h (n - 1); let := hf n; let := hf (n - 1)
  exact TopPair.HomologyTheoryData.IsExact.isIso_relativeMap_of_isIso_absoluteMaps E n _

lemma relative_attachment_iso (n : ℤ) : IsIso ((E.Hₚ n).map (pairMap f g a ha)) := by
  let F := coverMap f g a ha
  let : IsIso (rightFunctor.map F) := right_iso f g a ha
  let : IsIso (interFunctor.map F) := inter_iso f g a ha
  have hf (i : ℤ) : IsIso ((E.H i).map (TopPair.Hom.fst (rightInterPairFunctor.map F))) := by
    change IsIso ((E.H i).map (rightFunctor.map F)); infer_instance
  have hs (i : ℤ) : IsIso ((E.H i).map (TopPair.Hom.snd (rightInterPairFunctor.map F))) := by
    change IsIso ((E.H i).map (interFunctor.map F)); infer_instance
  let := hf n; let := hs n; let := hf (n - 1); let := hs (n - 1)
  have : IsIso ((E.Hₚ n).map (rightInterPairFunctor.map F)) :=
    TopPair.HomologyTheoryData.IsExact.isIso_relativeMap_of_isIso_absoluteMaps E n _
  have : IsIso ((E.Hₚ n).map (spaceLeftPairFunctor.map F)) :=
    (TopPair.HomologyTheoryData.IsExcisive.isIso_map_spaceLeftPairFunctor_map_iff E n F).mp
      inferInstance
  let := collar_iso f E n; let := collar_iso g E n
  have eq : pairMap f g a ha ≫ toCollar g = toCollar f ≫ spaceLeftPairFunctor.map F := by
    ext x
    · apply Subtype.ext; exact (attach_base f g a ha x).symm
    · rfl
  have : IsIso ((E.Hₚ n).map (pairMap f g a ha) ≫ (E.Hₚ n).map (toCollar g)) := by
    rw [← Functor.map_comp, eq, Functor.map_comp]; infer_instance
  exact IsIso.of_isIso_comp_right _ ((E.Hₚ n).map (toCollar g))

end DiskFamily.Glued
