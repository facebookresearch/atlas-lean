/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.FamilyMapLinear
public import MathlibExt.CategoryTheory.Subobject.PreservedIntersection
public import MathlibExt.CategoryTheory.Subobject.MonoInfNaturality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Tactic

/-!
# A larger coefficient universe, nonempty lifted families and a semiring scalar

The category is ModuleCat¹ Q; both coefficients and the nonempty two-element
family index live in universe1. The cycle family consists of the e1/e2 plane
and the full three-dimensional space. The boundary family consists of ker(q)
and zero, with q retaining the second and third coordinates. Its total boundary
contains ker(q), whereas the zero member does not. The surviving raw e2 class
is read as1 and its natural-number scalar2 as2. A proper mono into a fourth
coordinate preserves that same class, with no empty-family or ambient-Iso input.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject

namespace MathlibExtTest.FamilyQuotientLiftedRational

private abbrev C := ModuleCat.{1} ℚ
private abbrev Q0 : C := ModuleCat.of ℚ (ULift.{1} ℚ)
private abbrev X : C := ModuleCat.of ℚ (ULift.{1} (ℚ × ℚ × ℚ))
private abbrev Y : C := ModuleCat.of ℚ (ULift.{1} (ℚ × ℚ))
private abbrev Index := ULift.{1} (Fin 2)

private def q : X ⟶ Y := ModuleCat.ofHom
  { toFun := fun x => ULift.up (x.down.2.1, x.down.2.2)
    map_add' := by intros; apply ULift.ext; rfl
    map_smul' := by intros; apply ULift.ext; simp [RingHom.id_apply] }
private def third : X ⟶ Q0 := ModuleCat.ofHom
  { toFun := fun x => ULift.up x.down.2.2
    map_add' := by intros; apply ULift.ext; rfl
    map_smul' := by intros; apply ULift.ext; simp [RingHom.id_apply] }
private def fst : Y ⟶ Q0 := ModuleCat.ofHom
  { toFun := fun y => ULift.up y.down.1
    map_add' := by intros; apply ULift.ext; rfl
    map_smul' := by intros; apply ULift.ext; simp [RingHom.id_apply] }
private def snd : Y ⟶ Q0 := ModuleCat.ofHom
  { toFun := fun y => ULift.up y.down.2
    map_add' := by intros; apply ULift.ext; rfl
    map_smul' := by intros; apply ULift.ext; simp [RingHom.id_apply] }
private def rawE2 : Q0 ⟶ X := ModuleCat.ofHom
  { toFun := fun z => ULift.up (0, z.down, 0)
    map_add' := by intros; apply ULift.ext; simp
    map_smul' := by intros; apply ULift.ext; simp [RingHom.id_apply] }
private instance q_epi : Epi q := (ModuleCat.epi_iff_surjective q).2 (by
  intro y
  refine ⟨ULift.up (0, y.down.1, y.down.2), ?_⟩
  change q.hom _ = y
  apply ULift.ext
  rfl)
private lemma q_snd : q ≫ snd = third := by
  apply ModuleCat.hom_ext
  ext x
  rfl
private lemma rawE2_read : rawE2 ≫ q ≫ fst = 𝟙 Q0 := by
  apply ModuleCat.hom_ext
  ext z
  rfl
private lemma rawE2_third : rawE2 ≫ third = 0 := by
  apply ModuleCat.hom_ext
  ext z
  rfl

private def Zs (i : Index) : Subobject X :=
  if i.down = 0 then kernelSubobject third else ⊤
private def Bs (i : Index) : Subobject X :=
  if i.down = 0 then kernelSubobject q else ⊥
private abbrev cycles := ⨅ i, Zs i
private abbrev boundaries := ⨆ j, Bs j
private abbrev imageCycles := ⨅ i, («exists» q).obj (Zs i)
private abbrev imageBoundaries := ⨆ j, («exists» q).obj (Bs j)

private lemma kernel_plane : kernelSubobject q ≤ kernelSubobject third := by
  have h := kernelSubobject_comp_le q snd
  rw [q_snd] at h
  exact h
private lemma kernel_cycles (i : Index) : kernelSubobject q ≤ Zs i := by
  rcases i with ⟨i⟩
  fin_cases i
  · exact kernel_plane
  · exact le_top
private lemma boundary_cycles (j i : Index) : Bs j ≤ Zs i := by
  rcases j with ⟨j⟩
  fin_cases j
  · exact kernel_cycles i
  · exact bot_le
private lemma kernel_boundaries : kernelSubobject q ≤ boundaries := by
  exact le_iSup Bs (ULift.up (0 : Fin 2))
private lemma plane_cycles : kernelSubobject third ≤ cycles := by
  apply le_iInf
  intro i
  rcases i with ⟨i⟩
  fin_cases i
  · exact le_rfl
  · exact le_top

private def rawCycle : Q0 ⟶ (cycles : C) :=
  factorThruKernelSubobject third rawE2 rawE2_third ≫
    ofLE _ _ plane_cycles
private lemma rawCycle_arrow : rawCycle ≫ cycles.arrow = rawE2 := by
  rw [rawCycle, Category.assoc, ofLE_arrow, factorThruKernelSubobject_comp_arrow]
private lemma imageBoundary_zero : imageBoundaries = ⊥ := by
  apply le_antisymm
  · apply iSup_le
    intro j
    rcases j with ⟨j⟩
    fin_cases j
    · rw [Bs, if_pos rfl, exists_eq_imageSubobject, kernelSubobject_arrow_comp,
        imageSubobject_zero]
    · simp [Bs, exists_eq_imageSubobject, Subobject.bot_arrow]
  · exact bot_le

private abbrev b := ofLE boundaries cycles (sum_le_intersection Bs Zs boundary_cycles)
private abbrev bbar := ofLE imageBoundaries imageCycles
  (familyImageBoundary_le_cycle q Zs Bs boundary_cycles)
private lemma bbar_zero : bbar = 0 := by
  apply (cancel_mono imageCycles.arrow).1
  rw [ofLE_arrow, imageBoundary_zero, Subobject.bot_arrow, zero_comp]
private def reader : cokernel bbar ⟶ Q0 :=
  (cokernelIsoOfEq bbar_zero ≪≫ cokernelZeroIsoTarget).hom ≫ imageCycles.arrow ≫ fst
private lemma reader_π : cokernel.π bbar ≫ reader = imageCycles.arrow ≫ fst := by
  simp only [reader, Iso.trans_hom, Category.assoc, π_comp_cokernelIsoOfEq_hom,
    cokernelZeroIsoTarget_hom, cokernel.π_desc, Category.id_comp]
private def comparison := familyQuotientIso q Zs Bs kernel_cycles boundary_cycles kernel_boundaries
private def rawClass : Q0 ⟶ cokernel b := rawCycle ≫ cokernel.π b
private lemma decoded : rawClass ≫ comparison.hom ≫ reader = 𝟙 Q0 := by
  rw [rawClass, Category.assoc, π_comp_familyQuotientIso_hom, Category.assoc,
    reader_π, ← Category.assoc, familyCycleRestriction_arrow, ← Category.assoc,
    rawCycle_arrow, rawE2_read]

example : (reader.hom (comparison.hom.hom (rawClass.hom (ULift.up 1)))).down = (1 : ℚ) := by
  have h := congrArg (fun f : Q0 ⟶ Q0 => (f.hom (ULift.up 1)).down) decoded
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

private def scaled := familyCokernelMap ((2 : ℕ) • 𝟙 X) Bs Zs Bs Zs
  boundary_cycles boundary_cycles
  (fun j => scalar_preserves ℕ 2 (𝟙 X) (Bs j) (Bs j) (identity_preserves (Bs j)))
  (fun i => scalar_preserves ℕ 2 (𝟙 X) (Zs i) (Zs i) (identity_preserves (Zs i)))
private lemma scaled_id : scaled = (2 : ℕ) • 𝟙 (cokernel b) := by
  rw [scaled, familyCokernelMap_smul, familyCokernelMap_id]
private lemma scaled_decoded : rawClass ≫ scaled ≫ comparison.hom ≫ reader = (2 : ℕ) • 𝟙 Q0 := by
  simp only [scaled_id, Linear.comp_smul, Category.comp_id, Linear.smul_comp, decoded]

example : (reader.hom (comparison.hom.hom (scaled.hom (rawClass.hom (ULift.up 1))))).down =
    (2 : ℚ) := by
  have h := congrArg (fun f : Q0 ⟶ Q0 => (f.hom (ULift.up 1)).down) scaled_decoded
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
    LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply] using h

private abbrev P : C := ModuleCat.of ℚ ((ULift.{1} (ℚ × ℚ × ℚ)) × ULift.{1} ℚ)
private def j : X ⟶ P := ModuleCat.ofHom
  { toFun := fun x => (x, 0), map_add' := by intros; rfl
    map_smul' := by intros; simp [RingHom.id_apply] }
private instance j_mono : Mono j := (ModuleCat.mono_iff_injective j).2 (by
  intro x y h
  simpa only [j, ModuleCat.hom_ofHom] using congrArg Prod.fst h)
private def monoRaw := rawCycle ≫ (monoInfImageIso.{2, 1, 1, 2} (C := ModuleCat.{1} ℚ) j Zs).hom

example : (((monoRaw ≫ (⨅ i, (Subobject.map j).obj (Zs i)).arrow).hom (ULift.up 1)).1.down).2.1 =
    (1 : ℚ) := by
  rw [monoRaw, Category.assoc, monoInfImageIso_hom_arrow.{2, 1, 1, 2}, ← Category.assoc, rawCycle_arrow]
  rfl

example : ¬ Epi j := by
  intro h
  letI := h
  let last : P ⟶ Q0 := ModuleCat.ofHom
    (LinearMap.snd ℚ (ULift.{1} (ℚ × ℚ × ℚ)) (ULift.{1} ℚ))
  have hj : j ≫ last = 0 := by
    apply ModuleCat.hom_ext
    ext x
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, j, last,
      ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.zero_apply,
      LinearMap.snd_apply] using (rfl : (0 : ULift.{1} ℚ) = 0)
  have hl : last = 0 := (cancel_epi j).1 (by rw [hj, comp_zero])
  have hv := congrArg (fun f : P ⟶ Q0 => (f.hom (0, ULift.up 1)).down) hl
  norm_num [last] at hv

private def firstUnit : Q0 ⟶ X := ModuleCat.ofHom
  { toFun := fun z => ULift.up (z.down, 0, 0), map_add' := by intros; apply ULift.ext; simp
    map_smul' := by intros; apply ULift.ext; simp [RingHom.id_apply] }
private lemma firstUnit_q : firstUnit ≫ q = 0 := by
  apply ModuleCat.hom_ext
  ext z
  rfl

example : ¬ kernelSubobject q ≤ Bs (ULift.up (1 : Fin 2)) := by
  intro h
  have hz : kernelSubobject q = ⊥ := le_antisymm (by simpa [Bs] using h) bot_le
  have hf : firstUnit = 0 := by
    rw [← factorThruKernelSubobject_comp_arrow q firstUnit firstUnit_q, hz,
      Subobject.bot_arrow, comp_zero]
  have hv := congrArg (fun f : Q0 ⟶ X => (f.hom (ULift.up 1)).down.1) hf
  norm_num [firstUnit] at hv

private abbrev F : C ⥤ AddCommGrpCat.{1} := forget₂ C AddCommGrpCat.{1}
example : (Functor.preservedIntersectionIso F (fun i => (Zs i : C))
      (fun i => (Zs i).arrow)).hom ≫
      (Subobject.arrowIntersection (fun i => F.obj (Zs i : C)) (fun i => F.map (Zs i).arrow)).arrow =
    F.map cycles.arrow := by
  simpa only [cycles, Subobject.arrowIntersection, Subobject.mk_arrow] using
    Functor.preservedIntersectionIso_base F (fun i => (Zs i : C)) (fun i => (Zs i).arrow)

end MathlibExtTest.FamilyQuotientLiftedRational
