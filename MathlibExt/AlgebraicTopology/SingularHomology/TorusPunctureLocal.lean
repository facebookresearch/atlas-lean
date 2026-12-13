/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.Local
public import Mathlib.Topology.Instances.AddCircle.Real
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.MayerVietorisExact
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegralGroups
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-! # The top absolute-to-local map of the two-torus -/
noncomputable section
open ContinuousMap Set Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology
open TopPair ZeroObject OrderedTwoSetCover
namespace TorusWedge
local notation "C₁" => UnitAddCircle
local notation "𝕋" => UnitAddCircle × UnitAddCircle
private abbrev J (j : ℤ) := singularHomologyℤTheory.obj.H j
private abbrev H (k : ℕ) :=
  (singularHomologyFunctor.{0} AddCommGrpCat.{0} k).obj (AddCommGrpCat.of ℤ)
private def arc (a : C₁) : Set C₁ := {a}ᶜ
private lemma arcContract (a : C₁) : ContractibleSpace (arc a) := by
  obtain ⟨u, _, rfl⟩ := AddCircle.eq_coe_Ico a
  let e : Ioo u (u + 1) ≃ₜ arc (u : C₁) :=
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) u).toHomeomorphSourceTarget
  have h := (convex_Ioo u (u + 1)).contractibleSpace (Set.nonempty_Ioo.mpr (by linarith))
  exact e.contractibleSpace_iff.mp h
private def minus (c : 𝕋) : Set 𝕋 := {c}ᶜ
private def left (c : 𝕋) : Set (minus c) := {z | z.val.2 ≠ c.2}
private def right (c : 𝕋) : Set (minus c) := {z | z.val.1 ≠ c.1}
private def cover (c : 𝕋) : OrderedTwoSetCover where
  X := TopCat.of (minus c)
  left := left c
  right := right c
  interior_cover := by
    have l : IsOpen (left c) :=
      isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const
    have r : IsOpen (right c) :=
      isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const
    rw [l.interior_eq, r.interior_eq]; intro z _; by_cases h : z.val.2 = c.2
    · exact Or.inr (fun e ↦ z.2 (Prod.ext e h))
    · exact Or.inl h
private def leftChart (c : 𝕋) : left c ≃ₜ C₁ × arc c.2 where
  toFun z := (z.val.val.1, ⟨z.val.val.2, z.2⟩)
  invFun z := ⟨⟨(z.1, z.2.val), fun h ↦ z.2.2 (congrArg Prod.snd h)⟩, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private def rightChart (c : 𝕋) : right c ≃ₜ C₁ × arc c.1 where
  toFun z := (z.val.val.2, ⟨z.val.val.1, z.2⟩)
  invFun z := ⟨⟨(z.2.val, z.1), fun h ↦ z.2.2 (congrArg Prod.fst h)⟩, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private def interChart (c : 𝕋) : ↥(left c ∩ right c) ≃ₜ arc c.1 × arc c.2 where
  toFun z := (⟨z.val.val.1, z.2.2⟩, ⟨z.val.val.2, z.2.1⟩)
  invFun z := ⟨⟨(z.1.val, z.2.val), fun h ↦ z.1.2 (congrArg Prod.fst h)⟩, z.2.2, z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private lemma interContract (c : 𝕋) : ContractibleSpace (interFunctor.obj (cover c)) := by
  have := arcContract c.1; have := arcContract c.2; exact (interChart c).contractibleSpace
private lemma mv (c : 𝕋) (j : ℤ) (hj : j ≠ 0) : IsIso (biprod.desc
    ((J j).map (leftToSpace.app (cover c))) ((J j).map (rightToSpace.app (cover c)))) := by
  let E := singularHomologyℤTheory.obj
  let S := E.mayerVietorisSequence j (cover c)
  have := interContract c
  have zero : S.map' 0 1 = 0 := (singularHomologyℤTheory.isZero_of_contractible j hj
    (interFunctor.obj (cover c))).eq_of_src _ _
  obtain ⟨x, ⟨K⟩⟩ := id_nullhomotopic (interFunctor.obj (cover c))
  let back := TopCat.ofHom (ContinuousMap.const (leftFunctor.obj (cover c)) x)
  let i := interToLeft.app (cover c)
  have h : (J (j - 1)).map i ≫ (J (j - 1)).map back = 𝟙 _ := by
    rw [← Functor.map_comp, ← (J (j - 1)).map_id]
    exact HomologyPretheory.absoluteMap_eq_of_homotopy E K.symm _
  have m : Mono ((J (j - 1)).map i) := mono_of_mono_fac h
  have : Mono (S.map' 3 4) := @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ _ _ m
  have ex := HomologyTheoryData.IsExact.exact_mayerVietorisSequence E j (cover c)
  exact ex.isIso_map' 0 (by decide) zero ((ex.exact 2).mono_g_iff.mp inferInstance)
private def projectionEquiv (a : C₁) : (C₁ × arc a) ≃ₕ C₁ := by
  have := arcContract a
  let z := (id_nullhomotopic (arc a)).choose
  let F := (id_nullhomotopic (arc a)).choose_spec.some
  refine {toFun := ContinuousMap.fst, invFun := (ContinuousMap.id _).prodMk (.const _ z),
          right_inv := ⟨ContinuousMap.Homotopy.refl _⟩, left_inv := ⟨?_⟩}
  refine {toFun := fun p ↦ (p.2.1, F.symm (p.1, p.2.2)), continuous_toFun := ?_,
          map_zero_left := fun p ↦ Prod.ext rfl (F.symm.apply_zero _),
          map_one_left := fun p ↦ Prod.ext rfl (F.symm.apply_one _)}
  exact (continuous_fst.comp continuous_snd).prodMk (F.symm.continuous.comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
private lemma projectionEquiv_apply (a : C₁) (p : C₁ × arc a) : projectionEquiv a p = p.1 := by
  unfold projectionEquiv; rfl
private def full (c : 𝕋) := TopCat.subspaceIncl (X := TopCat.of 𝕋) (minus c)
private def f₁ : TopCat.of 𝕋 ⟶ TopCat.of C₁ := TopCat.ofHom ContinuousMap.fst
private def f₂ : TopCat.of 𝕋 ⟶ TopCat.of C₁ := TopCat.ofHom ContinuousMap.snd
private lemma iso_fst {U : TopCat.{0}} {a : C₁} (e : U ≃ₜ C₁ × arc a) (k : ℤ)
    (f : U ⟶ TopCat.of C₁) (eq : ∀ x, f x = (e x).1) : IsIso ((J k).map f) := by
  let h := e.toHomotopyEquiv.trans (projectionEquiv a)
  have z : f = TopCat.ofHom h.toFun := by
    apply TopCat.hom_ext; ext x; exact (eq x).trans (projectionEquiv_apply ..).symm
  rw [z]; exact (HomologyPretheory.absoluteIsoOfHomotopyEquiv singularHomologyℤTheory.obj
    (X := U) (Y := TopCat.of C₁) h k).isIso_hom
private lemma cut_zero {U : TopCat.{0}} {a : C₁} (k : ℤ) (hk : k ≠ 0)
    (f : U ⟶ TopCat.of C₁) (h : ∀ x, f x ∈ arc a) : (J k).map f = 0 := by
  have := arcContract a
  let g : U ⟶ TopCat.of (arc a) := TopCat.ofHom ⟨fun x ↦ ⟨f x, h x⟩, f.hom.continuous.subtype_mk _⟩
  have eq : f = g ≫ TopCat.subspaceIncl (X := TopCat.of C₁) (arc a) := rfl
  rw [eq, Functor.map_comp]
  exact ((congrArg (· ≫ (J k).map (TopCat.subspaceIncl (X := TopCat.of C₁) (arc a)))
    ((singularHomologyℤTheory.isZero_of_contractible k hk (TopCat.of (arc a))).eq_of_tgt
    ((J k).map g) 0))).trans Limits.zero_comp
-- Read both torus coordinates on the two cylinders. The off-diagonal composites
-- factor through the cut circle, and the two diagonal maps are equivalences.
private lemma matrix {L R P T X Y : TopCat.{0}} (F : TopCat.{0} ⥤ AddCommGrpCat.{0})
    (l : L ⟶ P) (r : R ⟶ P) (i : P ⟶ T) (x : T ⟶ X) (y : T ⟶ Y)
    (a : F.map (l ≫ i ≫ y) = 0) (b : F.map (r ≫ i ≫ x) = 0) :
    biprod.desc (F.map l) (F.map r) ≫ F.map i ≫ biprod.lift (F.map x) (F.map y) =
      biprod.map (F.map (l ≫ i ≫ x)) (F.map (r ≫ i ≫ y)) := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  all_goals simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc,
    biprod.lift_fst, biprod.lift_snd, biprod.inl_map_assoc, biprod.inr_map_assoc,
    biprod.inl_fst, biprod.inr_fst, biprod.inl_snd, biprod.inr_snd, Category.comp_id,
    Limits.comp_zero, ← Functor.map_comp, a, b]
private lemma puncture_mono (c : 𝕋) : Mono ((J 1).map (full c)) := by
  let l := leftToSpace.app (cover c); let r := rightToSpace.app (cover c); let i := full c
  let d := biprod.desc ((J 1).map l) ((J 1).map r)
  let A := (J 1).map (l ≫ i ≫ f₁); let B := (J 1).map (r ≫ i ≫ f₂)
  have hA : IsIso A := iso_fst (leftChart c) _ _ (fun _ ↦ rfl)
  have hB : IsIso B := iso_fst (rightChart c) _ _ (fun _ ↦ rfl)
  have zero₁ : (J 1).map (l ≫ i ≫ f₂) = 0 := cut_zero 1 one_ne_zero _ (fun x ↦ x.2)
  have zero₂ : (J 1).map (r ≫ i ≫ f₁) = 0 := cut_zero 1 one_ne_zero _ (fun x ↦ x.2)
  let read := biprod.lift ((J 1).map f₁) ((J 1).map f₂)
  have square : d ≫ (J 1).map i ≫ read = biprod.map A B := matrix _ l r i f₁ f₂ zero₁ zero₂
  have hd : IsIso d := mv c 1 one_ne_zero
  have hm : Mono (d ≫ (J 1).map i ≫ read) := square ▸ inferInstanceAs (Mono (biprod.map A B))
  have hm' : Mono ((J 1).map i ≫ read) := by
    exact (IsIso.inv_hom_id_assoc d ((J 1).map i ≫ read)) ▸
      inferInstanceAs (Mono (inv d ≫ (d ≫ (J 1).map i ≫ read)))
  exact mono_of_mono ((J 1).map i) read
private def roundCircle : C₁ ≃ₜ TopCat.sphere.{0} 1 := by
  let L := Complex.orthonormalBasisOneI.repr
  let e : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    L.toHomeomorph.subtype (fun x ↦ by
      change x ∈ Metric.sphere (0 : ℂ) 1 ↔ L x ∈ Metric.sphere 0 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, L.norm_map])
  let unit := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  exact (unit.trans e).trans Homeomorph.ulift.symm
private lemma puncture_zero (c : 𝕋) : IsZero ((J 2).obj (TopCat.of (minus c))) := by
  let a := (singularHomologyNatToIntIso AddCommGrpCat (AddCommGrpCat.of ℤ) 2).app (TopCat.of C₁)
  let g : singularHomologyℤ 2 (TopCat.of C₁) ≅ _ :=
    (singularHomologyℤFunctor 2).mapIso
    (TopCat.isoOfHomeo roundCircle) ≪≫ singularHomologySphereIntegralIso 1 2
  have hz : IsZero ((J 2).obj (TopCat.of C₁)) :=
    (isZero_zero _).of_iso (a ≪≫ g ≪≫ eqToIso (by simp))
  let l := leftToSpace.app (cover c); let r := rightToSpace.app (cover c)
  let A := l ≫ full c ≫ f₁; let B := r ≫ full c ≫ f₂
  have hA : IsIso ((J 2).map A) := iso_fst (leftChart c) _ _ (fun _ ↦ rfl)
  have hB : IsIso ((J 2).map B) := iso_fst (rightChart c) _ _ (fun _ ↦ rfl)
  have z :=
    (biprod_isZero_iff _ _).mpr ⟨hz.of_iso (asIso ((J 2).map A)), hz.of_iso (asIso ((J 2).map B))⟩
  have h := mv c 2 (by decide)
  exact z.of_iso (asIso (biprod.desc ((J 2).map l) ((J 2).map r))).symm

private lemma mono_congr {F G : TopCat.{0} ⥤ AddCommGrpCat.{0}} (e : F ≅ G)
    {X Y : TopCat} (f : X ⟶ Y) (hf : Mono (F.map f)) : Mono (G.map f) := by
  have eq : G.map f = e.inv.app X ≫ F.map f ≫ e.hom.app Y := by
    rw [e.hom.naturality, ← Category.assoc, e.inv_hom_id_app, Category.id_comp]
  rw [eq]; infer_instance

/-- **The top homology of the two-torus maps isomorphically to local homology at every point.**
For each point of the two-torus, passage from ordinary integral second singular homology
to homology relative to the complement of that point is an isomorphism.

Source: Derived for the quotient calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 12, p. 156. -/
public theorem torus_local_two (c : 𝕋) : IsIso (singularHomologyPairQuotientMap AddCommGrpCat
    (AddCommGrpCat.of ℤ) (TopPair.ofSubset (X := TopCat.of 𝕋) ({c}ᶜ : Set 𝕋)) 2) := by
  let P := TopPair.ofSubset (X := TopCat.of 𝕋) ({c}ᶜ : Set 𝕋)
  let h := singularHomologyNatToIntIso AddCommGrpCat (AddCommGrpCat.of ℤ) 2
  have z : IsZero ((H 2).obj P.snd) := (puncture_zero c).of_iso (h.app P.snd).symm
  have m : Mono ((H 1).map P.map) := mono_congr
    (singularHomologyNatToIntIso AddCommGrpCat (AddCommGrpCat.of ℤ) 1) P.map (puncture_mono c)
  let seq := singularPairShortComplex_shortExact AddCommGrpCat (AddCommGrpCat.of ℤ) P
  let f := singularHomologyPairQuotientMap AddCommGrpCat (AddCommGrpCat.of ℤ) P 2
  have : Mono f := (seq.homology_exact₂ 2).mono_g (z.eq_of_src _ _)
  have zero := (seq.homology_exact₁ 2 1 rfl).mono_g_iff.mp m
  have : Epi f := (seq.homology_exact₃ 2 1 rfl).epi_f zero
  exact isIso_of_mono_of_epi f

end TorusWedge
end
