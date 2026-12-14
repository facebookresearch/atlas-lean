/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Homotopy.KernelMap
public import MathlibExt.Algebra.Homology.Homotopy.KernelMapFunctor
public import MathlibExt.Algebra.Homology.HomComplexKernelLift
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero kernel inside an identity-differential complex

Over `ZMod 6`, the complex has the regular module in degrees zero and one,
with identity differential. Its contraction restricts through the actual
kernel of multiplication by two. The original kernel element three is
nonzero, and the restricted differential and homotopy retain it.

Multiplication by three induces the identity on this kernel, although its
ambient complex map is not monic. Multiplication by two induces zero on the
same nonzero kernel. These controls use the native kernel inclusions and
the constructed homotopy components; no homology class is asserted nonzero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex
open scoped ZeroObject

namespace MathlibExtTest.KernelIdentityContractionZModSix

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev M : C := ModuleCat.of R R

private def level (i : ℤ) : C := if i = 0 ∨ i = 1 then M else 0

private def differential (i : ℤ) : level i ⟶ level (i + 1) := by
  by_cases hi : i = 0
  · subst i
    exact 𝟙 M
  · exact 0

private abbrev K : CochainComplex C ℤ := CochainComplex.of level differential (by
  intro i
  by_cases hi : i = 0
  · subst i
    simp [differential]
  · simp [differential, hi])

private lemma differential_zero : K.d 0 1 = 𝟙 M := by
  simpa [differential] using CochainComplex.of_d level differential (0 : ℤ)

private lemma differential_other (i : ℤ) (hi : i ≠ 0) : K.d i (i + 1) = 0 := by
  simpa [differential, hi] using CochainComplex.of_d level differential i

private lemma level_isZero (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) : IsZero (K.X i) := by
  simpa [level, h0, h1] using isZero_zero C

private abbrev contracting : HomComplex.Cochain K K (-1) :=
  HomComplex.Cochain.single (p := 1) (q := 0) (𝟙 M) (-1)

private lemma contracting_delta : HomComplex.δ (-1) 0 contracting =
    HomComplex.Cochain.ofHom (𝟙 K) := by
  apply HomComplex.Cochain.ext
  intro i j hij
  have hj : j = i := by omega
  subst j
  by_cases h0 : i = 0
  · subst i
    rw [HomComplex.δ_v (-1) 0 (by decide) contracting 0 0 rfl (-1) 1 rfl rfl,
      differential_zero, differential_other (-1) (by decide)]
    simp [contracting, HomComplex.Cochain.single]
  · by_cases h1 : i = 1
    · subst i
      rw [HomComplex.δ_v (-1) 0 (by decide) contracting 1 1 rfl 0 2 rfl rfl,
        differential_zero, differential_other 1 (by decide)]
      simp [contracting, HomComplex.Cochain.single]
    · exact (level_isZero i h0 h1).eq_of_src _ _

private def contraction : Homotopy (𝟙 K) (0 : K ⟶ K) :=
  (HomComplex.equivHomotopy (𝟙 K) (0 : K ⟶ K)).symm
    ⟨contracting, by simp only [contracting_delta, HomComplex.Cochain.ofHom_zero, add_zero]⟩

private lemma contraction_component : contraction.hom 1 0 = 𝟙 M := by
  change (if h : (1 : ℤ) + (-1) = 0 then contracting.v 1 0 h else 0) = 𝟙 M
  simp [contracting, HomComplex.Cochain.single]

private abbrev coefficient (r : R) : K ⟶ K := r • 𝟙 K
private abbrev a : K ⟶ K := coefficient 2
private abbrev Q := kernel a
private abbrev inclusion : Q ⟶ K := kernel.ι a

private lemma compatibility (i j : ℤ) :
    contraction.hom i j ≫ a.f j = a.f i ≫ contraction.hom i j := by
  simp [a, coefficient]

private def restricted := Homotopy.kernelMapHomotopyOfCompatible a a
  (by simp) (by simp) contraction contraction compatibility

private def restrictedContraction : Homotopy (𝟙 Q) (0 : Q ⟶ Q) := by
  simpa only [kernel.map_id, kernel.map_zero] using restricted

private lemma restricted_component_inclusion :
    restricted.hom 1 0 ≫ inclusion.f 0 = inclusion.f 1 ≫ contraction.hom 1 0 := by
  dsimp only [restricted, Homotopy.kernelMapHomotopyOfCompatible]
  exact Homotopy.kernelMapHomotopy_ι a a _ _ contraction _ 1 0

private lemma raw_annihilation (i : ℤ) :
    ((3 : R) • 𝟙 (K.X i)) ≫ a.f i = 0 := by
  change ((3 : R) • 𝟙 (K.X i)) ≫ ((2 : R) • 𝟙 (K.X i)) = 0
  have h : (3 : R) * 2 = 0 := by norm_num
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, h,
    zero_smul]

private def originalKernelClass (i : ℤ) : K.X i ⟶ Q.X i :=
  kernel.lift ((HomologicalComplex.eval C (.up ℤ) i).map a)
      ((3 : R) • 𝟙 (K.X i)) (raw_annihilation i) ≫
    (PreservesKernel.iso (HomologicalComplex.eval C (.up ℤ) i) a).inv

private lemma originalKernelClass_inclusion (i : ℤ) :
    originalKernelClass i ≫ inclusion.f i = (3 : R) • 𝟙 (K.X i) := by
  change originalKernelClass i ≫ (HomologicalComplex.eval C (.up ℤ) i).map
    (kernel.ι a) = _
  unfold originalKernelClass
  rw [Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

private lemma originalKernelClass_zero_ne_zero : originalKernelClass 0 ≠ 0 := by
  intro h
  have e := originalKernelClass_inclusion 0
  rw [h, zero_comp] at e
  have v := congrArg (fun f => f.hom (1 : R)) e
  norm_num at v

private lemma original_differential :
    originalKernelClass 0 ≫ Q.d 0 1 = originalKernelClass 1 := by
  apply (cancel_mono (inclusion.f 1)).mp
  rw [Category.assoc, ← inclusion.comm 0 1, ← Category.assoc,
    originalKernelClass_inclusion, differential_zero, Category.comp_id,
    originalKernelClass_inclusion]

private lemma original_homotopy :
    originalKernelClass 1 ≫ restricted.hom 1 0 = originalKernelClass 0 := by
  apply (cancel_mono (inclusion.f 0)).mp
  rw [Category.assoc, restricted_component_inclusion, contraction_component,
    Category.comp_id, originalKernelClass_inclusion, originalKernelClass_inclusion]

private lemma originalKernelClass_one_ne_zero : originalKernelClass 1 ≠ 0 := by
  intro h
  have e := original_homotopy
  rw [h, zero_comp] at e
  exact originalKernelClass_zero_ne_zero e.symm

private lemma coefficient_square (r : R) : a ≫ coefficient r = coefficient r ≫ a := by
  simp [a, coefficient, smul_smul, mul_comm]

private abbrev kernelCoefficient (r : R) : Q ⟶ Q :=
  kernel.map a a (coefficient r) (coefficient r) (coefficient_square r)

private lemma kernelCoefficient_inclusion (r : R) :
    kernelCoefficient r ≫ inclusion = inclusion ≫ coefficient r :=
  kernel.lift_ι _ _ _

private lemma two_kernel_identity_zero : (2 : R) • 𝟙 Q = 0 := by
  apply (cancel_mono inclusion).mp
  calc
    ((2 : R) • 𝟙 Q) ≫ inclusion = inclusion ≫ a := by simp [a, coefficient]
    _ = 0 := kernel.condition a
    _ = 0 ≫ inclusion := (zero_comp _).symm

private lemma three_kernel_identity : (3 : R) • 𝟙 Q = 𝟙 Q := by
  have h : (3 : R) = (2 : R) + 1 := by norm_num
  rw [h, add_smul, two_kernel_identity_zero, one_smul, zero_add]

private lemma kernelCoefficient_three : kernelCoefficient 3 = 𝟙 Q := by
  have h : kernelCoefficient 3 = (3 : R) • 𝟙 Q := by
    apply (cancel_mono inclusion).mp
    simpa [coefficient] using kernelCoefficient_inclusion (3 : R)
  exact h.trans three_kernel_identity

private lemma kernelCoefficient_two : kernelCoefficient 2 = 0 := by
  apply (cancel_mono inclusion).mp
  rw [kernelCoefficient_inclusion]
  exact (kernel.condition a).trans (zero_comp _).symm

private lemma ambient_three_not_mono : ¬ Mono (coefficient 3) := by
  intro h
  letI : Mono (coefficient 3) := h
  have hinj := (ModuleCat.mono_iff_injective ((coefficient 3).f 0)).mp inferInstance
  have he : ((coefficient 3).f 0).hom (2 : R) = ((coefficient 3).f 0).hom 0 := by
    change (3 : R) * 2 = (3 : R) * 0
    norm_num
  have hz := hinj he
  norm_num at hz

example : (2 : R) ≠ 0 ∧ (3 : R) ≠ 0 ∧ (2 : R) * 3 = 0 := by norm_num

example : K.d 0 1 = 𝟙 M := differential_zero

example : Homotopy (𝟙 Q) (0 : Q ⟶ Q) := restrictedContraction

example : (inclusion.f 0).hom ((originalKernelClass 0).hom (1 : R)) = 3 := by
  have h := congrArg (fun f => f.hom (1 : R)) (originalKernelClass_inclusion 0)
  simpa only [ModuleCat.hom_smul, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, mul_one] using h

example : (originalKernelClass 0).hom (1 : R) ≠ 0 := by
  intro h
  have v := congrArg (fun f => f.hom (1 : R)) (originalKernelClass_inclusion 0)
  change (inclusion.f 0).hom ((originalKernelClass 0).hom (1 : R)) = (3 : R) at v
  rw [h, map_zero] at v
  norm_num at v

example : originalKernelClass 0 ≠ 0 := originalKernelClass_zero_ne_zero

example : originalKernelClass 0 ≫ Q.d 0 1 = originalKernelClass 1 :=
  original_differential

example : Q.d 0 1 ≠ 0 := by
  intro h
  have e := original_differential
  rw [h, comp_zero] at e
  exact originalKernelClass_one_ne_zero e.symm

example : originalKernelClass 1 ≫ restricted.hom 1 0 = originalKernelClass 0 :=
  original_homotopy

example : restricted.hom 1 0 ≠ 0 := by
  intro h
  have e := original_homotopy
  rw [h, comp_zero] at e
  exact originalKernelClass_zero_ne_zero e.symm

example : kernelCoefficient 3 = 𝟙 Q := kernelCoefficient_three

example : IsIso (kernelCoefficient 3) := by rw [kernelCoefficient_three]; infer_instance

example : originalKernelClass 0 ≫ (kernelCoefficient 3).f 0 = originalKernelClass 0 := by
  rw [kernelCoefficient_three, HomologicalComplex.id_f, Category.comp_id]

example : ¬ Mono (coefficient 3) := ambient_three_not_mono

example : ¬ IsIso (coefficient 3) := fun h => ambient_three_not_mono (by
  letI := h
  infer_instance)

example : kernelCoefficient 2 = 0 := kernelCoefficient_two

example : originalKernelClass 0 ≫ (kernelCoefficient 2).f 0 = 0 := by
  rw [kernelCoefficient_two, HomologicalComplex.zero_f, comp_zero]

example : ¬ Mono (kernelCoefficient 2) := by
  intro h
  letI : Mono (kernelCoefficient 2) := h
  have he : originalKernelClass 0 ≫ (kernelCoefficient 2).f 0 =
      (0 : K.X 0 ⟶ Q.X 0) ≫ (kernelCoefficient 2).f 0 := by
    simp only [kernelCoefficient_two, HomologicalComplex.zero_f, comp_zero]
  exact originalKernelClass_zero_ne_zero
    ((cancel_mono ((kernelCoefficient 2).f 0)).mp he)

/-!
## The same witness after a specified functor on complexes

The native constant functor into two-index diagrams preserves limits. Its
functor on complexes preserves the specified kernel diagram, as detected by
degreewise evaluation. The actual kernel comparison transports the original
witness and restricted homotopy; both evaluations retain the value three.
-/

private abbrev J := Discrete (Fin 2)
private abbrev D := J ⥤ C
private abbrev F : C ⥤ D := Functor.const J

private instance : F.Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext
    funext j
    rfl

private abbrev G := F.mapHomologicalComplex (.up ℤ)

private instance : PreservesLimitsOfShape WalkingParallelPair G :=
  HomologicalComplex.preservesLimitsOfShape_of_eval G (fun i => by
    change PreservesLimitsOfShape WalkingParallelPair
      (HomologicalComplex.eval C (.up ℤ) i ⋙ F)
    infer_instance)

private abbrev aF := G.map a
private abbrev QF := kernel aF
private abbrev inclusionF : QF ⟶ G.obj K := kernel.ι aF
private abbrev e := PreservesKernel.iso G a

private lemma original_annihilation (i j : ℤ) :
    inclusion.f i ≫ contraction.hom i j ≫ a.f j = 0 := by
  have ha : inclusion.f i ≫ a.f i = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      congrArg (fun f => f.f i) (kernel.condition a)
  rw [compatibility, ← Category.assoc, ha, zero_comp]

private def mappedRestricted := Homotopy.kernelMapHomotopy aF aF
  (by simpa only [Functor.map_comp] using congrArg G.map
    (show a ≫ (𝟙 K) = (𝟙 K) ≫ a by simp))
  (by simpa only [Functor.map_comp] using congrArg G.map
    (show a ≫ (0 : K ⟶ K) = (0 : K ⟶ K) ≫ a by simp))
  (F.mapHomotopy contraction)
  (Homotopy.kernelMapComponent_map_condition F a a contraction.hom original_annihilation)

private lemma actual_transport_square :
    e.hom.f 1 ≫ mappedRestricted.hom 1 0 =
      F.map (restricted.hom 1 0) ≫ e.hom.f 0 := by
  simpa only [mappedRestricted, restricted, Homotopy.kernelMapHomotopyOfCompatible] using
    Homotopy.kernelMapHomotopy_map F a a
      (show a ≫ (𝟙 K) = (𝟙 K) ≫ a by simp)
      (show a ≫ (0 : K ⟶ K) = (0 : K ⟶ K) ≫ a by simp)
      contraction original_annihilation 1 0

private def transportedClass (i : ℤ) : F.obj (K.X i) ⟶ QF.X i :=
  F.map (originalKernelClass i) ≫ e.hom.f i

private lemma comparison_inclusion (i : ℤ) :
    e.hom.f i ≫ inclusionF.f i = F.map (inclusion.f i) := by
  have h : e.hom ≫ inclusionF = G.map inclusion := by
    rw [PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι a G
  simpa only [HomologicalComplex.comp_f] using congrArg (fun f => f.f i) h

private lemma transportedClass_inclusion (i : ℤ) :
    transportedClass i ≫ inclusionF.f i = F.map ((3 : R) • 𝟙 (K.X i)) := by
  unfold transportedClass
  rw [Category.assoc, comparison_inclusion, ← F.map_comp, originalKernelClass_inclusion]

private lemma transported_homotopy :
    transportedClass 1 ≫ mappedRestricted.hom 1 0 = transportedClass 0 := by
  unfold transportedClass
  rw [Category.assoc, actual_transport_square, ← Category.assoc,
    ← F.map_comp, original_homotopy]

private lemma transported_differential :
    transportedClass 0 ≫ QF.d 0 1 = transportedClass 1 := by
  unfold transportedClass
  rw [Category.assoc, e.hom.comm 0 1, ← Category.assoc,
    ← F.map_comp, original_differential]

private lemma transported_read (j : J) :
    ((transportedClass 0 ≫ inclusionF.f 0).app j).hom (1 : R) = 3 := by
  have h := congrArg (fun f => (f.app j).hom (1 : R)) (transportedClass_inclusion 0)
  simpa only [Functor.const_map_app, ModuleCat.hom_smul, LinearMap.smul_apply,
    LinearMap.id_apply, smul_eq_mul, mul_one] using h

private lemma transportedClass_zero_ne_zero : transportedClass 0 ≠ 0 := by
  intro h
  have v := transported_read (Discrete.mk (0 : Fin 2))
  rw [h, zero_comp] at v
  norm_num at v

private lemma transportedClass_one_ne_zero : transportedClass 1 ≠ 0 := by
  intro h
  have v := transported_homotopy
  rw [h, zero_comp] at v
  exact transportedClass_zero_ne_zero v.symm

example : ((transportedClass 0 ≫ inclusionF.f 0).app (Discrete.mk (0 : Fin 2))).hom
    (1 : R) = 3 := transported_read _

example : ((transportedClass 0 ≫ inclusionF.f 0).app (Discrete.mk (1 : Fin 2))).hom
    (1 : R) = 3 := transported_read _

example : transportedClass 0 ≠ 0 := transportedClass_zero_ne_zero

example : transportedClass 1 ≫ mappedRestricted.hom 1 0 = transportedClass 0 :=
  transported_homotopy

example : transportedClass 0 ≫ QF.d 0 1 = transportedClass 1 :=
  transported_differential

example : QF.d 0 1 ≠ 0 := by
  intro h
  have v := transported_differential
  rw [h, comp_zero] at v
  exact transportedClass_one_ne_zero v.symm

example : mappedRestricted.hom 1 0 ≠ 0 := by
  intro h
  have v := transported_homotopy
  rw [h, comp_zero] at v
  exact transportedClass_zero_ne_zero v.symm

/-!
## The original contraction through the canonical homogeneous kernel lift

Precompose the original degree-minus-one contraction cochain with the native kernel
inclusion. Multiplication by two annihilates it. The all-degree lift retains its original
inclusion, equals the existing restricted homotopy cochain, and preserves the same raw three.
-/

private abbrev liftInput : HomComplex.Cochain Q K (-1) :=
  (HomComplex.Cochain.ofHom inclusion).comp
    (HomComplex.Cochain.ofHomotopy contraction) (zero_add (-1))

private lemma liftInput_annihilated :
    liftInput.comp (HomComplex.Cochain.ofHom a) (add_zero (-1)) = 0 := by
  apply HomComplex.Cochain.ext
  intro i j hij
  simp only [liftInput, HomComplex.Cochain.comp_zero_cochain_v,
    HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.ofHomotopy, HomComplex.Cochain.mk_v, HomComplex.Cochain.zero_v]
  simpa only [Category.assoc] using original_annihilation i j

private abbrev liftedCochain : HomComplex.Cochain Q Q (-1) :=
  HomComplex.Cochain.liftKernel a liftInput liftInput_annihilated

private lemma liftedCochain_ι :
    liftedCochain.comp (HomComplex.Cochain.ofHom inclusion) (add_zero (-1)) = liftInput :=
  HomComplex.Cochain.liftKernel_comp_ι a liftInput liftInput_annihilated

private lemma restrictedCochain_ι :
    (HomComplex.Cochain.ofHomotopy restricted).comp
      (HomComplex.Cochain.ofHom inclusion) (add_zero (-1)) = liftInput := by
  apply HomComplex.Cochain.ext
  intro i j hij
  simp only [liftInput, HomComplex.Cochain.comp_zero_cochain_v,
    HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.ofHomotopy, HomComplex.Cochain.mk_v]
  dsimp only [restricted, Homotopy.kernelMapHomotopyOfCompatible]
  exact Homotopy.kernelMapHomotopy_ι a a _ _ contraction _ i j

private lemma liftedCochain_eq_restricted :
    liftedCochain = HomComplex.Cochain.ofHomotopy restricted :=
  (HomComplex.Cochain.liftKernel_unique a liftInput liftInput_annihilated
    (HomComplex.Cochain.ofHomotopy restricted) restrictedCochain_ι).symm

private lemma liftedCochain_delta : HomComplex.δ (-1) 0 liftedCochain =
    HomComplex.Cochain.ofHom (𝟙 Q) := by
  apply HomComplex.Cochain.comp_ofHom_kernel_injective a
  rw [← HomComplex.δ_comp_ofHom, liftedCochain_ι, HomComplex.δ_ofHom_comp,
    HomComplex.δ_ofHomotopy]
  simp only [HomComplex.Cochain.ofHom_zero, sub_zero,
    HomComplex.Cochain.comp_id, HomComplex.Cochain.id_comp]

private lemma liftedCochain_class :
    originalKernelClass 1 ≫ liftedCochain.v 1 0 (by decide) = originalKernelClass 0 := by
  rw [liftedCochain_eq_restricted]
  change originalKernelClass 1 ≫ restricted.hom 1 0 = originalKernelClass 0
  exact original_homotopy

private lemma liftInput_read :
    (originalKernelClass 1 ≫ liftInput.v 1 0 (by decide)).hom (1 : R) = 3 := by
  have hm : originalKernelClass 1 ≫ liftInput.v 1 0 (by decide) =
      (3 : R) • 𝟙 (K.X 0) := by
    simp only [liftInput, HomComplex.Cochain.zero_cochain_comp_v,
      HomComplex.Cochain.ofHom_v, HomComplex.Cochain.ofHomotopy, HomComplex.Cochain.mk_v]
    rw [← Category.assoc, originalKernelClass_inclusion, contraction_component, Category.comp_id]
  have hv := congrArg (fun f : K.X 1 ⟶ K.X 0 => f.hom (1 : R)) hm
  simpa only [ModuleCat.hom_smul, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, mul_one] using hv

private lemma liftedCochain_read :
    (originalKernelClass 1 ≫ liftedCochain.v 1 0 (by decide) ≫ inclusion.f 0).hom
      (1 : R) = 3 := by
  have hm : originalKernelClass 1 ≫ liftedCochain.v 1 0 (by decide) ≫ inclusion.f 0 =
      (3 : R) • 𝟙 (K.X 0) := by
    rw [← Category.assoc, liftedCochain_class, originalKernelClass_inclusion]
  have hv := congrArg (fun f : K.X 1 ⟶ K.X 0 => f.hom (1 : R)) hm
  simpa only [ModuleCat.hom_smul, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, mul_one] using hv

example : liftedCochain.comp (HomComplex.Cochain.ofHom inclusion) (add_zero (-1)) =
    liftInput := liftedCochain_ι
example : liftedCochain = HomComplex.Cochain.ofHomotopy restricted := liftedCochain_eq_restricted
example : HomComplex.δ (-1) 0 liftedCochain = HomComplex.Cochain.ofHom (𝟙 Q) :=
  liftedCochain_delta
example : (originalKernelClass 1 ≫ liftInput.v 1 0 (by decide)).hom (1 : R) = 3 :=
  liftInput_read
example : (originalKernelClass 1 ≫ liftedCochain.v 1 0 (by decide) ≫ inclusion.f 0).hom
    (1 : R) = 3 := liftedCochain_read
example : liftedCochain.v 1 0 (by decide) ≠ 0 := by
  intro h
  have hv := liftedCochain_read
  rw [h, zero_comp, comp_zero] at hv
  norm_num at hv

end MathlibExtTest.KernelIdentityContractionZModSix
