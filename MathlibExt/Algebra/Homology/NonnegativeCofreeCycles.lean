/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.NonnegativeCofree
public import Mathlib.CategoryTheory.Adjunction.Limits
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.Abel
public meta import Mathlib.Tactic.Ring
public meta import Lean.Elab.Tactic.Omega

/-!
# Cycles in a cofree injective resolution

The degree-zero cycles functor is right adjoint to the degree-zero single
complex. On the cofree complex its cycles are the first coordinate.
Applying it to the functorial cofree resolution gives the original complex,
with the degreewise comparison sign `(-1)^(r*(r+1)/2)`. The right-derived
cycles functors are therefore the ordinary cohomology objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace CochainComplex.Cofree

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual degree-zero cycles functor. -/
def cyclesZeroFunctor : CochainComplex C ℕ ⥤ C :=
  HomologicalComplex.cyclesFunctor C (ComplexShape.up ℕ) 0

@[simp] theorem cyclesZeroFunctor_obj (X : CochainComplex C ℕ) :
    (cyclesZeroFunctor (C := C)).obj X = X.cycles 0 := rfl

@[simp] theorem cyclesZeroFunctor_map {X Y : CochainComplex C ℕ} (f : X ⟶ Y) :
    (cyclesZeroFunctor (C := C)).map f = cyclesMap f 0 := rfl

instance cyclesZeroFunctor_additive : (cyclesZeroFunctor (C := C)).Additive where
  map_add {X Y} f g := by
    change cyclesMap (f + g) 0 = cyclesMap f 0 + cyclesMap g 0
    apply (cancel_mono (Y.iCycles 0)).1
    simp [Preadditive.add_comp, Preadditive.comp_add]

/-- The single-complex Hom equivalence is expressed through the actual cycle kernel. -/
def singleCyclesHomEquiv (V : C) (X : CochainComplex C ℕ) :
    ((CochainComplex.single₀ C).obj V ⟶ X) ≃ (V ⟶ X.cycles 0) where
  toFun f := X.liftCycles (i := 0) (f.f 0) 1 (by simp) (by
    simpa only [HomologicalComplex.single_obj_d, zero_comp] using f.comm 0 1)
  invFun g := (CochainComplex.fromSingle₀Equiv X V).symm
    ⟨g ≫ X.iCycles 0, by simp⟩
  left_inv f := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero,
      HomologicalComplex.liftCycles_i]
  right_inv g := by
    apply (cancel_mono (X.iCycles 0)).1
    simp only [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero,
      HomologicalComplex.liftCycles_i]

/-- Degree-zero cycles are the right adjoint of the degree-zero single functor. -/
def cyclesZeroAdjunction : CochainComplex.single₀ C ⊣ cyclesZeroFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := singleCyclesHomEquiv
      homEquiv_naturality_left_symm := by
        intro V W X f g
        apply HomologicalComplex.from_single_hom_ext
        simp [singleCyclesHomEquiv, Category.assoc]
      homEquiv_naturality_right := by
        intro V X Y f g
        apply (cancel_mono (Y.iCycles 0)).1
        simp [singleCyclesHomEquiv, cyclesZeroFunctor, Category.assoc] }

instance cyclesZeroFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (cyclesZeroFunctor (C := C)) := by
  letI : PreservesLimitsOfSize.{0, 0} (cyclesZeroFunctor (C := C)) :=
    (cyclesZeroAdjunction (C := C)).rightAdjoint_preservesLimits
  exact PreservesLimitsOfSize.preservesFiniteLimits _

theorem cofree_iCycles_snd (X : CochainComplex C ℕ) :
    (obj X).iCycles 0 ≫ biprod.snd = 0 := by
  have h : (obj X).iCycles 0 ≫ (obj X).d 0 1 = 0 := by simp
  have h' := congrArg (fun a => a ≫ biprod.fst) h
  simpa only [obj_d, Category.assoc, biprod.inl_fst, Category.comp_id, zero_comp] using h'

def cyclesZeroIsoInv (X : CochainComplex C ℕ) : X.X 0 ⟶ (obj X).cycles 0 :=
  (obj X).liftCycles (i := 0) (biprod.lift (𝟙 _) 0) 1 (by simp) (by simp [obj_d])

@[reassoc (attr := simp)]
theorem cyclesZeroIsoInv_iCycles (X : CochainComplex C ℕ) :
    cyclesZeroIsoInv X ≫ (obj X).iCycles 0 = biprod.lift (𝟙 _) 0 :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

/-- The cycle kernel of the cofree differential is its first coordinate. -/
def cyclesZeroIso (X : CochainComplex C ℕ) : (obj X).cycles 0 ≅ X.X 0 where
  hom := (obj X).iCycles 0 ≫ biprod.fst
  inv := cyclesZeroIsoInv X
  hom_inv_id := by
    apply (cancel_mono ((obj X).iCycles 0)).1
    rw [Category.assoc, Category.assoc, cyclesZeroIsoInv_iCycles, Category.id_comp]
    apply biprod.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc, cofree_iCycles_snd]
  inv_hom_id := by simp [Category.assoc]

@[reassoc]
theorem cyclesZeroIso_naturality {X Y : CochainComplex C ℕ} (f : X ⟶ Y) :
    cyclesMap (map f) 0 ≫ (cyclesZeroIso Y).hom =
      (cyclesZeroIso X).hom ≫ f.f 0 := by
  simp [cyclesZeroIso, map_f, Category.assoc]

/-- The natural first-coordinate comparison. -/
def cyclesZeroFunctorIso : functor (C := C) ⋙ cyclesZeroFunctor ≅
    HomologicalComplex.eval C (ComplexShape.up ℕ) 0 :=
  NatIso.ofComponents cyclesZeroIso (fun f => cyclesZeroIso_naturality f)

theorem cofree_iCycles_pi (X : CochainComplex C ℕ) :
    (obj X).iCycles 0 ≫ (piObj X).f 0 = (cyclesZeroIso X).hom ≫ (-X.d 0 1) := by
  calc
    _ = (obj X).iCycles 0 ≫
        (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ (piObj X).f 0 := by
      rw [biprod.total, Category.comp_id]
    _ = _ := by
      simp [piObj_f, cyclesZeroIso, Category.assoc, Preadditive.comp_add,
        Preadditive.add_comp, cofree_iCycles_snd]

/-- On cycles, the resolution differential is the negative original differential. -/
@[reassoc]
theorem cyclesZero_step_differential (X : CochainComplex C ℕ) :
    cyclesMap (piObj X ≫ etaObj (sigmaObj X)) 0 ≫ (cyclesZeroIso (sigmaObj X)).hom =
      (cyclesZeroIso X).hom ≫ (-X.d 0 1) := by
  simpa only [cyclesZeroIso, Category.assoc, cyclesMap_i_assoc,
    HomologicalComplex.comp_f, etaObj_f, biprod.lift_fst, Category.comp_id]
    using cofree_iCycles_pi X

def sign (n : ℕ) : ℤ := (-1 : ℤ) ^ n

@[simp] theorem sign_zero : sign 0 = 1 := rfl
theorem sign_succ (n : ℕ) : sign (n + 1) = -sign n := by simp [sign, pow_succ]

theorem sign_mul_self (n : ℕ) : sign n * sign n = 1 := by
  rw [sign, sign, ← mul_pow]
  simp

/-- The involutive scalar sign as an endomorphism isomorphism. -/
def signIso (V : C) (n : ℕ) : V ≅ V where
  hom := sign n • 𝟙 V
  inv := sign n • 𝟙 V
  hom_inv_id := by
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      smul_smul, sign_mul_self, one_smul]
  inv_hom_id := by
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      smul_smul, sign_mul_self, one_smul]

def triangular (r : ℕ) : ℕ := r * (r + 1) / 2

theorem triangular_succ (r : ℕ) : triangular (r + 1) = triangular r + (r + 1) := by
  dsimp only [triangular]
  have h : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [h]
  omega

def comparisonSign (r : ℕ) : ℤ := sign (triangular r)

theorem comparisonSign_succ (r : ℕ) :
    comparisonSign (r + 1) = comparisonSign r * sign (r + 1) := by
  rw [comparisonSign, triangular_succ]
  exact pow_add _ _ _

theorem comparisonSign_succ_cancel (r : ℕ) :
    sign (r + 1) * comparisonSign (r + 1) = comparisonSign r := by
  rw [comparisonSign_succ]
  calc
    _ = comparisonSign r * (sign (r + 1) * sign (r + 1)) := by ring
    _ = _ := by rw [sign_mul_self, mul_one]

section InjectiveCoefficients

variable [∀ V : C, Injective V]

abbrev model : CategoryTheory.FunctorialInjectiveStep (CochainComplex C ℕ) := stepModel

/-- The iterated signed tail retains the literal original coefficient. -/
def syzygyObjEq (X : CochainComplex C ℕ) : ∀ (r n : ℕ),
    (((model (C := C)).syzygyFunctor r).obj X).X n = X.X (r + n)
  | 0, n => by simp only [CategoryTheory.FunctorialInjectiveStep.syzygyFunctor,
      Functor.id_obj, Nat.zero_add]
  | r + 1, n => by
      change (((model (C := C)).syzygyFunctor r).obj X).X (n + 1) = X.X ((r + 1) + n)
      rw [syzygyObjEq X r (n + 1)]
      congr 1
      omega

def syzygyXIso (X : CochainComplex C ℕ) (r n : ℕ) :
    (((model (C := C)).syzygyFunctor r).obj X).X n ≅ X.X (r + n) :=
  eqToIso (syzygyObjEq X r n)

theorem syzygyXIso_succ (X : CochainComplex C ℕ) (r n : ℕ) :
    syzygyXIso X (r + 1) n = syzygyXIso X r (n + 1) ≪≫
      eqToIso (congrArg X.X (show r + (n + 1) = (r + 1) + n by omega)) := by
  apply Iso.ext
  simp only [syzygyXIso, Iso.trans_hom, eqToIso.hom, eqToHom_trans]

theorem syzygyXIso_succ_zero (X : CochainComplex C ℕ) (r : ℕ) :
    syzygyXIso X (r + 1) 0 = syzygyXIso X r 1 := by
  apply Iso.ext
  rfl

@[reassoc]
theorem syzygyXIso_naturality {X Y : CochainComplex C ℕ} (f : X ⟶ Y) (r n : ℕ) :
    (((model (C := C)).syzygyFunctor r).map f).f n ≫ (syzygyXIso Y r n).hom =
      (syzygyXIso X r n).hom ≫ f.f (r + n) := by
  induction r generalizing n with
  | zero => simp [syzygyXIso, syzygyObjEq]
  | succ r ih =>
      simpa only [syzygyXIso_succ, Iso.trans_hom, Category.assoc,
        CategoryTheory.FunctorialInjectiveStep.syzygyFunctor_succ, Functor.comp_map,
        sigmaMap_f, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
        eqToIso_refl, Iso.refl_hom, Category.comp_id] using ih (n + 1)

/-- Iteration of the cokernel tail multiplies the original differential by `(-1)^r`. -/
@[reassoc]
theorem syzygyXIso_d (X : CochainComplex C ℕ) (r n : ℕ) :
    (((model (C := C)).syzygyFunctor r).obj X).d n (n + 1) ≫
        (syzygyXIso X r (n + 1)).hom =
      (syzygyXIso X r n).hom ≫ (sign r • X.d (r + n) (r + (n + 1))) := by
  induction r generalizing n with
  | zero => simp [syzygyXIso, syzygyObjEq]
  | succ r ih =>
      have h := congrArg Neg.neg (ih (n + 1))
      simpa only [syzygyXIso_succ, Iso.trans_hom, Category.assoc, sigmaObj_d,
        Preadditive.neg_comp, Preadditive.comp_neg, sign_succ, neg_smul,
        Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, eqToIso_refl,
        Iso.refl_hom, Category.comp_id] using h

def resolutionCycleCoordinates (X : CochainComplex C ℕ) (r : ℕ) :
    (cyclesZeroFunctor (C := C)).obj
      (((model (C := C)).termFunctor r).obj X) ≅ X.X r :=
  cyclesZeroIso (((model (C := C)).syzygyFunctor r).obj X) ≪≫ syzygyXIso X r 0

/-- The resolution differential in the original cycle coordinates is `(-1)^(r+1)d`. -/
@[reassoc]
theorem resolutionCycleCoordinates_d (X : CochainComplex C ℕ) (r : ℕ) :
    (cyclesZeroFunctor (C := C)).map ((model (C := C)).differential X r) ≫
        (resolutionCycleCoordinates X (r + 1)).hom =
      (resolutionCycleCoordinates X r).hom ≫ (sign (r + 1) • X.d r (r + 1)) := by
  dsimp only [resolutionCycleCoordinates, Iso.trans_hom]
  rw [Category.assoc, cyclesZero_step_differential_assoc, syzygyXIso_succ_zero]
  have h := congrArg Neg.neg (syzygyXIso_d X r 0)
  have h' : -(((model (C := C)).syzygyFunctor r).obj X).d 0 1 ≫
      (syzygyXIso X r 1).hom =
    (syzygyXIso X r 0).hom ≫ (sign (r + 1) • X.d r (r + 1)) := by
    simpa only [Preadditive.neg_comp, Preadditive.comp_neg, Nat.add_zero,
      sign_succ, neg_smul] using h
  rw [Category.assoc, h', ← Category.assoc]

/-- Applying cycles₀ to the supplied resolution gives the original complex with its degree sign. -/
def mappedResolutionCyclesIso (X : CochainComplex C ℕ) :
    ((cyclesZeroFunctor (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((model (C := C)).cocomplex X) ≅ X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => resolutionCycleCoordinates X r ≪≫ signIso (X.X r) (triangular r))
    (fun r s hrs => by
      obtain rfl : s = r + 1 := by simpa only [ComplexShape.up_Rel] using hrs.symm
      change (cyclesZeroFunctor (C := C)).map ((model (C := C)).differential X r) ≫
          (resolutionCycleCoordinates X (r + 1)).hom ≫
          (signIso (X.X (r + 1)) (triangular (r + 1))).hom =
        (resolutionCycleCoordinates X r).hom ≫
          (signIso (X.X r) (triangular r)).hom ≫ X.d r (r + 1)
      rw [resolutionCycleCoordinates_d_assoc]
      change (resolutionCycleCoordinates X r).hom ≫
          (sign (r + 1) • X.d r (r + 1)) ≫ (comparisonSign (r + 1) • 𝟙 _) =
        (resolutionCycleCoordinates X r).hom ≫ (comparisonSign r • 𝟙 _) ≫ X.d r (r + 1)
      simp only [Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        Category.comp_id, Category.id_comp, smul_smul, comparisonSign_succ_cancel])

@[reassoc]
theorem mappedResolutionCyclesIso_naturality {X Y : CochainComplex C ℕ} (f : X ⟶ Y) :
    ((cyclesZeroFunctor (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).map
        ((model (C := C)).cocomplexMap f) ≫ (mappedResolutionCyclesIso Y).hom =
      (mappedResolutionCyclesIso X).hom ≫ f := by
  ext r
  change cyclesMap (map (((model (C := C)).syzygyFunctor r).map f)) 0 ≫
      (cyclesZeroIso (((model (C := C)).syzygyFunctor r).obj Y)).hom ≫
      (syzygyXIso Y r 0).hom ≫ (signIso (Y.X r) (triangular r)).hom =
    (cyclesZeroIso (((model (C := C)).syzygyFunctor r).obj X)).hom ≫
      (syzygyXIso X r 0).hom ≫ (signIso (X.X r) (triangular r)).hom ≫ f.f r
  rw [cyclesZeroIso_naturality_assoc, syzygyXIso_naturality_assoc]
  simp only [Nat.add_zero, signIso, Category.assoc, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.comp_id, Category.id_comp]

/-- The supplied cofree resolution computes the right-derived cycles functor as ordinary cohomology. -/
def rightDerivedCyclesZeroIso (X : CochainComplex C ℕ) (r : ℕ) :
    ((cyclesZeroFunctor (C := C)).rightDerived r).obj X ≅ X.homology r :=
  (injectiveResolution X).isoRightDerivedObj cyclesZeroFunctor r ≪≫
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) r).mapIso
      (mappedResolutionCyclesIso X)

@[reassoc]
theorem rightDerivedCyclesZeroIso_naturality {X Y : CochainComplex C ℕ}
    (f : X ⟶ Y) (r : ℕ) :
    ((cyclesZeroFunctor (C := C)).rightDerived r).map f ≫ (rightDerivedCyclesZeroIso Y r).hom =
      (rightDerivedCyclesZeroIso X r).hom ≫ homologyMap f r := by
  have h := InjectiveResolution.isoRightDerivedObj_hom_naturality f
    (injectiveResolution X) (injectiveResolution Y)
    ((model (C := C)).cocomplexMap f) (by
      simpa only [CochainComplex.single₀_map_f_zero] using
        ((model (C := C)).injectiveResolutionHom f).ι_f_zero_comp_hom_f_zero)
    cyclesZeroFunctor r
  change ((cyclesZeroFunctor (C := C)).rightDerived r).map f ≫
      ((injectiveResolution Y).isoRightDerivedObj cyclesZeroFunctor r).hom =
    ((injectiveResolution X).isoRightDerivedObj cyclesZeroFunctor r).hom ≫
      homologyMap
        (((cyclesZeroFunctor (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((model (C := C)).cocomplexMap f)) r at h
  dsimp only [rightDerivedCyclesZeroIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, h, Category.assoc, ← HomologicalComplex.homologyMap_comp,
    mappedResolutionCyclesIso_naturality, HomologicalComplex.homologyMap_comp,
    Category.assoc]

end InjectiveCoefficients
end CochainComplex.Cofree
