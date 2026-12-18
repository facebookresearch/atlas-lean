/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.DegreeZeroReaders
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A nonflat coefficient and its actual injective-resolution readers

The coefficient is the actual integer module ZMod 3. It is nonflat, and
Hom(ZMod 3,-) does not carry reduction from the integers onto the identity
endomorphism. Its degree-zero model reader is nevertheless the native
left-exact reader, for every supplied injective-resolution family.

The identity and doubling maps give distinct nonzero classes in the actual
degree-zero cohomology of that supplied model. The actual coefficient
transformation induced by doubling sends the identity class to a class read
as two. These are morphism and element calculations, with no chosen-output
isomorphism hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.InjectiveResolution.Selected

namespace MathlibExtTest.NonflatZModThreeReaders

abbrev C := ModuleCat.{0} ℤ
abbrev Q : C := ModuleCat.of ℤ (ZMod 3)
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev F : C ⥤ AddCommGrpCat.{0} := preadditiveCoyoneda.obj (Opposite.op Q)

variable (P : ∀ X : C, InjectiveResolution X)

/-- **The actual doubling coefficient.**

**Hypotheses.** Q is the integer module ZMod 3. The map Q → Q is twice
the identity, and its value at the original element one is two.

Source: derived here. -/
def twice : Q ⟶ Q := (2 : ℤ) • 𝟙 Q

theorem twice_one : twice.hom (1 : ZMod 3) = 2 := by
  change (2 : ℤ) • (1 : ZMod 3) = 2
  norm_num [zsmul_eq_mul]

/-- **The actual reduction map.**

**Hypotheses.** Z is the integer module and Q is ZMod 3. The map Z → Q
sends the integer one to the original class one.

Source: derived here. -/
def reduction : Z ⟶ Q :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 3) 1)

theorem reduction_one : reduction.hom (1 : ℤ) = 1 := by
  change (1 : ℤ) • (1 : ZMod 3) = 1
  simp

/-- **The coefficient module is actually nonflat.**

**Hypotheses.** The scalar ring is the integers and the module is ZMod 3.
Multiplication by the regular integer three kills both zero and one, which
are distinct. The native flat-module regularity criterion therefore fails.

Source: derived here. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 3) := by
  intro h
  letI : Module.Flat ℤ (ZMod 3) := h
  have hr : (3 : ℤ) ∈ nonZeroDivisors ℤ := by
    simpa using (show (3 : ℤ) ≠ 0 by decide)
  have hinj := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := ZMod 3) hr
  change Function.Injective (fun x : ZMod 3 => (3 : ℤ) • x) at hinj
  have h01 : (0 : ZMod 3) = 1 := hinj (by decide)
  exact (by decide : (0 : ZMod 3) ≠ 1) h01

private theorem integerHom_one_zero (f : Q ⟶ Z) :
    f.hom (1 : ZMod 3) = 0 := by
  have hs : (3 : ℤ) • f.hom (1 : ZMod 3) = 0 := by
    rw [← f.hom.map_smul (3 : ℤ) (1 : ZMod 3)]
    norm_num [zsmul_eq_mul]
  have h : (3 : ℤ) * f.hom (1 : ZMod 3) = 0 := by
    simpa only [zsmul_eq_mul] using hs
  exact (mul_eq_zero.mp h).resolve_left (by decide)

/-- **The original Hom coefficient is not right exact on reduction.**

**Hypotheses.** Use the actual integer module Q = ZMod 3 and reduction
Z → Q above. No map Q → Z can compose with reduction to the identity of Q:
every such map sends one to zero, while the identity sends one to one.

Source: derived here. -/
theorem hom_reduction_not_surjective :
    ¬ Function.Surjective (fun f : Q ⟶ Z => f ≫ reduction) := by
  intro h
  obtain ⟨f, hf⟩ := h (𝟙 Q)
  have hz : (f ≫ reduction).hom (1 : ZMod 3) = 0 := by
    change reduction.hom (f.hom (1 : ZMod 3)) = 0
    rw [integerHom_one_zero f, map_zero]
  have h10 : (1 : ZMod 3) = 0 :=
    (congrArg (fun g : Q ⟶ Q => g.hom (1 : ZMod 3)) hf).symm.trans hz
  exact (by decide : (1 : ZMod 3) ≠ 0) h10

/-- **An actual endomorphism defines an original model class.**

**Hypotheses.** P supplies actual injective resolutions of integer modules.
For f : Q → Q, its model class belongs to H⁰(Hom(Q,P(Q))) and uses P(Q)'s
original augmentation-to-cycles and cycles-to-homology maps.

Source: derived here. -/
def modelClass (f : Q ⟶ Q) : (cohomologyModels P F 0).obj Q :=
  (unitModels P F).app Q f

/-- **The actual reader returns the original endomorphism.**

**Hypotheses.** Use the actual resolution family P and Hom(Q,-) coefficient.
The model reader sends H⁰(Hom(Q,P(Q))) to Hom(Q,Q), and evaluation is at
the original element one of Q. Left exactness comes from the Hom functor.

Source: derived here. -/
def modelRead (x : (cohomologyModels P F 0).obj Q) : Q ⟶ Q :=
  (degreeZeroModelReader P F).app Q x

def read (x : (cohomologyModels P F 0).obj Q) : ZMod 3 :=
  (modelRead P x).hom 1

theorem modelRead_modelClass (f : Q ⟶ Q) :
    modelRead P (modelClass P f) = f := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (unitModels_comp_degreeZeroModelReader P F) Q) f
  change modelRead P (modelClass P f) = f at h
  exact h

theorem read_modelClass (f : Q ⟶ Q) :
    read P (modelClass P f) = f.hom 1 := by
  rw [read, modelRead_modelClass]

private theorem read_zero : read P 0 = 0 := by
  simp [read, modelRead]

/-- **Two actual model classes are distinct and nonzero.**

**Hypotheses.** Use any supplied P above. The identity and doubling classes
have respective original readers one and two in ZMod 3, so both are nonzero
and they are unequal in the actual degree-zero cohomology object.

Source: derived here. -/
theorem identityClass_ne_zero : modelClass P (𝟙 Q) ≠ 0 := by
  intro h
  have hv := congrArg (read P) h
  rw [read_modelClass, read_zero] at hv
  exact (by decide : (1 : ZMod 3) ≠ 0) hv

theorem twiceClass_ne_zero : modelClass P twice ≠ 0 := by
  intro h
  have hv := congrArg (read P) h
  rw [read_modelClass, read_zero] at hv
  exact (by decide : (2 : ZMod 3) ≠ 0) (twice_one.symm.trans hv)

theorem twiceClass_ne_identity : modelClass P twice ≠ modelClass P (𝟙 Q) := by
  intro h
  have hv := congrArg (read P) h
  rw [read_modelClass, read_modelClass] at hv
  exact (by decide : (2 : ZMod 3) ≠ 1) (twice_one.symm.trans hv)

/-- **The actual doubling coefficient transformation.**

**Hypotheses.** The Hom coefficient is F = Hom(Q,-), and doubling Q → Q
acts by precomposition. This gives the actual additive natural transformation
F ⇒ F; no transformation of derived functors is supplied as an outcome.

Source: derived here. -/
def coefficientTwo : F ⟶ F := preadditiveCoyoneda.map twice.op

/-- **The actual derived model coefficient sends the identity reader to two.**

**Hypotheses.** Use the nonflat Q, actual P and coefficientTwo above.
The existing cohomology coefficient map of P(Q)'s mapped cocomplex takes
the identity model class to a class whose actual reader is two in ZMod 3.

Source: derived here. -/
theorem coefficientTwo_identityClass_read :
    read P ((cohomologyCoefficientMap P coefficientTwo 0).app Q
      (modelClass P (𝟙 Q))) = 2 := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (degreeZeroModelReader_coefficient P coefficientTwo) Q)
    (modelClass P (𝟙 Q))
  change modelRead P ((cohomologyCoefficientMap P coefficientTwo 0).app Q
      (modelClass P (𝟙 Q))) =
    (coefficientTwo.app Q) (modelRead P (modelClass P (𝟙 Q))) at h
  rw [modelRead_modelClass] at h
  have hc : (coefficientTwo.app Q) (𝟙 Q) = twice := by
    change twice ≫ 𝟙 Q = twice
    rw [Category.comp_id]
  calc
    _ = (modelRead P ((cohomologyCoefficientMap P coefficientTwo 0).app Q
        (modelClass P (𝟙 Q)))).hom 1 := rfl
    _ = ((coefficientTwo.app Q) (𝟙 Q)).hom 1 :=
      congrArg (fun f : Q ⟶ Q => f.hom 1) h
    _ = 2 := by rw [hc]; exact twice_one

/-- **The actual degree-zero coefficient action is not the identity.**

**Hypotheses.** Use the supplied P and coefficientTwo above. Evaluating
its action on the identity model class gives two, while the original class
reads one. This distinguishes the actual model morphism from the identity.

Source: derived here. -/
theorem coefficientTwo_modelMap_ne_identity :
    (cohomologyCoefficientMap P coefficientTwo 0).app Q ≠
      𝟙 ((cohomologyModels P F 0).obj Q) := by
  intro h
  have hv : read P ((cohomologyCoefficientMap P coefficientTwo 0).app Q
      (modelClass P (𝟙 Q))) = read P (modelClass P (𝟙 Q)) := by rw [h]; rfl
  rw [coefficientTwo_identityClass_read, read_modelClass] at hv
  exact (by decide : (2 : ZMod 3) ≠ 1) hv

end MathlibExtTest.NonflatZModThreeReaders
