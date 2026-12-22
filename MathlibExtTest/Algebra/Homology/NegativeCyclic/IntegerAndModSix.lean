/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ModuleMaps
public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnShift
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic

/-!
# Nonzero initial classes and the mixed incoming column

Take a two-term complex with a copy of the coefficient ring in degrees
$0$ and $1$, and zero internal differential. The degree-$-1$ mixed operator
is the identity from degree $1$ to degree $0$. Every weight uses this same
complex and operator.

In the constructed negative-cyclic model, a value in column zero and total
degree $1$ has differential equal to that value in column one and total
degree $2$. Initial degree-zero classes are nonzero, detected by the actual
cochain projection. Over $\mathbb Z/6$, coefficient doubling sends class
$1$ to class $2$ and kills the nonzero class $3$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open CochainComplex.NegativeCyclic
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace NegativeCyclicIntegerAndModSix

variable (k : Type u) [CommRing k]

/-- **Two-term zero-differential coefficient complex.**

The coefficient ring occurs in degrees $0$ and $1$, with zero terms in all
other degrees.

Source: derived here. -/
def coefficientComplex : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (fun n => if n = 0 ∨ n = 1 then ModuleCat.of k k else 0)
    (fun _ => 0) (fun _ => by simp)

/-- **Zero internal differential.**

Every differential of the coefficient complex is zero.

Source: derived here. -/
@[simp]
theorem coefficientComplex_d (a b : ℤ) : (coefficientComplex k).d a b = 0 := by
  simp [coefficientComplex, CochainComplex.of.d]

/-- **Identity mixed operator from degree one to degree zero.**

The original degree-$-1$ cochain is the native single cochain supported at
the pair $(1,0)$.

Source: derived here. -/
def mixedOperator : Cochain (coefficientComplex k) (coefficientComplex k) (-1) :=
  Cochain.single (K := coefficientComplex k) (L := coefficientComplex k)
    (p := 1) (q := 0) (𝟙 (ModuleCat.of k k)) (-1)

/-- **Closed identity mixed operator.**

The mixed operator is closed because both adjacent internal differentials
of the coefficient complex vanish.

Source: derived here. -/
theorem mixedOperator_closed : δ (-1) 0 (mixedOperator k) = 0 := by
  rw [mixedOperator, Cochain.δ_single _ (-1) 0 (by decide) 0 1 (by decide) (by decide)]
  simp only [coefficientComplex_d, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp,
    Cochain.single_zero, smul_zero, add_zero]

/-- **Square-zero identity mixed operator.**

Its only nonzero source degree is $1$ and its only nonzero target degree
is $0$, so two successive mixed operators compose to zero.

Source: derived here. -/
theorem mixedOperator_square :
    (mixedOperator k).comp (mixedOperator k) (show (-1 : ℤ) + -1 = -2 by decide) = 0 := by
  apply Cochain.ext
  intro a b hab
  rw [Cochain.comp_v _ _ _ a (a - 1) b (by omega) (by omega), Cochain.zero_v]
  by_cases ha : a = 1
  · subst a
    have hb : b = -1 := by omega
    subst b
    have h0 : (mixedOperator k).v 0 (-1) (by decide) = 0 :=
      Cochain.single_v_eq_zero (K := coefficientComplex k) (L := coefficientComplex k)
        (p := 1) (q := 0) (𝟙 (ModuleCat.of k k))
        (-1) 0 (-1) (by decide) (by decide)
    change (mixedOperator k).v 1 0 (by decide) ≫
      (mixedOperator k).v 0 (-1) (by decide) = 0
    rw [h0, CategoryTheory.Limits.comp_zero]
  · have h0 : (mixedOperator k).v a (a - 1) (by omega) = 0 :=
      Cochain.single_v_eq_zero (K := coefficientComplex k) (L := coefficientComplex k)
        (p := 1) (q := 0) (𝟙 (ModuleCat.of k k))
        (-1) a (a - 1) (by omega) ha
    rw [h0, CategoryTheory.Limits.zero_comp]

/-- **Actual graded mixed coefficient object.**

Every integer weight has the two-term coefficient complex and the same
closed square-zero mixed operator.

Source: derived here. -/
def coefficientMixed : GradedMixed k where
  weight _ := coefficientComplex k
  epsilon _ := mixedOperator k
  closed _ := mixedOperator_closed k
  square _ := mixedOperator_square k

/-- **Initial degree-zero coefficient.**

The value $x$ occupies column zero and every other coefficient is zero.

Source: derived here. -/
def leadingCoefficients (x : k) : Coefficients (coefficientMixed k) 0 0 :=
  fun i => if hi : i = 0 then by subst i; exact x else 0

/-- **Degree-one input in the mixed column.**

The value $x$ occupies column zero in total degree $1$.

Source: derived here. -/
def mixedInputCoefficients (x : k) : Coefficients (coefficientMixed k) 0 1 :=
  fun i => if hi : i = 0 then by subst i; exact x else 0

/-- **Degree-two incoming mixed value.**

The value $x$ occupies column one in total degree $2$.

Source: derived here. -/
def mixedOutputCoefficients (x : k) : Coefficients (coefficientMixed k) 0 2 :=
  fun i => if hi : i = 1 then by subst i; exact x else 0

/-- **Cycle equation for the initial coefficient.**

The initial degree-zero value has zero differential in the prescribed
negative-cyclic coordinates.

Source: derived here. -/
theorem leadingCoefficients_d (x : k) :
    differential (coefficientMixed k) 0 0 (leadingCoefficients k x) = 0 := by
  funext i
  cases i with
  | zero =>
      change (coefficientComplex k).d 0 1 (leadingCoefficients k x 0) + 0 = 0
      simp only [coefficientComplex_d, LinearMap.zero_apply, add_zero]
  | succ i =>
      have hB : (mixedOperator k).v (0 - 2 * (i : ℤ))
          (1 - 2 * ((i + 1 : ℕ) : ℤ)) (by omega) = 0 :=
        Cochain.single_v_eq_zero (K := coefficientComplex k) (L := coefficientComplex k)
          (p := 1) (q := 0) (𝟙 (ModuleCat.of k k))
          (-1) _ _ (by omega) (by omega)
      change (coefficientComplex k).d (0 - 2 * ((i + 1 : ℕ) : ℤ))
          (1 - 2 * ((i + 1 : ℕ) : ℤ)) (leadingCoefficients k x (i + 1)) +
        (mixedOperator k).v (0 - 2 * (i : ℤ))
          (1 - 2 * ((i + 1 : ℕ) : ℤ)) (by omega) (leadingCoefficients k x i) = 0
      simp only [coefficientComplex_d, hB, LinearMap.zero_apply, zero_add]

/-- **Actual nonzero mixed differential and its column index.**

The degree-one initial coefficient is sent to column one in total degree
$2$ by the identity mixed operator.

Source: derived here. -/
theorem mixedInputCoefficients_d (x : k) :
    differential (coefficientMixed k) 0 1 (mixedInputCoefficients k x) =
      mixedOutputCoefficients k x := by
  funext i
  cases i with
  | zero =>
      change (coefficientComplex k).d 1 2 (mixedInputCoefficients k x 0) + 0 =
        mixedOutputCoefficients k x 0
      simp only [coefficientComplex_d, LinearMap.zero_apply, add_zero,
        mixedOutputCoefficients, dif_neg (by decide : (0 : ℕ) ≠ 1)]
  | succ i =>
      cases i with
      | zero =>
          change (coefficientComplex k).d (-1) 0 (mixedInputCoefficients k x 1) +
            (mixedOperator k).v 1 0 (by decide) (mixedInputCoefficients k x 0) =
              mixedOutputCoefficients k x 1
          simp [coefficientComplex_d, mixedOperator, Cochain.single_v,
            mixedInputCoefficients, mixedOutputCoefficients]
      | succ i =>
          have hB : (mixedOperator k).v (1 - 2 * ((i + 1 : ℕ) : ℤ))
              (2 - 2 * (((i + 1 : ℕ) + 1 : ℕ) : ℤ)) (by omega) = 0 :=
            Cochain.single_v_eq_zero (K := coefficientComplex k) (L := coefficientComplex k)
              (p := 1) (q := 0) (𝟙 (ModuleCat.of k k))
              (-1) _ _ (by omega) (by omega)
          have hi : (i + 1 : ℕ) + 1 ≠ 1 := by omega
          change (coefficientComplex k).d (1 - 2 * (((i + 1 : ℕ) + 1 : ℕ) : ℤ))
              (2 - 2 * (((i + 1 : ℕ) + 1 : ℕ) : ℤ))
                (mixedInputCoefficients k x ((i + 1 : ℕ) + 1)) +
            (mixedOperator k).v (1 - 2 * ((i + 1 : ℕ) : ℤ))
              (2 - 2 * (((i + 1 : ℕ) + 1 : ℕ) : ℤ)) (by omega)
                (mixedInputCoefficients k x (i + 1)) =
              mixedOutputCoefficients k x ((i + 1 : ℕ) + 1)
          simp only [coefficientComplex_d, hB, LinearMap.zero_apply, zero_add,
            mixedOutputCoefficients, dif_neg hi]

/-- **Actual degree-one mixed input element.**

Transport the original column-zero input into the constructed cochain
complex through its inverse degree-one term comparison.

Source: derived here. -/
def mixedInputElement (x : k) : (negativeCyclicComplex (coefficientMixed k) 0).X 1 :=
  (negativeCyclicTermIso (coefficientMixed k) 0 1).inv (mixedInputCoefficients k x)

/-- **Actual degree-two mixed output element.**

Transport the original column-one output into the constructed cochain
complex through its inverse degree-two term comparison.

Source: derived here. -/
def mixedOutputElement (x : k) : (negativeCyclicComplex (coefficientMixed k) 0).X 2 :=
  (negativeCyclicTermIso (coefficientMixed k) 0 2).inv (mixedOutputCoefficients k x)

/-- **Term readout of the mixed input.**

The forward term comparison recovers the original degree-one input.

Source: derived here. -/
theorem mixedInputElement_term (x : k) :
    (negativeCyclicTermIso (coefficientMixed k) 0 1).hom (mixedInputElement k x) =
      mixedInputCoefficients k x :=
  congrArg (fun f => f (mixedInputCoefficients k x))
    (negativeCyclicTermIso (coefficientMixed k) 0 1).inv_hom_id

/-- **Term readout of the mixed output.**

The forward term comparison recovers the original degree-two output.

Source: derived here. -/
theorem mixedOutputElement_term (x : k) :
    (negativeCyclicTermIso (coefficientMixed k) 0 2).hom (mixedOutputElement k x) =
      mixedOutputCoefficients k x :=
  congrArg (fun f => f (mixedOutputCoefficients k x))
    (negativeCyclicTermIso (coefficientMixed k) 0 2).inv_hom_id

/-- **Mixed differential in the actual constructed complex.**

The original column-zero degree-one element has differential equal to the
column-one degree-two element in the earned product model.

Source: derived here. -/
theorem mixedInputElement_d (x : k) :
    (negativeCyclicComplex (coefficientMixed k) 0).d 1 2 (mixedInputElement k x) =
      mixedOutputElement k x := by
  apply (ModuleCat.mono_iff_injective
    (negativeCyclicTermIso (coefficientMixed k) 0 2).hom).1 inferInstance
  have h := congrArg (fun f => f (mixedInputElement k x))
    (negativeCyclicComplex_differential (coefficientMixed k) 0 1)
  change (negativeCyclicTermIso (coefficientMixed k) 0 2).hom
      ((negativeCyclicComplex (coefficientMixed k) 0).d 1 2 (mixedInputElement k x)) =
    differential (coefficientMixed k) 0 1
      ((negativeCyclicTermIso (coefficientMixed k) 0 1).hom (mixedInputElement k x)) at h
  rw [mixedInputElement_term, mixedInputCoefficients_d] at h
  simpa only [mixedOutputElement_term] using h

/-- **Nonzero actual mixed output.**

The column-one readout detects every nonzero coefficient of the actual
degree-two output element.

Source: derived here. -/
theorem mixedOutputElement_ne_zero (x : k) (hx : x ≠ 0) : mixedOutputElement k x ≠ 0 := by
  intro h0
  have h := congrArg (fun y => (negativeCyclicTermIso (coefficientMixed k) 0 2).hom y) h0
  rw [mixedOutputElement_term, map_zero] at h
  have hi := congrArg (fun y => y 1) h
  apply hx
  simpa [mixedOutputCoefficients] using hi

/-- **Actual initial element of the constructed complex.**

Transport the original leading coefficient through the inverse term
comparison of the earned negative-cyclic model.

Source: derived here. -/
def leadingElement (x : k) : (negativeCyclicComplex (coefficientMixed k) 0).X 0 :=
  (negativeCyclicTermIso (coefficientMixed k) 0 0).inv (leadingCoefficients k x)

/-- **Exact coefficient readout of the leading element.**

The forward term comparison recovers the original initial coefficient.

Source: derived here. -/
theorem leadingElement_term (x : k) :
    (negativeCyclicTermIso (coefficientMixed k) 0 0).hom (leadingElement k x) =
      leadingCoefficients k x :=
  congrArg (fun f => f (leadingCoefficients k x))
    (negativeCyclicTermIso (coefficientMixed k) 0 0).inv_hom_id

/-- **Cycle equation in the actual constructed complex.**

The leading element is a genuine degree-zero cycle of the earned model.

Source: derived here. -/
theorem leadingElement_d (x : k) :
    (negativeCyclicComplex (coefficientMixed k) 0).d 0 1 (leadingElement k x) = 0 := by
  apply (ModuleCat.mono_iff_injective
    (negativeCyclicTermIso (coefficientMixed k) 0 1).hom).1 inferInstance
  have h := congrArg (fun f => f (leadingElement k x))
    (negativeCyclicComplex_differential (coefficientMixed k) 0 0)
  change (negativeCyclicTermIso (coefficientMixed k) 0 1).hom
      ((negativeCyclicComplex (coefficientMixed k) 0).d 0 1 (leadingElement k x)) =
    differential (coefficientMixed k) 0 0
      ((negativeCyclicTermIso (coefficientMixed k) 0 0).hom (leadingElement k x)) at h
  rw [leadingElement_term, leadingCoefficients_d] at h
  simpa only [map_zero] using h

/-- **Initial cycle and homology class.**

The leading coefficient determines its actual degree-zero cycle.

Source: derived here. -/
def leadingCycle (x : k) : (negativeCyclicComplex (coefficientMixed k) 0).cycles 0 :=
  (negativeCyclicComplex (coefficientMixed k) 0).moduleCatCyclesMk (n := 0)
    (leadingElement k x) 1 (by simp) (leadingElement_d k x)

/-- **Actual degree-zero negative-cyclic class.**

Apply the canonical homology class map to the leading cycle.

Source: derived here. -/
def leadingClass (x : k) : (negativeCyclicComplex (coefficientMixed k) 0).homology 0 :=
  (negativeCyclicComplex (coefficientMixed k) 0).homologyπ 0 (leadingCycle k x)

/-- **Original initial-weight cochain readout.**

The constructed product complex projects to the original two-term
coefficient complex.

Source: derived here. -/
def initialReadout : negativeCyclicComplex (coefficientMixed k) 0 ⟶ coefficientComplex k :=
  weightedProjection (coefficientMixed k).weight (coefficientMixed k).epsilon
    (coefficientMixed k).closed (coefficientMixed k).square 0

/-- **Initial readout of the leading element.**

The degree-zero cochain readout sends the leading element to the original
coefficient $x$.

Source: derived here. -/
theorem initialReadout_leading (x : k) : (initialReadout k).f 0 (leadingElement k x) = x := by
  have h := canonicalNegativeCyclicModel_readout (coefficientMixed k) 0 0
    (leadingElement k x) 0
  rw [leadingElement_term] at h
  change x = (initialReadout k).f 0 (leadingElement k x) at h
  exact h.symm

/-- **Original coefficient cycle.**

The coefficient $x$ is a degree-zero cycle in the original zero-differential
complex.

Source: derived here. -/
def coefficientCycle (x : k) : (coefficientComplex k).cycles 0 :=
  (coefficientComplex k).moduleCatCyclesMk (n := 0) x 1 (by simp)
    (by simp only [coefficientComplex_d, LinearMap.zero_apply])

/-- **Homology readout of the actual leading class.**

The induced map on degree-zero homology reads the class of the original
coefficient cycle.

Source: derived here. -/
theorem initialReadout_class (x : k) :
    (HomologicalComplex.homologyMap (initialReadout k) 0) (leadingClass k x) =
      (coefficientComplex k).homologyπ 0 (coefficientCycle k x) := by
  simpa only [leadingClass, leadingCycle, initialReadout_leading, coefficientCycle] using
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
      (initialReadout k) (n := 0) (leadingElement k x) 1 (by simp) (leadingElement_d k x)

/-- **Nonzero original coefficient class.**

The original complex has zero incoming differential, so a nonzero
coefficient cycle has nonzero degree-zero homology class.

Source: derived here. -/
theorem coefficientClass_ne_zero (x : k) (hx : x ≠ 0) :
    (coefficientComplex k).homologyπ 0 (coefficientCycle k x) ≠ 0 := by
  intro h
  letI : IsIso ((coefficientComplex k).homologyπ 0) :=
    (coefficientComplex k).isIso_homologyπ (-1) 0 (by simp) (coefficientComplex_d k (-1) 0)
  have hc : coefficientCycle k x = 0 :=
    (ModuleCat.mono_iff_injective ((coefficientComplex k).homologyπ 0)).1 inferInstance
      (h.trans (map_zero _).symm)
  have hv := congrArg (fun z => (coefficientComplex k).iCycles 0 z) hc
  apply hx
  simpa only [coefficientCycle, HomologicalComplex.iCycles_moduleCatCyclesMk, map_zero] using hv

/-- **Nonzero actual negative-cyclic class.**

The initial cochain readout detects every nonzero leading coefficient in
the homology of the constructed product model.

Source: derived here. -/
theorem leadingClass_ne_zero (x : k) (hx : x ≠ 0) : leadingClass k x ≠ 0 := by
  intro h
  apply coefficientClass_ne_zero k x hx
  rw [← initialReadout_class, h, map_zero]

/-- **Integer linearity of the leading coefficients.**

An integral multiple is taken in the actual initial coefficient.

Source: derived here. -/
theorem leadingCoefficients_zsmul (a : ℤ) (x : k) :
    leadingCoefficients k (a • x) = a • leadingCoefficients k x := by
  funext i
  by_cases hi : i = 0 <;> simp [leadingCoefficients, hi]

/-- **Integer linearity of the leading element.**

The inverse term comparison preserves the integral multiple of the
leading coefficient.

Source: derived here. -/
theorem leadingElement_zsmul (a : ℤ) (x : k) :
    leadingElement k (a • x) = a • leadingElement k x := by
  change (negativeCyclicTermIso (coefficientMixed k) 0 0).inv
      (leadingCoefficients k (a • x)) =
    a • (negativeCyclicTermIso (coefficientMixed k) 0 0).inv (leadingCoefficients k x)
  rw [leadingCoefficients_zsmul, map_zsmul]

/-- **Actual coefficient-doubling mixed map.**

Twice the identity cochain map in every weight commutes with the original
mixed operator.

Source: derived here. -/
def doublingMixedMap : MixedMap (coefficientMixed k) (coefficientMixed k) where
  map _ := (2 : ℤ) • 𝟙 (coefficientComplex k)
  epsilon _ _ _ _ := by
    simp only [HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

/-- **Constructed negative-cyclic coefficient-doubling map.**

The original mixed map induces the actual product-model cochain map.

Source: derived here. -/
def doublingMap : negativeCyclicComplex (coefficientMixed k) 0 ⟶
    negativeCyclicComplex (coefficientMixed k) 0 :=
  negativeCyclicMap (doublingMixedMap k) 0

/-- **Integral coefficient formula for the doubling map.**

The constructed cochain map is twice the identity.

Source: derived here. -/
theorem doublingMap_eq : doublingMap k = (2 : ℤ) • 𝟙 _ :=
  negativeCyclicMap_zsmul (doublingMixedMap k) 2 (fun _ => rfl) 0

/-- **Doubling of the actual leading element.**

The degree-zero cochain map sends the leading element for $x$ to the
leading element for $2x$.

Source: derived here. -/
theorem doublingMap_leading (x : k) :
    (doublingMap k).f 0 (leadingElement k x) = leadingElement k ((2 : ℤ) • x) := by
  rw [doublingMap_eq, HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f]
  change (2 : ℤ) • leadingElement k x = leadingElement k ((2 : ℤ) • x)
  exact (leadingElement_zsmul k 2 x).symm

/-- **Doubling of the actual negative-cyclic class.**

The induced homology map sends the class of $x$ to the class of $2x$.

Source: derived here. -/
theorem doublingMap_class (x : k) :
    (HomologicalComplex.homologyMap (doublingMap k) 0) (leadingClass k x) =
      leadingClass k ((2 : ℤ) • x) := by
  simpa only [leadingClass, leadingCycle, doublingMap_leading] using
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
      (doublingMap k) (n := 0) (leadingElement k x) 1 (by simp) (leadingElement_d k x)

/-- **Zero leading element.**

The leading coefficient zero gives the zero element of the actual model.

Source: derived here. -/
theorem leadingElement_zero : leadingElement k 0 = 0 := by
  have h : leadingCoefficients k 0 = 0 := by
    funext i
    by_cases hi : i = 0 <;> simp [leadingCoefficients, hi]
  simpa only [leadingElement, h, map_zero]

/-- **Zero leading cycle.**

The actual cycle with zero underlying element is zero.

Source: derived here. -/
theorem leadingCycle_zero : leadingCycle k 0 = 0 := by
  apply (negativeCyclicComplex (coefficientMixed k) 0).moduleCat_iCycles_injective 0
  simp only [leadingCycle, HomologicalComplex.iCycles_moduleCatCyclesMk,
    leadingElement_zero, map_zero]

/-- **Zero leading homology class.**

The class map sends the zero leading cycle to zero.

Source: derived here. -/
theorem leadingClass_zero : leadingClass k 0 = 0 := by
  simp only [leadingClass, leadingCycle_zero, map_zero]

/-- **Nonzero integral negative-cyclic class.**

The actual initial degree-zero class of $1$ is nonzero over the integers.

Source: derived here. -/
theorem integral_class_one_ne_zero : leadingClass ℤ 1 ≠ 0 :=
  leadingClass_ne_zero ℤ 1 (by decide)

/-- **Nonzero integral mixed leg in the actual product complex.**

The actual degree-one differential sends the original coefficient $1$
from column zero to the nonzero column-one degree-two element.

Source: derived here. -/
theorem integral_mixed_leg :
    (negativeCyclicComplex (coefficientMixed ℤ) 0).d 1 2 (mixedInputElement ℤ 1) =
        mixedOutputElement ℤ 1 ∧ mixedOutputElement ℤ 1 ≠ 0 :=
  ⟨mixedInputElement_d ℤ 1, mixedOutputElement_ne_zero ℤ 1 (by decide)⟩

/-- **Doubling of the unit class modulo six.**

The actual coefficient map sends the class of $1$ to the class of $2$.

Source: derived here. -/
theorem modSix_class_one_doubled :
    (HomologicalComplex.homologyMap (doublingMap (ZMod 6)) 0)
        (leadingClass (ZMod 6) 1) = leadingClass (ZMod 6) 2 := by
  have h : (2 : ℤ) • (1 : ZMod 6) = 2 := by decide
  simpa only [h] using doublingMap_class (ZMod 6) 1

/-- **Nonzero class of three modulo six.**

The actual initial degree-zero class of $3$ is nonzero.

Source: derived here. -/
theorem modSix_class_three_ne_zero : leadingClass (ZMod 6) 3 ≠ 0 :=
  leadingClass_ne_zero (ZMod 6) 3 (by decide)

/-- **Nonzero class of two modulo six.**

The actual output class of the coefficient-doubling map is nonzero.

Source: derived here. -/
theorem modSix_class_two_ne_zero : leadingClass (ZMod 6) 2 ≠ 0 :=
  leadingClass_ne_zero (ZMod 6) 2 (by decide)

/-- **Coefficient doubling kills the nonzero class of three.**

The homology map kills this specific original class because $2\cdot3=0$
in $\mathbb Z/6$.

Source: derived here. -/
theorem modSix_class_three_killed :
    (HomologicalComplex.homologyMap (doublingMap (ZMod 6)) 0)
        (leadingClass (ZMod 6) 3) = 0 := by
  rw [doublingMap_class, show (2 : ℤ) • (3 : ZMod 6) = 0 by decide, leadingClass_zero]

/-- **Nonzero actual coefficient homology map.**

Coefficient doubling is nonzero because it sends the unit class to the
nonzero class of two.

Source: derived here. -/
theorem modSix_homologyMap_ne_zero :
    HomologicalComplex.homologyMap (doublingMap (ZMod 6)) 0 ≠ 0 := by
  intro h
  apply modSix_class_two_ne_zero
  simpa only [h, LinearMap.zero_apply] using modSix_class_one_doubled.symm

/-- **Nonmonic actual coefficient homology map.**

Coefficient doubling is not monic because it kills the nonzero class of
three.

Source: derived here. -/
theorem modSix_homologyMap_not_mono :
    ¬ Mono (HomologicalComplex.homologyMap (doublingMap (ZMod 6)) 0) := by
  intro h
  letI := h
  apply modSix_class_three_ne_zero
  exact (ModuleCat.mono_iff_injective
    (HomologicalComplex.homologyMap (doublingMap (ZMod 6)) 0)).1 inferInstance
    (modSix_class_three_killed.trans (map_zero _).symm)

end NegativeCyclicIntegerAndModSix
