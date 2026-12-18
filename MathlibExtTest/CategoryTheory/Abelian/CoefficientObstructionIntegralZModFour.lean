/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionHomology
public import MathlibExtTest.CategoryTheory.Abelian.KernelObstructionZModFourCoefficient
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Positive integral kernel and cokernel classes on the actual ZMod-four diagram

The coefficient ring is the actual endomorphism ring of the published original
paired diagram, then restricted along the canonical integer ring map. The actual
twice-identity endomorphism is nonzero on the regular component but its entire
positive quotient-module map is zero. The original positive classes therefore
give nonzero native kernel and cokernel coordinates. The original integral
regular target remains genuinely nonflat; no flatness premise is added.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.Ext
open CategoryTheory.Abelian.Ext.KernelObstructionDiagram
open CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
open MathlibExtTest.ZModFourPositiveYoneda
open MathlibExtTest.SourceKernelZModFourBoundary
open MathlibExtTest.KernelObstructionZModFourCoefficient

namespace MathlibExtTest.CoefficientObstructionIntegralZModFour

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The universal coefficient object uses the actual original diagram End ring.**
For \(R=\mathbb Z/4\), the diagram is the published identity-kernel/self-extension
diagram and the representation is \(\operatorname{End}(S)\to\operatorname{End}(S)\), identity.

Source: the actual original paired diagram and its identity coefficient representation.
-/
def universalDiagram : CoefficientObstructionDiagram (ModuleCat R) (End originalDiagram) :=
  ⟨originalDiagram, RingHom.id _⟩

/-- **The integral coefficient object is actual scalar restriction of the universal one.**
Its ring map is \(\mathbb Z\to\operatorname{End}(S)\), the canonical integer cast;
the original paired diagram and all positive quotient classes are unchanged.

Source: native integer ring map and the proved original scalar-restriction functor.
-/
def integralDiagram : CoefficientObstructionDiagram (ModuleCat R) ℤ :=
  restrictObject (Int.castRingHom (End originalDiagram)) universalDiagram

/-- **Twice identity is an actual central coefficient morphism of the original diagram.**
For every original `e:End S`, \((2\,\mathrm{id})e=e(2\,\mathrm{id})\).
The morphism keeps the published nonzero twice-identity diagram map.

Source: native preadditive bilinearity of the actual identity diagram map.
-/
def universalTwice : universalDiagram ⟶ universalDiagram :=
  ⟨twiceEnd.asHom, by
    intro e
    change e.asHom ≫ (𝟙 originalDiagram + 𝟙 originalDiagram) =
      (𝟙 originalDiagram + 𝟙 originalDiagram) ≫ e.asHom
    simp⟩

/-- **The actual integral twice map is scalar restriction of the original central map.**
It has the same original nonzero map \(2\,\mathrm{id}_S\), now as an intertwiner
over the canonical coefficient ring \(\mathbb Z\).

Source: the actual original central morphism and native scalar restriction.
-/
def integralTwice : integralDiagram ⟶ integralDiagram :=
  (restrictFunctor (Int.castRingHom (End originalDiagram))).map universalTwice

/-- **The actual integral twice diagram morphism is nonzero.**
Its regular \(\mathbb Z/4\) component sends `1` to `2`; this is the published
nonzero original endomorphism, retained by scalar restriction.

Source: the actual nonzero regular component of the original twice-identity map.
-/
theorem integralTwice_ne_zero : integralTwice ≠ 0 := by
  intro h
  apply twiceEnd_ne_zero
  apply End.homEquiv.injective
  exact congrArg (fun f : integralDiagram ⟶ integralDiagram => f.map) h

/-- **The entire positive integral quotient map of twice identity is zero.**
For every degree `n+1`, the original residue component is zero, so its native
killed-class map and actual quotient map are zero on every representative.

Source: the published original residue component and native quotient representative law.
-/
theorem integralTwice_quotient_zero (n : ℕ) :
    coefficientMap leftRetract integralTwice (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  refine Quotient.inductionOn' z ?_
  intro k
  change SourceKernelObstruction.quotientSequenceMap leftRetract
      originalDiagram.i originalDiagram.p originalDiagram.j originalDiagram.q
      originalDiagram.i originalDiagram.p originalDiagram.j originalDiagram.q
      originalDiagram.ip originalDiagram.jq originalDiagram.ip originalDiagram.jq
      twiceEnd.asHom.val.1 twiceEnd.asHom.val.2 twiceEnd.asHom.property
      originalDiagram.firstExact originalDiagram.firstExact (n + 1)
      (QuotientAddGroup.mk k) = 0
  rw [SourceKernelObstruction.quotientSequenceMap_mk]
  have hk : SourceKernelObstruction.killedSequenceMap leftRetract
      originalDiagram.i originalDiagram.p originalDiagram.j originalDiagram.q
      originalDiagram.i originalDiagram.p originalDiagram.j originalDiagram.q
      originalDiagram.ip originalDiagram.jq originalDiagram.ip originalDiagram.jq
      twiceEnd.asHom.val.1 twiceEnd.asHom.val.2 twiceEnd.asHom.property (n + 1) k = 0 := by
    apply Subtype.ext
    change sourceKernelCoefficient leftRetract (n + 1) twiceEnd.asHom.val.1.τ₂ k.val = 0
    rw [twice_residue_component_zero]
    change ((sourceKernelFunctor leftRetract (n + 1)).map
      (0 : originalDiagram.first.X₂ ⟶ originalDiagram.first.X₂)).hom k.val = 0
    rw [Functor.map_zero] <;> rfl
  rw [hk, QuotientAddGroup.mk_zero]

/-- **The actual positive class is a nonzero integral kernel vector.**
For every `n`, the vector is the published \([k_{n+1}]\ne0\), in the native linear
kernel of the actual quotient-module map of `integralTwice`.

Source: the original positive nonzero quotient class and the proved zero module map.
-/
def positiveKernelVector (n : ℕ) :
    (coefficientMap leftRetract integralTwice (n + 1)).hom.ker :=
  ⟨originalClass n, by
    change (coefficientMap leftRetract integralTwice (n + 1)).hom (originalClass n) = 0
    rw [integralTwice_quotient_zero] <;> rfl⟩

/-- **The native integral kernel vector retains its original positive nonzero value.**
For every `n`, \(positiveKernelVector_n\ne0\), because its underlying quotient
class is the actual published positive class.

Source: subtype projection and the original positive nonzero quotient theorem.
-/
theorem positiveKernelVector_ne_zero (n : ℕ) : positiveKernelVector n ≠ 0 := by
  intro h
  exact originalClass_ne_zero n (congrArg Subtype.val h)

/-- **The actual positive integral quotient class is killed by the nonzero scalar two.**
For every `n`, \(2[k_{n+1}]=0\) in its actual integral coefficient quotient module,
while the class is nonzero. The module scalar law reduces `2` to `1+1`.

Source: native module distributivity and the actual twice-identity quotient map.
-/
theorem positiveClass_two_smul_zero (n : ℕ) :
    (2 : ℤ) • (originalClass n : coefficientObject leftRetract integralDiagram (n + 1)) = 0 := by
  simp only [show (2 : ℤ) = 1 + 1 by decide, add_smul, one_smul]
  have ht : ((quotientFunctor leftRetract (n + 1)).map twiceEnd.asHom).hom
      (originalClass n) = originalClass n + originalClass n := by
    change ((quotientFunctor leftRetract (n + 1)).map
      (𝟙 originalDiagram + 𝟙 originalDiagram)).hom (originalClass n) = _
    simp only [Functor.map_add, Functor.map_id] <;> rfl
  exact ht.symm.trans (twiceEnd_kills_originalClass n)

/-- **The actual positive obstruction quotient module is itself nonflat over the integers.**
For every `n`, its original nonzero class is killed by the regular scalar `2`.
Flatness would make multiplication by that actual scalar injective, a contradiction.

Source: the actual positive class and native regular-scalar injectivity of flat modules.
-/
theorem positiveObstructionModule_nonflat (n : ℕ) :
    ¬ Module.Flat ℤ (coefficientObject leftRetract integralDiagram (n + 1)) := by
  intro hf
  letI := hf
  have hr : IsRegular (2 : ℤ) :=
    ⟨fun x y h => mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h,
      fun x y h => mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular
    (M := coefficientObject leftRetract integralDiagram (n + 1)) hr
  change Function.Injective (fun z : coefficientObject leftRetract integralDiagram (n + 1) =>
    (2 : ℤ) • z) at hi
  apply originalClass_ne_zero n
  exact hi ((positiveClass_two_smul_zero n).trans (smul_zero (2 : ℤ)).symm)

/-- **The actual twice-map cokernel projection is an earned isomorphism.**
For every positive degree, its actual map is zero; hence the native cokernel
projection is invertible. No expected cokernel or isomorphism is supplied.

Source: the proved zero module map and native cokernel of a zero morphism.
-/
instance (n : ℕ) : IsIso (cokernel.π (coefficientMap leftRetract integralTwice (n + 1))) := by
  rw [integralTwice_quotient_zero]
  infer_instance

/-- **The actual positive integral cokernel class is the native projection of the original class.**
For every `n`, it is \(\pi([k_{n+1}])\), in the actual cokernel of the original
twice-identity quotient-module map.

Source: native cokernel projection on the original positive quotient representative.
-/
def positiveCokernelClass (n : ℕ) :
    cokernel (coefficientMap leftRetract integralTwice (n + 1)) :=
  (cokernel.π (coefficientMap leftRetract integralTwice (n + 1))).hom (originalClass n)

/-- **The actual positive integral cokernel class is nonzero.**
For every `n`, the earned inverse of the native projection recovers the published
nonzero original class, so \(\pi([k_{n+1}])\ne0\).

Source: the actual zero-map cokernel inverse and original positive nonzero class.
-/
theorem positiveCokernelClass_ne_zero (n : ℕ) : positiveCokernelClass n ≠ 0 := by
  intro h
  let π := cokernel.π (coefficientMap leftRetract integralTwice (n + 1))
  have he : (inv π).hom (π.hom (originalClass n)) = originalClass n := by
    exact congrArg (fun f : coefficientObject leftRetract integralDiagram (n + 1) ⟶
      coefficientObject leftRetract integralDiagram (n + 1) => f.hom (originalClass n))
      (asIso π).hom_inv_id
  have h' := congrArg (fun z => (inv π).hom z) h
  change (inv π).hom (π.hom (originalClass n)) = (inv π).hom 0 at h'
  rw [he, (inv π).hom.map_zero] at h'
  exact originalClass_ne_zero n h'

/-- **Integral restriction retains the actual zero-map/nonzero-class phenomenon.**
The original universal End-coefficient quotient map and its integral restriction
commute with the native identity-group scalar chart.

Source: actual scalar-restriction naturality for the original central twice map.
-/
theorem integralTwice_restriction_square (n : ℕ) :
    coefficientMap leftRetract integralTwice (n + 1) ≫
        (restrictModuleIso leftRetract (Int.castRingHom (End originalDiagram))
          universalDiagram (n + 1)).hom =
      (restrictModuleIso leftRetract (Int.castRingHom (End originalDiagram))
          universalDiagram (n + 1)).hom ≫
        (ModuleCat.restrictScalars (Int.castRingHom (End originalDiagram))).map
          (coefficientMap leftRetract universalTwice (n + 1)) :=
  restrictModuleIso_naturality leftRetract (Int.castRingHom (End originalDiagram))
    universalTwice (n + 1)

/-- **The actual integral regular target is genuinely nonflat.**
The original carrier is \(R=\mathbb Z/4\), with its native \(\mathbb Z\)-module
structure; \(\neg\operatorname{Flat}_{\mathbb Z}(R)\) is the published actual control.

Source: the original nonflat integral regular coefficient target.
-/
theorem original_integral_target_nonflat : ¬ Module.Flat ℤ R :=
  original_regular_integral_nonflat

end MathlibExtTest.CoefficientObstructionIntegralZModFour
