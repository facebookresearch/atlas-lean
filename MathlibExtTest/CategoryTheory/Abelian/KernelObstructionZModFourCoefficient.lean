/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionCoefficientIntertwining
public import MathlibExtTest.CategoryTheory.Abelian.SourceKernelZModFourObstructionQuotient
public import MathlibExtTest.CategoryTheory.Abelian.SemilinearZModFourMatrixData

/-!
# A nonzero noninvertible coefficient map on actual positive obstruction quotients

The actual ZMod-four identity-kernel/self-extension diagram has the original
positive nonzero quotient class. The sum of two identity diagram maps is
nonzero on the regular component and zero on the residue components. It
therefore kills the original quotient class. The integral target is genuinely
nonflat, using the already-published native control as a called fact.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.Ext
open CategoryTheory.Abelian.Ext.KernelObstructionDiagram
open CategoryTheory.Abelian.Ext.SourceKernelObstruction
open MathlibExtTest.ZModFourPositiveYoneda
open MathlibExtTest.SourceKernelZModFourBoundary
open MathlibExtTest.SourceKernelZModFourObstructionQuotient

namespace MathlibExtTest.KernelObstructionZModFourCoefficient

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual paired diagram uses the identity kernel sequence and published self-extension.**
For \(R=\mathbb Z/4\), its two original sequences are
\(\ker\mathrm{id}\to\bar R\xrightarrow{\mathrm{id}}\bar R\) and
\(\bar R\hookrightarrow R\twoheadrightarrow\bar R\).

Source: the native identity kernel and published short exact self-extension.
-/
def originalDiagram : KernelObstructionDiagram (ModuleCat R) where
  A := kernel (𝟙 residue)
  B := residue
  I := residue
  D := regular
  Q := residue
  i := kernel.ι (𝟙 residue)
  p := 𝟙 residue
  j := injection
  q := quotient
  ip := kernel.condition (𝟙 residue)
  jq := injection_quotient
  firstExact := firstSequence_shortExact
  secondExact := residueSelfExtension_shortExact

/-- **The original positive quotient class has its actual diagram-functor type.**
For \(R=\mathbb Z/4\), \(\eta_n\in Q_{\mathrm{inl}}^{n+1}(S)\)
is the published nonzero obstruction quotient of the original two-coordinate residue source.

Source: the original positive quotient representative.
-/
def originalClass (n : ℕ) : (quotientFunctor leftRetract (n + 1)).obj originalDiagram :=
  positiveQuotient n

/-- **The actual original positive diagram quotient class is nonzero.**
For \(R=\mathbb Z/4\), \(\eta_n\ne0\) in every original positive degree.

Source: the reviewed nonzero positive obstruction quotient class.
-/
theorem originalClass_ne_zero (n : ℕ) : originalClass n ≠ 0 := positiveQuotient_ne_zero n

/-- **The actual diagram coefficient is the sum of its two original identity maps.**
For the original \(R=\mathbb Z/4\) diagram, \(d=\mathrm{id}+\mathrm{id}\in\operatorname{End}(S)\).
Its components retain the original two short-complex maps.

Source: native addition in the actual compatible-map subgroup.
-/
def twiceEnd : End originalDiagram := End.of (𝟙 originalDiagram + 𝟙 originalDiagram)

/-- **The original residue component of the actual doubling coefficient is zero.**
For \(R=\mathbb Z/4\), the shared residue carrier is \(\mathbb Z/2\),
so \(d_B=\mathrm{id}_{\bar R}+\mathrm{id}_{\bar R}=0\).

Source: the original finite residue module.
-/
theorem twice_residue_component_zero : twiceEnd.asHom.val.1.τ₂ = 0 := by
  change (𝟙 residue + 𝟙 residue) = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x + x = 0
  fin_cases x <;> decide

/-- **The actual diagram doubling coefficient is nonzero on its regular component.**
For \(R=\mathbb Z/4\), \(d_D(1)=1+1=2\ne0\).
Thus this original coefficient map is nonzero despite its zero residue component.

Source: the original regular module and finite-ring value.
-/
theorem twiceEnd_ne_zero : twiceEnd ≠ 0 := by
  intro h
  have hv := congrArg (fun e : End originalDiagram => e.asHom.val.2.τ₂.hom (1 : R)) h
  change (1 : R) + 1 = 0 at hv
  exact (show (1 : R) + 1 ≠ 0 by decide) hv

/-- **The actual nonzero doubling coefficient kills the original positive quotient class.**
For the original \(R=\mathbb Z/4\) diagram, source retract and every `n`,
\(Q(d)(\eta_n)=0\), while \(\eta_n\ne0\) is already proved.

Source: the original quotient representative law and zero residue component.
-/
theorem twiceEnd_kills_originalClass (n : ℕ) :
    ((quotientFunctor leftRetract (n + 1)).map twiceEnd.asHom).hom (originalClass n) = 0 := by
  change quotientSequenceMap leftRetract originalDiagram.i originalDiagram.p originalDiagram.j
    originalDiagram.q originalDiagram.i originalDiagram.p originalDiagram.j originalDiagram.q
    originalDiagram.ip originalDiagram.jq originalDiagram.ip originalDiagram.jq
    twiceEnd.asHom.val.1 twiceEnd.asHom.val.2 twiceEnd.asHom.property
    originalDiagram.firstExact originalDiagram.firstExact (n + 1)
    (QuotientAddGroup.mk (killedPositive n)) = 0
  rw [quotientSequenceMap_mk]
  have hk : killedSequenceMap leftRetract originalDiagram.i originalDiagram.p originalDiagram.j
      originalDiagram.q originalDiagram.i originalDiagram.p originalDiagram.j originalDiagram.q
      originalDiagram.ip originalDiagram.jq originalDiagram.ip originalDiagram.jq
      twiceEnd.asHom.val.1 twiceEnd.asHom.val.2 twiceEnd.asHom.property (n + 1)
      (killedPositive n) = 0 := by
    apply Subtype.ext
    change sourceKernelCoefficient leftRetract (n + 1) twiceEnd.asHom.val.1.τ₂
      (positiveKernel (n + 1)) = 0
    rw [twice_residue_component_zero]
    apply Subtype.ext
    change (positiveKernel (n + 1)).val.comp (mk₀ (0 : residue ⟶ residue))
      (add_zero (n + 1)) = 0
    rw [mk₀_zero, comp_zero]
  rw [hk, QuotientAddGroup.mk_zero]

/-- **The original positive quotient coefficient map is genuinely noninjective.**
For \(R=\mathbb Z/4\), the original \(d\ne0\) kills the proved nonzero \(\eta_n\).

Source: the actual positive quotient class and its computed image.
-/
theorem twiceEnd_quotient_noninjective (n : ℕ) :
    ¬ Function.Injective (((quotientFunctor leftRetract (n + 1)).map twiceEnd.asHom).hom) := by
  intro hi
  apply originalClass_ne_zero n
  exact hi ((twiceEnd_kills_originalClass n).trans
    (((quotientFunctor leftRetract (n + 1)).map twiceEnd.asHom).hom).map_zero.symm)

/-- **The actual coefficient action uses the same nonzero original diagram endomorphism.**
For coefficient ring \(A=\operatorname{End}(S)\), the identity representation gives
\(d\cdot\eta_n=0\) on the original quotient.

Source: the original mapped coefficient action and computed positive class.
-/
theorem actual_coefficient_kills_originalClass (n : ℕ) :
    quotientCoefficient leftRetract originalDiagram (RingHom.id (End originalDiagram))
      (n + 1) twiceEnd (originalClass n) = 0 := twiceEnd_kills_originalClass n

/-- **The actual regular coefficient carrier is nonflat as an original integer module.**
For \(R=\mathbb Z/4\), the integral structure is the original native scalar restriction.
The positive quotient and coefficient controls use this genuine nonflat carrier.

Source: the already-published native nonflat integer-module control.
-/
theorem original_regular_integral_nonflat : ¬ Module.Flat ℤ R :=
  MathlibExtTest.SemilinearZModFour.underlying_target_nonflat

end MathlibExtTest.KernelObstructionZModFourCoefficient
