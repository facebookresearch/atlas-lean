/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.HigherExtIntertwiningTransformations
public import MathlibExtTest.CategoryTheory.Abelian.HigherExtIntertwiningNoncommutingSource
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Actual centralizer coefficients for the native two-residue source projector

The actual first-coordinate projector commutes with each coefficient in its
native opposite-End centralizer. These original source squares give the
checked coefficient-linear higher quotient map. Its native value retains the
first positive class and kills the second, while both original classes are
nonzero. The centralizer is reused as an existing native subring, not supplied
as an opaque coefficient action or compression factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext.SourceEnd
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourPositiveYoneda
open MathlibExtTest.SourceEndHigherPositiveYonedaZModFour

namespace MathlibExtTest.HigherExtIntertwiningCentralizerSource

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual two-residue source has its first-coordinate projector.**
The source is `pairSource=residue⊞residue`, and the original map is
`biprod.fst≫biprod.inl` in the native ModuleCat category.

Source: actual native two-residue biproduct projection and inclusion.
-/
def diagonalProjector : pairSource ⟶ pairSource := biprod.fst ≫ biprod.inl

/-- **The actual source coefficient ring is the native centralizer of the opposite projector.**
The native subring consists of the actual opposite-End elements commuting
with `op(End.of diagonalProjector)` on the original two-residue source.

Source: native opposite source-End ring and existing Subring.centralizer.
-/
abbrev diagonalCoefficients :=
  Subring.centralizer ({MulOpposite.op (End.of diagonalProjector)} : Set (End pairSource)ᵐᵒᵖ)

/-- **The actual diagonal coefficient representation is the native centralizer subtype map.**
Its target is `(End pairSource)ᵐᵒᵖ`, with the original native End action reused.

Source: native centralizer subring inclusion.
-/
def diagonalCoefficient : diagonalCoefficients →+* (End pairSource)ᵐᵒᵖ :=
  diagonalCoefficients.subtype

/-- **The actual source projector intertwines every native centralizer coefficient.**
For each original coefficient, native centralizer membership gives the actual
opposite-End commuting equation, whose Hom values are the required source square.

Source: native centralizer membership and actual source-End multiplication order.
-/
theorem diagonalProjector_intertwining :
    ∀ a : diagonalCoefficients, (diagonalCoefficient a).unop.asHom ≫ diagonalProjector =
      diagonalProjector ≫ (diagonalCoefficient a).unop.asHom := by
  intro a
  have he := (Subring.mem_centralizer_iff.mp a.property)
    (MulOpposite.op (End.of diagonalProjector)) (by simp only [Set.mem_singleton_iff])
  exact congrArg (fun b : (End pairSource)ᵐᵒᵖ => b.unop.asHom) he.symm

/-- **The actual checked projector source map retains the first positive native Ext class.**
For every `n`, precomposition by the original first-coordinate projector
preserves the actual first-coordinate self-power under the centralizer coefficients.

Source: native Ext source projection/inclusion identities and checked coefficient source map.
-/
theorem diagonal_firstClass (n : ℕ) :
    (coefficientPrecomposition diagonalCoefficient diagonalCoefficient diagonalProjector
      diagonalProjector_intertwining residue n).hom (firstClass n) = firstClass n := by
  change (Ext.mk₀ diagonalProjector).comp
    ((Ext.mk₀ biprod.fst).comp (selfPower n) (zero_add n)) (zero_add n) = _
  rw [Ext.mk₀_comp_mk₀_assoc]
  simp only [diagonalProjector, Category.assoc, biprod.inl_fst, Category.comp_id]

/-- **The actual checked projector source map kills the second native Ext coordinate.**
For every `n`, precomposition by the original first-coordinate projector has
zero second projection, with the native coefficient-linear source refinement retained.

Source: actual biproduct off-diagonal zero and native Ext source composition.
-/
theorem diagonal_secondClass_zero (n : ℕ) :
    (coefficientPrecomposition diagonalCoefficient diagonalCoefficient diagonalProjector
      diagonalProjector_intertwining residue n).hom (secondClass n) = 0 := by
  change (Ext.mk₀ diagonalProjector).comp
    ((Ext.mk₀ biprod.snd).comp (selfPower n) (zero_add n)) (zero_add n) = 0
  rw [Ext.mk₀_comp_mk₀_assoc]
  simp only [diagonalProjector, Category.assoc, biprod.inl_snd, Limits.comp_zero,
    Ext.mk₀_zero, Ext.zero_comp]

/-- **The actual second positive source coordinate has the next positive native boundary.**
For every `n`, the original second projection transports the canonical
self-power boundary to the actual second-coordinate `(n+1)`-st self-power.

Source: native source-coefficient boundary naturality and published positive boundary value.
-/
theorem secondClass_boundary (n : ℕ) :
    (shortExactBoundary pairSource residueSelfExtension residueSelfExtension_shortExact n).hom
      (secondClass n) = secondClass (n + 1) := by
  rw [shortExactBoundary_precomp residue residueSelfExtension
    residueSelfExtension_shortExact n biprod.snd (selfPower n), positiveBoundary_value]

/-- **The actual second-coordinate positive native Ext class is nonzero.**
For every `n`, the original second inclusion reads back the published
nonzero `(n+1)`-st self-power from the actual second-coordinate class.

Source: native second inclusion/projection identity and canonical positive self-power nonzero.
-/
theorem secondClass_positive_nonzero (n : ℕ) : secondClass (n + 1) ≠ 0 := by
  intro hz
  have h := congrArg (fun α : Ext.{0} pairSource residue (n + 1) =>
    (Ext.mk₀ biprod.inr).comp α (zero_add (n + 1))) hz
  change (Ext.mk₀ biprod.inr).comp ((Ext.mk₀ biprod.snd).comp (selfPower (n + 1))
    (zero_add (n + 1))) (zero_add (n + 1)) = _ at h
  rw [Ext.mk₀_comp_mk₀_assoc, biprod.inr_snd, Ext.mk₀_id_comp, Ext.comp_zero] at h
  exact selfPower_positive_ne_zero n h

/-- **The actual second-coordinate higher lift quotient class is nonzero.**
For every `n`, its original native boundary is the actual second-coordinate
positive self-power of degree `n+1`.

Source: actual second positive boundary and the reviewed higher quotient zero criterion.
-/
theorem secondLiftQuotientClass_nonzero (n : ℕ) :
    (Submodule.Quotient.mk (secondClass n) :
      shortExactLiftQuotient pairSource residueSelfExtension n) ≠
      0 := by
  intro hz
  have hb := (shortExactLiftQuotient_zero_iff pairSource residueSelfExtension
    residueSelfExtension_shortExact n (secondClass n)).mp hz
  rw [secondClass_boundary] at hb
  exact secondClass_positive_nonzero n hb

/-- **The actual checked centralizer quotient map retains the nonzero first higher class.**
For every `n`, native quotient source precomposition by the original projector
retains `firstLiftQuotientClass n`, with actual centralizer coefficient linearity.

Source: checked coefficient higher quotient refinement and original first source coefficient value.
-/
theorem diagonal_firstLiftQuotientClass (n : ℕ) :
    (coefficientLiftPrecomposition diagonalCoefficient diagonalCoefficient diagonalProjector
      diagonalProjector_intertwining residueSelfExtension n).hom (firstLiftQuotientClass n) =
        firstLiftQuotientClass n := by
  change (Submodule.Quotient.mk ((Ext.mk₀ diagonalProjector).comp (firstClass n) (zero_add n)) :
    shortExactLiftQuotient pairSource residueSelfExtension n) = Submodule.Quotient.mk (firstClass n)
  exact congrArg Submodule.Quotient.mk (diagonal_firstClass n)

/-- **The actual checked centralizer quotient map kills a different nonzero higher class.**
For every `n`, the original second-coordinate class has zero projector
source image while its actual native higher quotient class is nonzero.

Source: checked coefficient higher quotient refinement and original second source coefficient zero.
-/
theorem diagonal_secondLiftQuotientClass_zero (n : ℕ) :
    (coefficientLiftPrecomposition diagonalCoefficient diagonalCoefficient diagonalProjector
      diagonalProjector_intertwining residueSelfExtension n).hom
        (Submodule.Quotient.mk (secondClass n)) =
        0 := by
  change (Submodule.Quotient.mk ((Ext.mk₀ diagonalProjector).comp (secondClass n) (zero_add n)) :
    shortExactLiftQuotient pairSource residueSelfExtension n) = 0
  rw [diagonal_secondClass_zero, map_zero]

end MathlibExtTest.HigherExtIntertwiningCentralizerSource
