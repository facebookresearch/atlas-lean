/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Algebra.Homology.CochainComplex.TensorHom.HomotopyComparison

/-!
# Public Hom–tensor comparison on native homotopy inputs

The unrestricted component retains the quotient of the original signed map.
At the native zero tensor factor, the finite restriction accepts an empty
support interval and its natural Iso gives invertibility of that same map
class. The two Hom inputs are arbitrary, and the ring and carrier universes
are independent.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.ModuleTensor

universe u v

variable (R : Type u) [CommRing R]

-- The public component getter applies to unrestricted original cochain inputs.
example (P J U : CochainComplex (ModuleCat.{v} R) ℤ) :
    (homTensorHomotopyNatTrans R).app
      ((homTensorHomotopyQuotient R).obj ((Opposite.op P, J), U)) =
      (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).map
        (homTensorComparison R P J U) :=
  homTensorHomotopyNatTrans_app_quotient R ((Opposite.op P, J), U)

private abbrev nativeZeroFactor : CochainComplex (ModuleCat.{v} R) ℤ :=
  HomologicalComplex.zero

private theorem nativeZeroFactor_isZero (b : ℤ) :
    IsZero ((nativeZeroFactor.{u, v} R).X b) :=
  isZero_zero _

private def nativeZeroTriple (P J : CochainComplex (ModuleCat.{v} R) ℤ) :
    FiniteFactorHomTensorHomotopyTriples.{u, v} R where
  obj := (homTensorHomotopyQuotient R).obj
    ((Opposite.op P, J), nativeZeroFactor.{u, v} R)
  property := by
    change ∃ L N : ℤ,
      (∀ b : ℤ, b < L → IsZero ((nativeZeroFactor.{u, v} R).X b)) ∧
      (∀ b : ℤ, N < b → IsZero ((nativeZeroFactor.{u, v} R).X b)) ∧
      (∀ b : ℤ, CategoryTheory.Projective ((nativeZeroFactor.{u, v} R).X b)) ∧
      (∀ b : ℤ, Module.Finite R ((nativeZeroFactor.{u, v} R).X b))
    refine ⟨1, 0, (fun b _ => nativeZeroFactor_isZero R b),
      (fun b _ => nativeZeroFactor_isZero R b),
      (fun b => (nativeZeroFactor_isZero R b).projective), ?_⟩
    intro b
    let : Subsingleton ((nativeZeroFactor.{u, v} R).X b) :=
      ModuleCat.subsingleton_of_isZero (nativeZeroFactor_isZero R b)
    let : Fintype ((nativeZeroFactor.{u, v} R).X b) := Fintype.ofSubsingleton 0
    infer_instance

-- The native full-subcategory component is an Iso of the original map class.
example (P J : CochainComplex (ModuleCat.{v} R) ℤ) :
    ((finiteFactorHomTensorHomotopyNatIso R).hom.app (nativeZeroTriple R P J) =
      (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).map
        (homTensorComparison R P J (nativeZeroFactor.{u, v} R))) ∧
    IsIso ((HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).map
      (homTensorComparison R P J (nativeZeroFactor.{u, v} R))) := by
  have h :
      (finiteFactorHomTensorHomotopyNatIso R).hom.app (nativeZeroTriple R P J) =
        (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).map
          (homTensorComparison R P J (nativeZeroFactor.{u, v} R)) :=
    finiteFactorHomTensorHomotopyNatIso_hom_app R (nativeZeroTriple R P J)
  refine ⟨h, ?_⟩
  exact h ▸ (inferInstance :
    IsIso ((finiteFactorHomTensorHomotopyNatIso R).hom.app (nativeZeroTriple R P J)))
