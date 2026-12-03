/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Complex.TensorProduct
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
The actual Fin 2 automorphism order and product equivalences distinguish the
complex coordinates of a nonreal tensor. A nonsymmetric pair checks the inverse.
-/

open scoped TensorProduct ComplexConjugate

noncomputable section

namespace TensorProductOrderedCoordinatesConsumer

-- Actual index zero is identity and index one is conjugation, without choosing automorphisms by hand.
example :
    Complex.realTensorAutomorphismIndex 0 Complex.I = Complex.I ∧
    Complex.realTensorAutomorphismIndex 1 Complex.I = -Complex.I := by
  norm_num [Complex.realTensorAutomorphismIndex]

-- All three exported product-valued comparisons use the same ordered, unequal coordinates.
example :
    letI : Module ℝ ℂ := Complex.ofRealHom.toModule
    letI : Algebra ℝ ℂ := Complex.ofRealHom.toAlgebra
    Complex.tensorProductRealAlgEquiv ((1 + Complex.I) ⊗ₜ[ℝ] Complex.I) =
      (-1 + Complex.I, 1 - Complex.I) ∧
    Complex.tensorProductRealAddEquiv ((1 + Complex.I) ⊗ₜ[ℝ] Complex.I) =
      (-1 + Complex.I, 1 - Complex.I) ∧
    Complex.tensorProductRealEquiv ((1 + Complex.I) ⊗ₜ[ℝ] Complex.I) =
      (-1 + Complex.I, 1 - Complex.I) := by
  let : Module ℝ ℂ := Complex.ofRealHom.toModule
  let : Algebra ℝ ℂ := Complex.ofRealHom.toAlgebra
  have hp : (((1 : ℂ) + Complex.I) * Complex.I, (1 + Complex.I) * -Complex.I) =
      (-1 + Complex.I, 1 - Complex.I) := by
    apply Prod.ext <;> dsimp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  simpa only [Complex.tensorProductRealAlgEquiv_tmul,
    Complex.tensorProductRealAddEquiv_tmul, Complex.tensorProductRealEquiv_tmul, Complex.conj_I] using
    (And.intro hp (And.intro hp hp))

-- This nonsymmetric inverse has two nonzero tensor terms, rather than a generic round trip.
example :
    letI : Module ℝ ℂ := Complex.ofRealHom.toModule
    letI : Algebra ℝ ℂ := Complex.ofRealHom.toAlgebra
    Complex.tensorProductRealEquiv.symm (2 + Complex.I, -Complex.I) =
      (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + (1 - Complex.I) ⊗ₜ[ℝ] Complex.I := by
  let : Module ℝ ℂ := Complex.ofRealHom.toModule
  let : Algebra ℝ ℂ := Complex.ofRealHom.toAlgebra
  rw [Complex.tensorProductRealEquiv_symm_apply]
  have hp : ((2 + Complex.I) + -Complex.I) * (1 / 2 : ℂ) = 1 := by ring
  have hq : ((2 + Complex.I) - -Complex.I) * (-Complex.I * (1 / 2 : ℂ)) =
      1 - Complex.I := by
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hp, hq]

end TensorProductOrderedCoordinatesConsumer
