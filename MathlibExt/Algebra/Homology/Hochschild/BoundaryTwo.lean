/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.HomologyZero

/-!
# The degree-two Hochschild boundary

The full Hochschild boundary in degree two has two coefficient actions and one
adjacent product. These formulas retain both actions for associative algebras and
bimodules. The singleton coordinate equivalence identifies its target with M ⊗[k] A.

See J.-L. Loday, *Cyclic Homology*, second edition, §1.1.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild

section SingletonCoordinates

variable (k : Type u) [CommRing k] (A : Type v) [AddCommGroup A] [Module k A]
  (M : Type w) [AddCommGroup M] [Module k M]

/-- In singleton tensor coordinates, m ⊗ tprod(a) is m ⊗ a₀. The coefficient and
tensor-factor modules may have unrelated universes. -/
@[simp]
theorem oneEquiv_tprod (m : M) (a : Fin 1 → A) :
    oneEquiv k A M (m ⊗ₜ[k] PiTensorProduct.tprod k a) = m ⊗ₜ[k] a 0 := by
  have ha : a = fun _ : Fin 1 => a 0 := by
    funext i
    exact congrArg a (Subsingleton.elim i 0)
  rw [ha, ← oneEquiv_symm_tmul, LinearEquiv.apply_symm_apply]

end SingletonCoordinates

section BimoduleBoundary

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]

/-- The degree-two boundary is the right action on the first algebra factor, minus
their adjacent product, plus the left action on the last algebra factor. -/
theorem boundary_two_tprod (m : M) (a : Fin 2 → A) :
    (boundary k A M 1).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      (MulOpposite.op (a 0) • m) ⊗ₜ[k] PiTensorProduct.tprod k (hochschildDropFirst a) -
        m ⊗ₜ[k] PiTensorProduct.tprod k (hochschildMulAdjacent (0 : Fin 1) a) +
          (a 1 • m) ⊗ₜ[k] PiTensorProduct.tprod k (hochschildDropLast a) := by
  rw [boundary_tprod, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_one_smul, show ((2 : Fin 3).val : ℕ) = 2 from rfl, neg_one_sq]
  rfl

/-- In M ⊗[k] A coordinates, b₂(m ⊗ a ⊗ b) is
(m · a) ⊗ b − m ⊗ (ab) + (b · m) ⊗ a. No commutativity of A is used. -/
theorem oneEquiv_boundary_two_tprod (m : M) (a : Fin 2 → A) :
    oneEquiv k A M ((boundary k A M 1).hom
        (m ⊗ₜ[k] PiTensorProduct.tprod k a)) =
      (MulOpposite.op (a 0) • m) ⊗ₜ[k] a 1 -
        m ⊗ₜ[k] (a 0 * a 1) + (a 1 • m) ⊗ₜ[k] a 0 := by
  rw [boundary_two_tprod]
  simp only [map_add, map_sub, oneEquiv_tprod]
  rfl

end BimoduleBoundary

end ModuleCat.Algebra.Hochschild
