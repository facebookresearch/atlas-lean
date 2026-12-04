/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.ExteriorAlgebra.SuperWeil
import MathlibExt.RingTheory.SuperAlgebra.WeilTensor
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! Exterior algebras as super-Weil algebras. The augmentation kills the native odd piece. The
augmentation bound holds over `ℤ` for the non-free module `ZMod 3`, spanned by one element. Over
`ℚ`, the exterior algebra on two odd generators has order two, attained by the nonzero product of
the generators; over `ZMod 2` the realization needs no grading of parity eigenspaces. -/

noncomputable section

namespace MathlibExtTest.ExteriorSuperWeil

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

-- The canonical exterior counit lemmas give the scalar part of a mixed element after parity.
example (r : R) (m : M) :
    ExteriorAlgebra.algebraMapInv (CliffordAlgebra.involute
      (algebraMap R (ExteriorAlgebra R M) r + ExteriorAlgebra.ι R m)) = r := by
  rw [ExteriorAlgebra.algebraMapInv_involute, map_add, ExteriorAlgebra.algebraMapInv_ι, add_zero,
    AlgHom.commutes, Algebra.algebraMap_self_apply]

-- The augmentation kills the native odd piece; the even element `1` shows the restriction.
example {x : ExteriorAlgebra R M} (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 1) :
    ExteriorAlgebra.algebraMapInv x = 0 :=
  ExteriorAlgebra.algebraMapInv_eq_zero_of_mem_evenOdd_one hx

example [Nontrivial R] :
    (1 : ExteriorAlgebra R M) ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 ∧
      ExteriorAlgebra.algebraMapInv (1 : ExteriorAlgebra R M) ≠ 0 :=
  ⟨SetLike.one_mem_graded _, by simp⟩

-- The module `ZMod 3` over `ℤ` is spanned by one element but is not free.
example : RingHom.ker (ExteriorAlgebra.algebraMapInv :
    ExteriorAlgebra ℤ (ZMod 3) →ₐ[ℤ] ℤ).toRingHom ^ (1 + 1) = ⊥ := by
  have hg : Submodule.span ℤ (Set.range fun _ : Fin 1 ↦ (1 : ZMod 3)) = ⊤ := by
    rw [Set.range_const, eq_top_iff]
    intro x _
    rw [Submodule.mem_span_singleton]
    exact ⟨x.val, by simp⟩
  simpa using ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot (fun _ : Fin 1 ↦ (1 : ZMod 3)) hg

abbrev E := ExteriorAlgebra ℚ (Fin 2 → ℚ)

def theta (i : Fin 2) : E := (Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra {i}

lemma theta_odd (i : Fin 2) : CliffordAlgebra.involute (theta i) = -theta i := by
  change CliffordAlgebra.involute ((Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra {i}) =
    -((Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra {i})
  simpa only [Finset.card_singleton, pow_one, neg_smul, one_smul] using
    ExteriorAlgebra.involute_basis (Pi.basisFun ℚ (Fin 2)) {i}

lemma theta_mul_ne_zero : theta 0 * theta 1 ≠ 0 := by
  let s : Set.powersetCard (Fin 2) 1 := ⟨{0}, by simp⟩
  let t : Set.powersetCard (Fin 2) 1 := ⟨{1}, by simp⟩
  have hd : Disjoint s.val t.val := by decide
  have h := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℚ (Fin 2)) s t hd
  intro hz
  have hzero : (Set.powersetCard.permOfDisjoint hd).sign •
      (Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra (Set.powersetCard.disjUnion hd) = 0 :=
    h.symm.trans hz
  have hc := congrArg (fun x : E ↦ (Set.powersetCard.permOfDisjoint hd).sign⁻¹ • x) hzero
  apply (Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra.ne_zero (Set.powersetCard.disjUnion hd)
  simpa only [smul_smul, inv_mul_cancel, one_smul, smul_zero] using hc

local notation "W" => ExteriorAlgebra.superWeilAlgebra ℚ (Fin 2 → ℚ)

example : (W).order = 2 := Module.finrank_fin_fun ℚ

lemma theta_aug (i : Fin 2) : (W).augmentation (theta i) = 0 := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact AlgHom.apply_eq_zero_of_mem_parityPiece_one _ _
    (ExteriorAlgebra.algebraMapInv_involute ℚ (Fin 2 → ℚ))
    (by rw [AlgHom.mem_parityPiece_one]; exact theta_odd i)

-- The order two is attained: a product of two augmentation-zero elements is nonzero.
example : ∃ x : Fin 2 → E, (∀ i, (W).augmentation (x i) = 0) ∧ (List.ofFn x).prod ≠ 0 :=
  ⟨theta, theta_aug, by simpa using theta_mul_ne_zero⟩

-- Every product of three augmentation-zero elements vanishes.
example (x : Fin 3 → E) (hx : ∀ i, ExteriorAlgebra.algebraMapInv (x i) = 0) :
    (List.ofFn x).prod = 0 := by
  have h := (W).kernel_products
  rw [show (W).order = 2 from Module.finrank_fin_fun ℚ] at h
  exact h x hx

example : (W).super.parity (theta 0 * theta 1) = theta 0 * theta 1 := by
  change CliffordAlgebra.involute (theta 0 * theta 1) = _
  rw [map_mul, theta_odd, theta_odd, neg_mul_neg]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

-- In characteristic two the realization uses the native parity data, with no eigenspace grading.
example : SuperWeilAlgebra (ZMod 2) (ExteriorAlgebra (ZMod 2) (Fin 2 → ZMod 2)) :=
  ExteriorAlgebra.superWeilAlgebra (ZMod 2) (Fin 2 → ZMod 2)

example : (ExteriorAlgebra.superWeilAlgebra (ZMod 2) (Fin 2 → ZMod 2)).order = 2 :=
  Module.finrank_fin_fun (ZMod 2)

end MathlibExtTest.ExteriorSuperWeil
