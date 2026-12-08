/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.Graded.CommNaturality
import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.NormNum

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.GradedTensorCommNaturality

open GradedTensorProduct

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

private abbrev E (n : ℕ) := ExteriorAlgebra ℚ (Fin (n + 1) → ℚ)
private abbrev P (n : ℕ) : E n →ₐ[ℚ] E n := CliffordAlgebra.involute
private abbrev G (n : ℕ) := (P n).parityPiece
private abbrev eb (n : ℕ) := (Pi.basisFun ℚ (Fin (n + 1))).ExteriorAlgebra
private abbrev e (n : ℕ) : E n := eb n {0}

private abbrev flip (n : ℕ) : G n →ₐᵍ[ℚ] G n :=
  AlgHom.toParityGradedHom _ _ (P n) fun _ ↦ rfl

private theorem flip_e (n : ℕ) : P n (e n) = -e n := by
  simpa using ExteriorAlgebra.involute_basis (Pi.basisFun ℚ (Fin (n + 1))) {0}

private def odd (n : ℕ) : G n 1 :=
  ⟨e n, (AlgHom.mem_parityPiece_one (P n) (e n)).2 (flip_e n)⟩

private theorem swap_odd {n m : ℕ} (a : G n 1) (b : G m 1) :
    comm (G n) (G m) (a ᵍ⊗ₜ[ℚ] b) = -(b ᵍ⊗ₜ[ℚ] a : G m ᵍ⊗[ℚ] G n) := by
  rw [comm_coe_tmul_coe, one_mul, uzpow_one, Units.smul_def]
  simp

private abbrev input : G 0 ᵍ⊗[ℚ] G 1 := e 0 ᵍ⊗ₜ[ℚ] e 1
private abbrev swapped : G 1 ᵍ⊗[ℚ] G 0 := e 1 ᵍ⊗ₜ[ℚ] e 0

private theorem mapThenSwap : comm (G 0) (G 1) (map (flip 0) (flip 1) input) = -swapped := by
  rw [map_tmul]
  change comm (G 0) (G 1) (P 0 (e 0) ᵍ⊗ₜ[ℚ] P 1 (e 1)) = _
  rw [flip_e, flip_e]
  have hdouble : ((-e 0) ᵍ⊗ₜ[ℚ] (-e 1) : G 0 ᵍ⊗[ℚ] G 1) = input := by
    simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  rw [hdouble]
  exact swap_odd (odd 0) (odd 1)

private theorem swapThenMap : map (flip 1) (flip 0) (comm (G 0) (G 1) input) = -swapped := by
  change map (flip 1) (flip 0) (comm (G 0) (G 1) (odd 0 ᵍ⊗ₜ[ℚ] odd 1)) = _
  rw [swap_odd, map_neg, map_tmul]
  change -(P 1 (e 1) ᵍ⊗ₜ[ℚ] P 0 (e 0) : G 1 ᵍ⊗[ℚ] G 0) = _
  rw [flip_e, flip_e]
  simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

private def readCoeff : (G 1 ᵍ⊗[ℚ] G 0) →ₗ[ℚ] ℚ :=
  ((eb 1).tensorProduct (eb 0)).coord ({0}, {0}) ∘ₗ (of ℚ (G 1) (G 0)).symm.toLinearMap

private theorem read_swapped : readCoeff swapped = 1 := by
  change ((eb 1).tensorProduct (eb 0)).repr (e 1 ⊗ₜ[ℚ] e 0) ({0}, {0}) = 1
  simp

-- The ordinary swap would give coefficient `1`; each signed path gives `-1`.
example : readCoeff (comm (G 0) (G 1) (map (flip 0) (flip 1) input)) = -1 := by
  rw [mapThenSwap, map_neg, read_swapped]

example : readCoeff (map (flip 1) (flip 0) (comm (G 0) (G 1) input)) = -1 := by
  rw [swapThenMap, map_neg, read_swapped]

-- Each factor map is nonidentity at its selected generator.
example (n : ℕ) : flip n (e n) ≠ e n := by
  change P n (e n) ≠ e n
  rw [flip_e]
  intro h
  have h' := congrArg ((eb n).coord {0}) h
  have : (-1 : ℚ) = 1 := by simpa using h'
  norm_num at this

example : (comm (G 0) (G 1)).toAlgHom.comp (map (flip 0) (flip 1)) =
    (map (flip 1) (flip 0)).comp (comm (G 0) (G 1)).toAlgHom :=
  comm_comp_map (flip 0) (flip 1)

private abbrev basis2 := Pi.basisFun ℚ (Fin 2)

private def exchangeVector : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  basis2.constr ℚ fun i ↦ basis2 (Equiv.swap 0 1 i)

private def exchange : E 1 →ₐ[ℚ] E 1 := ExteriorAlgebra.map exchangeVector

private theorem exchange_commutes (x : E 1) : exchange (P 1 x) = P 1 (exchange x) := by
  have h : exchange.comp (P 1) = (P 1).comp exchange := by
    apply ExteriorAlgebra.hom_ext
    refine LinearMap.ext fun v ↦ ?_
    change exchange (P 1 (ExteriorAlgebra.ι ℚ v)) = P 1 (exchange (ExteriorAlgebra.ι ℚ v))
    have onGen (w : Fin 2 → ℚ) : P 1 (ExteriorAlgebra.ι ℚ w) = -ExteriorAlgebra.ι ℚ w :=
      CliffordAlgebra.involute_ι w
    simp only [exchange, onGen, map_neg, ExteriorAlgebra.map_apply_ι]
  exact DFunLike.congr_fun h x

private abbrev exchangeGraded : G 1 →ₐᵍ[ℚ] G 1 :=
  AlgHom.toParityGradedHom _ _ exchange exchange_commutes

private theorem singleton_basis (i : Fin 2) :
    eb 1 {i} = ExteriorAlgebra.ι ℚ (basis2 i) := by
  have hcard : ({i} : Finset (Fin 2)).card = 1 := Finset.card_singleton i
  have hi : ({i} : Finset (Fin 2)).orderEmbOfFin hcard 0 = i :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {i} hcard 0)
  rw [ExteriorAlgebra.basis_apply_ofCard basis2 hcard]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, hi]

private abbrev moved := eb 1 ({1} : Finset (Fin 2))

private theorem exchange_e : exchange (e 1) = moved := by
  change exchange (eb 1 {(0 : Fin 2)}) = eb 1 {(1 : Fin 2)}
  rw [singleton_basis 0, singleton_basis 1, exchange, ExteriorAlgebra.map_apply_ι]
  unfold exchangeVector
  rw [Module.Basis.constr_basis, Equiv.swap_apply_left]

private def movedOdd : G 1 1 :=
  ⟨moved, by
    rw [← exchange_e]
    exact exchangeGraded.map_mem (odd 1).property⟩

private abbrev movedTensor : G 1 ᵍ⊗[ℚ] G 0 := moved ᵍ⊗ₜ[ℚ] e 0

private theorem asymmetricMapThenSwap :
    comm (G 0) (G 1) (map (flip 0) exchangeGraded input) = movedTensor := by
  rw [map_tmul]
  change comm (G 0) (G 1) (P 0 (e 0) ᵍ⊗ₜ[ℚ] exchange (e 1)) = _
  rw [flip_e, exchange_e]
  calc
    _ = -(moved ᵍ⊗ₜ[ℚ] (-e 0) : G 1 ᵍ⊗[ℚ] G 0) := swap_odd (-odd 0) movedOdd
    _ = movedTensor := by simp [GradedTensorProduct.tmul, TensorProduct.tmul_neg]

private theorem asymmetricSwapThenMap :
    map exchangeGraded (flip 0) (comm (G 0) (G 1) input) = movedTensor := by
  change map exchangeGraded (flip 0) (comm (G 0) (G 1) (odd 0 ᵍ⊗ₜ[ℚ] odd 1)) = _
  rw [swap_odd, map_neg, map_tmul]
  change -(exchange (e 1) ᵍ⊗ₜ[ℚ] P 0 (e 0) : G 1 ᵍ⊗[ℚ] G 0) = _
  rw [exchange_e, flip_e]
  simp [GradedTensorProduct.tmul, TensorProduct.tmul_neg]

private def movedCoeff : (G 1 ᵍ⊗[ℚ] G 0) →ₗ[ℚ] ℚ :=
  ((eb 1).tensorProduct (eb 0)).coord ({1}, {0}) ∘ₗ (of ℚ (G 1) (G 0)).symm.toLinearMap

private theorem moved_support : (movedCoeff movedTensor, readCoeff movedTensor) = (1, 0) := by
  change (((eb 1).tensorProduct (eb 0)).repr (moved ⊗ₜ[ℚ] e 0) ({1}, {0}),
    ((eb 1).tensorProduct (eb 0)).repr (moved ⊗ₜ[ℚ] e 0) ({0}, {0})) = (1, 0)
  have h : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  simp [h.symm]

-- Losing the generator permutation leaves support at the old coordinate. Losing the
-- first-factor involution instead reverses the coefficient at the moved coordinate.
example :
    let out := comm (G 0) (G 1) (map (flip 0) exchangeGraded input)
    (movedCoeff out, readCoeff out) = (1, 0) := by
  dsimp only
  rw [asymmetricMapThenSwap, moved_support]

example :
    let out := map exchangeGraded (flip 0) (comm (G 0) (G 1) input)
    (movedCoeff out, readCoeff out) = (1, 0) := by
  dsimp only
  rw [asymmetricSwapThenMap, moved_support]

private def retainVector : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  basis2.constr ℚ fun i ↦ if i = 0 then basis2 0 else 0

private def retain : E 1 →ₐ[ℚ] E 1 := ExteriorAlgebra.map retainVector

private theorem retain_commutes (x : E 1) : retain (P 1 x) = P 1 (retain x) := by
  have h : retain.comp (P 1) = (P 1).comp retain := by
    apply ExteriorAlgebra.hom_ext
    refine LinearMap.ext fun v ↦ ?_
    change retain (P 1 (ExteriorAlgebra.ι ℚ v)) = P 1 (retain (ExteriorAlgebra.ι ℚ v))
    have onGen (w : Fin 2 → ℚ) : P 1 (ExteriorAlgebra.ι ℚ w) = -ExteriorAlgebra.ι ℚ w :=
      CliffordAlgebra.involute_ι w
    simp only [retain, onGen, map_neg, ExteriorAlgebra.map_apply_ι]
  exact DFunLike.congr_fun h x

private abbrev retainGraded : G 1 →ₐᵍ[ℚ] G 1 :=
  AlgHom.toParityGradedHom _ _ retain retain_commutes

private theorem retain_e : retain (e 1) = e 1 := by
  change retain (eb 1 {(0 : Fin 2)}) = eb 1 {0}
  rw [singleton_basis, retain, ExteriorAlgebra.map_apply_ι, retainVector,
    Module.Basis.constr_basis, ite_eq_left rfl]

private theorem retain_moved : retain moved = 0 := by
  change retain (eb 1 {(1 : Fin 2)}) = 0
  rw [singleton_basis, retain, ExteriorAlgebra.map_apply_ι, retainVector,
    Module.Basis.constr_basis, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), map_zero]

private abbrev pairInput : G 1 ᵍ⊗[ℚ] G 1 :=
  (e 1 ᵍ⊗ₜ[ℚ] e 1 : G 1 ᵍ⊗[ℚ] G 1) + (e 1 ᵍ⊗ₜ[ℚ] moved : G 1 ᵍ⊗[ℚ] G 1)

private abbrev keptTensor : G 1 ᵍ⊗[ℚ] G 1 := e 1 ᵍ⊗ₜ[ℚ] moved

private theorem retainAfterMap :
    comm (G 1) (G 1) (map exchangeGraded retainGraded pairInput) = -keptTensor := by
  have h : map exchangeGraded retainGraded pairInput =
      (moved ᵍ⊗ₜ[ℚ] e 1 : G 1 ᵍ⊗[ℚ] G 1) := by
    unfold pairInput
    rw [map_add, map_tmul, map_tmul]
    change (exchange (e 1) ᵍ⊗ₜ[ℚ] retain (e 1) : G 1 ᵍ⊗[ℚ] G 1) +
      (exchange (e 1) ᵍ⊗ₜ[ℚ] retain moved : G 1 ᵍ⊗[ℚ] G 1) = _
    rw [exchange_e, retain_e, retain_moved]
    simp [GradedTensorProduct.tmul]
  rw [h]
  exact swap_odd movedOdd (odd 1)

private theorem retainAfterSwap :
    map retainGraded exchangeGraded (comm (G 1) (G 1) pairInput) = -keptTensor := by
  change map retainGraded exchangeGraded
    (comm (G 1) (G 1) ((odd 1 ᵍ⊗ₜ[ℚ] odd 1 : G 1 ᵍ⊗[ℚ] G 1) +
      (odd 1 ᵍ⊗ₜ[ℚ] movedOdd : G 1 ᵍ⊗[ℚ] G 1))) = _
  rw [map_add, swap_odd (odd 1) (odd 1), swap_odd (odd 1) movedOdd,
    map_add, map_neg, map_neg, map_tmul, map_tmul]
  change -(retain (e 1) ᵍ⊗ₜ[ℚ] exchange (e 1) : G 1 ᵍ⊗[ℚ] G 1) +
    -(retain moved ᵍ⊗ₜ[ℚ] exchange (e 1) : G 1 ᵍ⊗[ℚ] G 1) = _
  rw [retain_e, exchange_e, retain_moved]
  simp [keptTensor, GradedTensorProduct.tmul]

private def readPair (i j : Fin 2) : (G 1 ᵍ⊗[ℚ] G 1) →ₗ[ℚ] ℚ :=
  ((eb 1).tensorProduct (eb 1)).coord ({i}, {j}) ∘ₗ (of ℚ (G 1) (G 1)).symm.toLinearMap

-- The second input summand has live support before the square. After the square only
-- the moved first summand survives, with the odd–odd sign.
example : readPair 0 1 pairInput = 1 ∧
    (let out := comm (G 1) (G 1) (map exchangeGraded retainGraded pairInput)
     (readPair 0 1 out, readPair 1 1 out) = (-1, 0)) ∧
    (let out := map retainGraded exchangeGraded (comm (G 1) (G 1) pairInput)
     (readPair 0 1 out, readPair 1 1 out) = (-1, 0)) ∧
    (comm (G 1) (G 1)).toAlgHom.comp (map exchangeGraded retainGraded) =
      (map retainGraded exchangeGraded).comp (comm (G 1) (G 1)).toAlgHom := by
  have same : readPair 0 1 keptTensor = 1 := by
    change ((eb 1).tensorProduct (eb 1)).repr (e 1 ⊗ₜ[ℚ] moved) ({0}, {1}) = 1
    simp
  have other : readPair 1 1 keptTensor = 0 := by
    change ((eb 1).tensorProduct (eb 1)).repr (e 1 ⊗ₜ[ℚ] moved) ({1}, {1}) = 0
    simp
  refine ⟨?_, ?_, ?_, comm_comp_map exchangeGraded retainGraded⟩
  · rw [show pairInput = (_ : G 1 ᵍ⊗[ℚ] G 1) + keptTensor from rfl, map_add, same]
    change ((eb 1).tensorProduct (eb 1)).repr (e 1 ⊗ₜ[ℚ] e 1) ({0}, {1}) + 1 = 1
    simp
  · dsimp only
    rw [retainAfterMap, map_neg, map_neg, same, other, neg_zero]
  · dsimp only
    rw [retainAfterSwap, map_neg, map_neg, same, other, neg_zero]

end MathlibExtTest.GradedTensorCommNaturality
