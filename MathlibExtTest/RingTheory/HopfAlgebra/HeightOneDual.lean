/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.HopfAlgebra.HeightOneDual.Coordinates
import Mathlib.Tactic

noncomputable section
open AdjoinRoot.HeightOne Coalgebra Polynomial
open scoped TensorProduct
namespace HeightOneTests
private instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
attribute [local instance] AdjoinRoot.HeightOne.hopf AdjoinRoot.HeightOne.cocomm

-- Distinguish the marked identification from the unweighted identification of a basis with
-- its dual: in characteristic five, the last monomial pairs to 4! = -1, not to one.
local notation "F" => ZMod 5
local notation "A" => AdjoinRoot ((X : F[X]) ^ 5)
local notation "z" => AdjoinRoot.root ((X : F[X]) ^ 5)
local notation "d" => reader F 5
local notation "e" => selfDual F 5

example : e (z ^ 4) (z ^ 4) = (4 : F) :=
  (monomial_pair F 5 (4 : Fin 5) 4).trans (by decide)
example : e (z ^ 4) (z ^ 2) = (0 : F) :=
  (monomial_pair F 5 (4 : Fin 5) 2).trans (by decide)
example : d 2 * d 2 = (1 : F) • d 4 := (reader_mul F 5 2 2).trans
  (congrArg (· • d 4) (by decide : ((4 : ℕ).choose 2 : F) = 1))
example : d 2 * d 3 = 0 := by rw [reader_mul]; norm_num [reader]
example : d 1 ^ 5 = 0 := reader_nil F 5
example : d 1 ^ 4 ≠ 0 := by
  intro h
  have eq := congrArg (fun f : CartierDual F A => f (z ^ 4)) h
  rw [reader_one_pow] at eq
  change ((4 : ℕ).factorial : F) * d 4 (z ^ 4) = 0 at eq
  rw [reader_power] at eq; norm_num at eq; exact (by decide : (24 : F) ≠ 0) eq
example : (basis F 5).repr ((selfDual F 5).symm (d 2)) (2 : Fin 5) = (3 : F) := by
  rw [inverse_coeff, reader_power]; apply (div_eq_iff (factorial_ne F 5 2)).mpr; decide
example : e (1 + z ^ 2) (z + z ^ 2) = (2 : F) := by
  rw [map_add e]; change e 1 (z + z ^ 2) + e (z ^ 2) (z + z ^ 2) = _
  rw [map_add, map_add, map_one, ← reader_zero, selfDual_power]
  have hz (i : ℕ) : d i z = if i = 1 then 1 else 0 := by simpa using reader_power F 5 i 1
  change d 0 z + d 0 (z ^ 2) + (((2 : ℕ).factorial : F) * d 2 z + _ * d 2 (z ^ 2)) = _
  rw [hz, hz, reader_power, reader_power]; decide
example : (selfDual F 5).symm (e z) = z := (selfDual F 5).symm_apply_apply _
example : Bialgebra.comulAlgHom F (CartierDual F A) (d 1) =
    d 1 ⊗ₜ[F] (1 : CartierDual F A) + (1 : CartierDual F A) ⊗ₜ[F] d 1 := comul_reader F 5
example (x : A) : e (HopfAlgebra.antipode F x) = HopfAlgebra.antipode F (e x) :=
  selfDual_antipode F 5 x

example : HopfAlgebra.antipode F (e z) z = (4 : F) := by
  rw [← selfDual_antipode, antipode_t, map_neg, selfDual_t]
  change -(d 1 z) = _
  have h : d 1 z = 1 := by simpa using reader_power F 5 1 1
  rw [h]; decide

-- In characteristic two the primitive relation and the marked isomorphism still hold.
local notation "t₂" => AdjoinRoot.root ((X : (ZMod 2)[X]) ^ 2)
example : selfDual (ZMod 2) 2 t₂ t₂ = 1 := by
  simpa using monomial_pair (ZMod 2) 2 (1 : Fin 2) 1
example : reader (ZMod 2) 2 1 ^ 2 = 0 := reader_nil (ZMod 2) 2

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
local notation "H" => AdjoinRoot ((X : K[X]) ^ p)
local notation "x₀" => AdjoinRoot.root ((X : K[X]) ^ p)
local notation "P" => AdjoinRoot ((X : (ZMod p)[X]) ^ p)
example (x y : H) : selfDual K p x y = selfDual K p y x := pairing_comm K p x y
example (g : CartierDual K H) (i : Fin p) :
    (basis K p).repr ((selfDual K p).symm g) i = g (x₀ ^ i.val) / (i.val.factorial : K) :=
  inverse_coeff K p g i
example : Nonempty (P ≃ₐc[ZMod p] CartierDual (ZMod p) P) :=
  ⟨(primeField p).choose⟩

example (f : H →ₐc[K] CartierDual K H)
    (h : f x₀ = reader K p 1) : f = markedMap K p := unique_marked K p f h

end HeightOneTests
