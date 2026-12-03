/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.LocatedErasures

/-!
# Located errors: boundary cases, local matrix units, and unknown positions
-/

open scoped Matrix
open Matrix MathlibExt.QuantumInformation.Finite.KnillLaflamme
open Cslib.CodingTheory.CSS Cslib.CodingTheory.QuantumCode

namespace Cslib.CodingTheory.LocatedErasuresTest

local notation "Bits" n => Fin n → ZMod 2
local notation "Op" n => Matrix (Bits n) (Bits n) ℂ

-- Even a zero distance lower bound corrects the empty erasure, including on a nonzero code.
example : IsCorrectable (1 : Op 2) (fun E : locatedErrorSpace (∅ : Finset (Fin 2)) => (E : Op 2)) :=
  isCorrectable_locatedErrorSpace_of_distance (P := 1) (d := 0) (by simp) (by simp)
    (fun _ _ hw => by omega) ∅ (by decide)

private abbrev leftQ : Finset (Fin 2) := {0}
private abbrev leftIndex : leftQ := ⟨0, by decide⟩

-- The two Kraus operators |0⟩⟨j| of a reset are in the same located space. In particular the
-- recovery below does not get to see j. No Pauli is a rank-one lowering operator.
private noncomputable def resetKraus (j : ZMod 2) : Matrix (leftQ → ZMod 2) (leftQ → ZMod 2) ℂ :=
  Matrix.of fun u v => if u leftIndex = 0 ∧ v leftIndex = j then 1 else 0

example {P : Op 2} (hP : Pᴴ = P) (hPP : P * P = P) (hd : HasDistanceAtLeast P 2) :
    IsCorrectable P (fun j => onQubits leftQ (resetKraus j)) := by
  have h := isCorrectable_locatedErrorSpace_of_distance hP hPP hd leftQ (by decide)
  obtain ⟨N, R, hR, hall⟩ := h
  exact ⟨N, R, hR, fun r j => hall r ⟨_, onQubits_mem_locatedErrorSpace _ _⟩⟩

-- A non-Pauli matrix element flips the erased bit but never the spectator.
private abbrev bit (i : Fin 2) : Bits 2 := Pi.single i 1

example : onQubits leftQ (resetKraus 1) 0 (bit 0) = 1 ∧
    onQubits leftQ (resetKraus 1) (bit 1) (bit 0) = 0 := by
  have h0 : ∀ i ∉ leftQ, (0 : Bits 2) i = bit 0 i := by decide
  have h1 : ¬ ∀ i ∉ leftQ, bit 1 i = bit 0 i := by decide
  simp only [onQubits, Matrix.of_apply, ite_eq_left h0, ite_eq_right h1, and_true]
  norm_num [resetKraus, leftIndex, bit]

-- Distinct unknown one-site Pauli errors may have a two-site product.
example : pauliWeight (bit 0) 0 = 1 ∧ pauliWeight 0 (bit 1) = 1 ∧
    pauliWeight (bit 0) (bit 1) = 2 := by decide +kernel

example {P : Op 2} (hP : Pᴴ = P) (hPP : P * P = P)
    (h : IsCorrectable P (fun e : {e : (Bits 2) × (Bits 2) // pauliWeight e.1 e.2 ≤ 1} =>
      pauli e.1.1 e.1.2)) :
    IsCorrectable P (fun E : locatedErrorSpace (Finset.univ : Finset (Fin 2)) => (E : Op 2)) :=
  isCorrectable_two_mul_located_of_unknownErrors hP hPP h _ (by decide)

-- Not knowing the location is substantive: the full one-qubit code cannot simultaneously undo
-- the identity and a phase flip. The latter has opposite diagonal entries on its two basis states.
example : ¬ IsCorrectable (1 : Op 1)
    (fun e : {e : (Bits 1) × (Bits 1) // pauliWeight e.1 e.2 ≤ 1} => pauli e.1.1 e.1.2) := by
  intro h
  have hd := hasDistanceAtLeast_of_unknownErrors (P := (1 : Op 1)) (by simp) (by simp) h
  let z : Bits 1 := Pi.single 0 1
  obtain ⟨c, hc⟩ := hd 0 z (by decide +kernel)
  rw [Matrix.one_mul, Matrix.mul_one] at hc
  have hzero := congrArg (fun M : Op 1 => M 0 0) hc
  have hone := congrArg (fun M : Op 1 => M z z) hc
  simp [pauli, CSS.sign_zero] at hzero
  simp [pauli, z, single_dotProduct, CSS.sign_one] at hone
  have he : (1 : ℂ) = -1 := hzero.trans hone.symm
  norm_num at he

#print axioms isCorrectable_onQubits_of_distance
#print axioms isCorrectable_locatedErrorSpace_of_distance
#print axioms hasDistanceAtLeast_of_unknownErrors
#print axioms isCorrectable_two_mul_located_of_unknownErrors
#print axioms onQubits_mem_locatedErrorSpace

end Cslib.CodingTheory.LocatedErasuresTest
