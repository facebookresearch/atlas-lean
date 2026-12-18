/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.NCPoly

namespace Cslib.Complexity.Classes

open MetaMathlibExt.BitstringEncoding

/-- A promise problem in NC(poly) has disjoint yes and no sets: the circuit cannot both accept
and reject the same input. -/
example {Yes No : Set (List Bool)} (h : (Yes, No) ∈ NCPoly) : Disjoint Yes No := by
  obtain ⟨p, q, C, -, hC⟩ := (mem_NCPoly Yes No).1 h
  refine Set.disjoint_left.2 fun x hY hN => ?_
  obtain ⟨-, -, -, -, -, hx⟩ := hC x.length
  exact (hx x rfl).2 hN ((hx x rfl).1 hY)

/-- Shrinking the promise keeps a problem in NC(poly): no condition is imposed outside the yes
and no sets, so the same circuit family decides any smaller pair. -/
example {Yes No Yes' No' : Set (List Bool)} (h : (Yes, No) ∈ NCPoly) (hY : Yes' ⊆ Yes)
    (hN : No' ⊆ No) : (Yes', No') ∈ NCPoly := by
  obtain ⟨p, q, C, hU, hC⟩ := (mem_NCPoly Yes No).1 h
  refine (mem_NCPoly Yes' No').2 ⟨p, q, C, hU, fun n => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, hx⟩ := hC n
  exact ⟨h1, h2, h3, h4, h5, fun x hx' =>
    ⟨fun hy => (hx x hx').1 (hY hy), fun hn => (hx x hx').2 (hN hn)⟩⟩

private theorem log_bound_le_poly (c m : ℕ) :
    c * Nat.log 2 (m + 1) + c ≤ m ^ (3 * c + 1) + (3 * c + 1) := by
  have hlog : Nat.log 2 (m + 1) ≤ m + 1 := Nat.log_le_self 2 (m + 1)
  have h1 : c * Nat.log 2 (m + 1) ≤ c * (m + 1) := Nat.mul_le_mul_left c hlog
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have h2 : c * (m + 1) ≤ c * 2 := Nat.mul_le_mul_left c (by omega)
    omega
  · have hpow : 2 ^ (3 * c) ≤ m ^ (3 * c) := Nat.pow_le_pow_left hm _
    have hlt : 3 * c < 2 ^ (3 * c) := Nat.lt_two_pow_self
    have hm' : m ^ (3 * c + 1) = m * m ^ (3 * c) := by ring
    have : m * (3 * c) ≤ m * m ^ (3 * c) := Nat.mul_le_mul_left m (by omega)
    nlinarith

/-- Every log-space computable function is polynomial-space computable. -/
example (f : List Bool → List Bool) (h : LogSpaceComputable f) : PolySpaceComputable f := by
  obtain ⟨c, t, h⟩ := h
  exact ⟨3 * c + 1, t,
    Turing.MultiTapeTM.ComputableInTimeAndSpace.mono h (fun _ => le_rfl)
      fun a => log_bound_le_poly c _⟩

/-- A family whose gate counts and gate descriptions come from polynomial-space computable
functions is polynomial-space uniform, by definition. -/
example (C : (n : ℕ) → List (ACGate n)) (size desc : List Bool → List Bool)
    (hsize : PolySpaceComputable size) (hdesc : PolySpaceComputable desc)
    (hs : ∀ n, bitDecode (size (List.replicate n true)) = some (C n).length)
    (hd : ∀ n j (hj : j < (C n).length),
      bitDecode (desc (bitEncode ((List.replicate n true, j) : List Bool × ℕ))) =
        some (acGateToPair ((C n)[j]'hj))) :
    PolySpaceUniformCircuitFamily C :=
  ⟨⟨size, hsize, hs⟩, desc, hdesc, hd⟩

end Cslib.Complexity.Classes
