/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestRelativeDriver
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestAssembly
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestRelativePrepBounds
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortWire

@[expose] public section

/-! # A polynomial input factor for the actual relative-search driver -/

namespace Cslib.Complexity.ClosestRelativeDriver

open Equiv Equiv.Perm Function _root_.Turing MetaMathlibExt.TM2Program
open Cslib.Complexity.ClosestAssembly (factor)
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open Cslib.Complexity.ClosestRelativePrepBounds

variable {b : Bool} {J A : Type} [DecidableEq J] [DecidableEq A]

/- The outer polynomial pays for reading the possibly larger relative-family representation,
not for inspecting exponentially many raw position assignments. -/
def coeff (C e : ℕ) : ℕ := C * 34^e + 4300

def power (e : ℕ) : ℕ := 3*e+7

set_option maxHeartbeats 1000000 in
/- If a concrete size solver has the two verified search factors, the complete canonical
relative driver has the required times on its actual relative tables. -/
theorem run_input_envelope (P : SizeSolver b J A) (C e : ℕ)
    (hCost : ∀ c r k, P.cost c r k ≤
      C * (c + r + k + 1) ^ e * (k * k + 1) ^ k * (8 * r ^ 2 + 1) ^ k)
    {n : ℕ} (p : Perm (Fin n)) (qs : List (Perm (Fin n))) (d : ℕ) :
    let L := (PermutationRelativeFamily.familyBits (p::qs)).length
    let rs := ClosestRelativePrep.filterFamily b p qs
    let r := ClosestRelativePrep.rad b d
    ∃ v S, RunLe (prog P) (coeff C e*(L+1)^(power e)*factor (64+power e) d)
      ⟨some (.prep (.family .copy)),false,initial (PermutationRelativeFamily.familyBits (p::qs)) d
        n⟩
      ⟨some .done,v,S⟩ ∧ S .output = [solveRelative b r rs] := by
  intro L rs r
  let U := L+d+1
  let R := (PermutationRelativeFamily.resultBits b p qs).length
  let c := (ClosestRelativePrep.sharedCtx (PermutationRelativeFamily.resultBits b p qs) (n+1)
    r).length
  let m := min (n+1) (2*r)+1
  let X := ((2*r)*(2*r)+1)^(2*r)
  let Y := (8*r^2+1)^(2*r)
  let t := C*(34*U^3)^e*X*Y
  have hU : 1 ≤ U := by dsimp [U]; omega
  have hR : r ≤ 2*d := by
    cases b
    · change d≤2*d
      omega
    · exact le_rfl
  have hn : n+1 ≤ L+1 := (anchored_input_bounds p qs).1
  have hC : c ≤ 30*U^3 := shared_context_length_le b p qs d
  have hU3 : U ≤ U^3 := by
    simpa only [pow_one] using (show U^1 ≤ U^3 from Nat.pow_le_pow_right hU (by omega))
  have hK (k : ℕ) (hk : k≤min (n+1) (2*r)) : k ≤ 2*r := hk.trans (min_le_right _ _)
  have hcost (k : ℕ) (hk : k ≤ min (n+1) (2*r)) : P.cost c r k ≤ t := by
    have h0 : k ≤ U := (hk.trans (min_le_left _ _)).trans (by dsimp [U]; omega)
    have hs : c+r+k+1 ≤ 34*U^3 := by
      have hr : r≤2*U := by dsimp [U]; omega
      have hp : 1≤U^3 := Nat.pow_pos (by omega)
      omega
    have hx : (k*k+1)^k ≤ X := by
      have hh := hK k hk
      exact (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul hh hh)) _).trans
        (Nat.pow_le_pow_right (by omega) hh)
    have hy : (8*r^2+1)^k ≤ Y := Nat.pow_le_pow_right (by omega) (hK k hk)
    exact (hCost c r k).trans (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hs _)) hx) hy)
  obtain ⟨v,S,hr,ho⟩ := run P p qs d t hcost
  refine ⟨v,S,hr.mono ?_,ho⟩
  have hpre : ClosestRelativePrep.time b (n+1) L qs.length R d ≤ 4227*U^7 := by
    exact preprocessing_time_le b p qs d
  have hcount : m ≤ 2*U := by
    have hmm := Nat.succ_le_succ (min_le_left (n+1) (2*r))
    dsimp [m,U] at *
    omega
  have hpow : m*X*Y ≤ factor 64 d := lazyRelative_nodes_le (n+1) d r hR
  have hloop : ClosestSizeLoop.time m t ≤ C*34^e * U^(3*e)*factor 64 d + 25*U^2 := by
    have hMain : m*t ≤ C*34^e * U^(3*e)*factor 64 d := by
      dsimp only [t]
      rw [mul_pow,←pow_mul]
      calc
        _ = C*34^e*U^(3*e)*(m*X*Y) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hpow
    have hExtra : m*(2*m+5)+m+2 ≤ 25*U^2 := by
      have hmu : m*(2*m+5) ≤ (2*U)*(2*(2*U)+5) :=
        Nat.mul_le_mul hcount (by omega)
      have hU2 : U≤U^2 := by
        simpa only [pow_one] using Nat.pow_le_pow_right hU (show 1≤2 by omega)
      have h1 : 1≤U^2 := Nat.pow_pos (by omega)
      calc
        _ ≤ (2*U)*(2*(2*U)+5)+2*U+2 := by omega
        _ = 8*U^2+12*U+2 := by ring
        _ ≤ _ := by omega
    unfold ClosestSizeLoop.time
    calc
      _ = m*t + (m*(2*m+5)+m+2) := by ring
      _ ≤ _ := Nat.add_le_add hMain hExtra
  have hF : 1≤factor 64 d := Nat.pow_pos (by omega)
  have hU2 : U^2≤U^7 := Nat.pow_le_pow_right hU (by omega)
  have hU7 : 1≤U^7 := Nat.pow_pos (by omega)
  have hSize : U^7≤U^(power e) := Nat.pow_le_pow_right hU (by unfold power; omega)
  have hTrialSize : U^(3*e)≤U^(power e) := Nat.pow_le_pow_right hU (by unfold power; omega)
  have hO : 4227*U^7 + 25*U^2 + 1 ≤ 4300*U^(power e) := by omega
  have hCtx : (PermutationTwoRadiusFilter.family rs).length = R := by
    dsimp only [R,rs]
    rw [ClosestRelativePrep.targetBits_eq]
  rw [hCtx]
  calc
    _ ≤ 4227*U^7 + (C*34^e*U^(3*e)*factor 64 d+25*U^2) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add hpre hloop) _
    _ = C*34^e*U^(3*e)*factor 64 d + (4227*U^7+25*U^2+1) := by ring
    _ ≤ C*34^e*U^(power e)*factor 64 d + (4300*U^(power e))*factor 64 d := by
      apply Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hTrialSize))
      exact hO.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4300*U^(power e)) hF)
    _ = coeff C e*(U^(power e)*factor 64 d) := by unfold coeff; ring
    _ ≤ coeff C e*((L+1)^(power e)*factor (64+power e) d) :=
      Nat.mul_le_mul_left _ (absorb_parameter_poly L d (power e) 64)
    _ = _ := by rw [Nat.mul_assoc]

end Cslib.Complexity.ClosestRelativeDriver
