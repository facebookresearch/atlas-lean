/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.NormNum

/-! # Compatible seventh-power Fermat congruences at seven -/

namespace MetaMathlibExt
open Polynomial PadicInt

/-- **The seventh-power Fermat congruence has unit solutions at every power of seven.**
Starting with $1^7+30^7\equiv31^7\pmod{49}$, one may keep the two summands fixed and
obtain every right-hand residue from a single seven-adic unit congruent to $31$ modulo $49$.
The residual at $31$ has order five and the derivative there has order one.

Source: K. Conrad, [*Fermat’s last theorem for regular primes*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/fltreg.pdf),
p. 4, paragraph between Cases I and II. The fixed coordinates, compatible lift, and valuation
certificate are derived here. -/
public theorem seventh_power_fermat_unit_solutions_all_seven_powers :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (1 : ZMod 49) + 30 ^ 7 = 31 ^ 7 ∧
    (7 ^ 5 : ℤ) ∣ 31 ^ 7 - 30 ^ 7 - 1 ∧ ¬(7 ^ 6 : ℤ) ∣ 31 ^ 7 - 30 ^ 7 - 1 ∧
    (7 : ℤ) ∣ 7 * 31 ^ 6 ∧ ¬(49 : ℤ) ∣ 7 * 31 ^ 6 ∧
    ∃ z : ℤ_[7], IsUnit z ∧ 1 + 30 ^ 7 = z ^ 7 ∧ toZModPow 2 z = 31 ∧
      ∀ m : ℕ, 1 + (30 : ZMod (7 ^ m)) ^ 7 = (toZModPow m z) ^ 7 ∧
        IsUnit (30 : ZMod (7 ^ m)) ∧ IsUnit (toZModPow m z) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : ℤ[X] := X^7-(1+30^7)
  have E (x : ℤ_[7]) : P.aeval x=x^7-(1+30^7) := by simp [P,map_ofNat]
  have D : P.derivative.aeval (31:ℤ_[7])=7*31^6 := by norm_num [P,map_ofNat]
  have seven : ‖(7:ℤ_[7])‖=1/7 := by simpa using norm_p (p:=7)
  have norm31 : ‖(31:ℤ_[7])‖=1 := norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 31)
  have U : ‖(335730:ℤ_[7])‖=1 := norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 335730)
  have G : ‖(P.derivative.aeval (31:ℤ_[7]))‖=1/7 := by rw [D,norm_mul,norm_pow,norm31,seven]; ring
  obtain ⟨z,hz,L,_,_⟩ := hensels_lemma (F:=P) (a:=31) (by
    rw [E,G,show (31:ℤ_[7])^7-(1+30^7)=7^5*335730 by norm_num,norm_mul,norm_pow,seven,U]; norm_num)
  rw [G] at L; rw [E,sub_eq_zero] at hz
  have window := (norm_le_pow_iff_norm_lt_pow_add_one (z-31) (-2)).mpr (by norm_num; exact L)
  have I : z-31 ∈ Ideal.span {(((7:ℕ):ℤ_[7])^2)} := (norm_le_pow_iff_mem_span_pow _ 2).mp window
  rw [← ker_toZModPow,RingHom.mem_ker,map_sub,map_ofNat,sub_eq_zero] at I
  have Z : IsUnit z := by
    have H : ‖z-31‖≠‖(31:ℤ_[7])‖ := by rw [norm31]; linarith
    have V := norm_add_eq_max_of_ne H; rw [sub_add_cancel,norm31,max_eq_right (by linarith)] at V
    exact PadicInt.isUnit_iff.mpr V
  have A : IsUnit (30:ℤ_[7]) := PadicInt.isUnit_iff.mpr
    (norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 30))
  refine ⟨by decide,by decide,by decide,by decide,by decide,z,Z,hz.symm,I,?_⟩
  intro m; refine ⟨?_,by simpa only [map_ofNat] using A.map (toZModPow m),Z.map _⟩
  simpa only [map_add,map_one,map_ofNat,map_pow] using congrArg (toZModPow m) hz.symm

end MetaMathlibExt
