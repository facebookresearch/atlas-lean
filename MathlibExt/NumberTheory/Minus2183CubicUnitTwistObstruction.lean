/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The unit-square obstruction for the cubic of discriminant minus 2183 -/

namespace MetaMathlibExt
open Polynomial
local instance m2cutoInst1 : Fact (Nat.Prime 5) := ⟨by decide⟩
private noncomputable abbrev P : ℤ[X] := X^3-X-9
private abbrev R := AdjoinRoot P
private noncomputable abbrev t : R := AdjoinRoot.root P

/-- **No signed unit twist of the marked cubic root is a square at discriminant minus 2183.**
For $t^3=t+9$ take $v=(t-2)^2/(t+1)$. Its reduction at $t=1$ modulo three is $2$;
at $t=3$ modulo five it is $-1$. Neither sign of $tv^n$ can be a square, for any integer
$n$. This is the local square-class obstruction in the nonprincipality proof.

Source: K. Conrad, [*Class group calculations*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgpex.pdf),
Example 3.5, (3.2) and pp. 7–8. The integral formulas for the unit and its inverse and the
all-exponent packaging are derived here. -/
public theorem minus_2183_cubic_unit_twist_obstruction :
    let f : ℤ[X] := X^3-X-9; let t := AdjoinRoot.root f
    ∃ v : (AdjoinRoot f)ˣ, (v : AdjoinRoot f)=t^2-5 ∧ (↑(v⁻¹):AdjoinRoot f)=16+9*t+4*t^2 ∧
      (v : AdjoinRoot f)*(t+1)=(t-2)^2 ∧ ¬IsSquare (v:AdjoinRoot f) ∧
      ∀ n : ℤ, ¬IsSquare (t*(↑(v^n):AdjoinRoot f)) ∧ ¬IsSquare (-(t*(↑(v^n):AdjoinRoot f))) := by
  have H : t^3-t-9=0 := by
    simpa only [P,map_sub,map_pow,map_ofNat,AdjoinRoot.mk_X] using (AdjoinRoot.mk_self (f:=P))
  let u := t^2-5; let w := 16+9*t+4*t^2
  have I : u*w=1 := by dsimp [u,w]; linear_combination (4*t+9)*H
  let v : Rˣ := ⟨u,w,I,(mul_comm w u).trans I⟩
  let m : R →+* ZMod 3 := AdjoinRoot.lift (Int.castRingHom _) 1 (by norm_num [P]; decide)
  let k : R →+* ZMod 5 := AdjoinRoot.lift (Int.castRingHom _) 3 (by norm_num [P]; decide)
  have mv : m (v:R)=2 := by
    change m (t^2-5)=2
    rw [map_sub,map_pow,map_ofNat,show m t=1 from AdjoinRoot.lift_root ..]; decide
  have kv : k (v:R)= -1 := by
    change k (t^2-5)= -1
    rw [map_sub,map_pow,map_ofNat,show k t=3 from AdjoinRoot.lift_root ..]; decide
  have J : ¬IsSquare (v:R) := by
    rintro ⟨a,A⟩; have E := congrArg m A; rw [map_mul,mv] at E
    exact (by decide : ∀ x : ZMod 3, (2:ZMod 3)≠x*x) _ E
  refine ⟨v,rfl,rfl,?_,J,?_⟩
  · change u*(t+1)=(t-2)^2; dsimp [u]; linear_combination H
  · intro n
    have N : k (↑(v^n):R)=1 ∨ k (↑(v^n):R)= -1 := by
      let e := Units.map k.toMonoidHom v
      have E : e^2=1 := by apply Units.ext; change k (v:R)^2=1; rw [kv]; ring
      have F : (e^n)^2=1 := by
        rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul]
        simpa using congrArg (fun u : (ZMod 5)ˣ ↦ u^n) E
      have A := congrArg Units.val F
      have K : k (↑(v^n):R)=(↑(e^n):ZMod 5) :=
        congrArg Units.val (map_zpow (Units.map k.toMonoidHom) v n)
      rw [K]; apply sq_eq_one_iff.mp; exact A
    have A : k t=3 := AdjoinRoot.lift_root ..
    constructor <;> rintro ⟨b,B⟩ <;> have E := congrArg k B <;>
      simp only [map_neg,map_mul,A] at E <;> rcases N with C|C <;> rw [C] at E <;>
      revert E <;> generalize k b=z <;> revert z <;> decide +kernel

end MetaMathlibExt
