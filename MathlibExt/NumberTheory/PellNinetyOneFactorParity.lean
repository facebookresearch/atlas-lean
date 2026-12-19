/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Pell
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open Pell

/-- The least positive nontrivial solution for radicand 91. -/
public def lemmermeyerPell91 : Solution₁ 91 := Solution₁.mk 1574 165 (by decide)

private lemma least91 : IsFundamental lemmermeyerPell91 := by
  refine ⟨by decide,by decide,?_⟩
  intro b hx
  change 1574 ≤ b.x
  by_contra! h
  have hy : b.y.natAbs < 165 := by
    have he := b.prop
    have hs : b.x^2 < 1574^2 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0<1574+b.x by omega)]
    have hsq : ((b.y.natAbs : ℤ)^2) = b.y^2 := by simp [sq_abs]
    by_contra! e; have h' : (165:ℤ) ≤ b.y.natAbs := by exact_mod_cast e
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℤ)≤165) h']
  have test : ∀ y : Fin 165, y.val≠0 → ¬IsSquare (1+91*y.val^2) := by decide +kernel
  apply test ⟨_,hy⟩ (by simpa using b.y_ne_zero_of_one_lt_x hx)
  refine ⟨b.x.natAbs,?_⟩
  zify
  simpa [Int.natCast_natAbs,← pow_two,sq_abs] using b.prop_x.symm

private lemma residue (k : ℕ) : (((lemmermeyerPell91^k).x : ℤ) : ZMod 91) = 27^k := by
  induction k with
  | zero => simp [Solution₁.x_one]
  | succ k ih =>
    rw [pow_succ,Solution₁.x_mul]; push_cast
    rw [ih]; change 27^k*(1574 : ZMod 91)+91*_ = _
    rw [show (1574 : ZMod 91)=27 by decide,show (91 : ZMod 91)=0 by decide,
      zero_mul,add_zero,pow_succ]

private lemma gcd_mod {x r : ℤ} (h : (x : ZMod 91) = (r : ZMod 91)) :
    Int.gcd 91 x = Int.gcd 91 r := by
  rw [Int.gcd_comm 91 x,Int.gcd_comm 91 r,← Int.gcd_emod x 91,← Int.gcd_emod r 91]
  rw [show x%91=r%91 from (ZMod.intCast_eq_intCast_iff ..).mp h]

/-- **Odd powers of the fundamental Pell unit split 91, and even powers do not.**
Let $x_k+y_k\sqrt{91}=(1574+165\sqrt{91})^k$, where $1574+165\sqrt{91}$ is the fundamental solution
of $x^2-91y^2=1$. Then $(\gcd(91,x_k-1),\gcd(91,x_k+1))$ is $(13,7)$ for odd $k$ and $(91,1)$ for
even $k$, including $k=0$.

Source: Franz Lemmermeyer, *Algebraic Number Theory*, Bilkent, Fall 2006, §3.5, p. 44,
<http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf#page=44>. The fundamental unit and
the first gcd at exponent one are printed; the classification for all powers is derived. -/
public theorem pell_ninety_one_factor_parity :
    IsFundamental lemmermeyerPell91 ∧
    ∀ k : ℕ, let x := (lemmermeyerPell91^k).x
      (Int.gcd 91 (x-1),Int.gcd 91 (x+1)) = if Odd k then (13,7) else (91,1) := by
  refine ⟨least91,fun k ↦ ?_⟩
  dsimp only
  rcases Nat.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩
  · have hx := residue (j+j)
    rw [show (27 : ZMod 91)^(j+j)=1 by
      rw [← two_mul,pow_mul,show (27 : ZMod 91)^2=1 by decide,one_pow]] at hx
    rw [ite_eq_right (by simp : ¬Odd (j+j)),gcd_mod (r := 0) (by push_cast; rw [hx]; norm_num),
      gcd_mod (x := (lemmermeyerPell91^(j+j)).x+1) (r := 2)
        (by push_cast; rw [hx]; norm_num)]; decide
  · have hx := residue (2*j+1)
    rw [show (27 : ZMod 91)^(2*j+1)=27 by
      rw [pow_succ,pow_mul,show (27 : ZMod 91)^2=1 by decide,one_pow,one_mul]] at hx
    rw [ite_eq_left (by simp : Odd (2*j+1)),gcd_mod (r := 26) (by push_cast; rw [hx]; decide),
      gcd_mod (x := (lemmermeyerPell91^(2*j+1)).x+1) (r := 28)
        (by push_cast; rw [hx]; decide)]; decide

end MetaMathlibExt
