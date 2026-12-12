/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Cubing an odd half-integral Pell unit -/

namespace MetaMathlibExt

private lemma oddSq {z : ℤ} (h : Odd z) : (z : ZMod 8)^2 = 1 := by
  obtain ⟨a,rfl⟩ := h; push_cast
  exact (show ∀ x : ZMod 8, (2*x+1)^2=1 by decide +kernel) a

/-- **The cube of an odd half-integral Pell unit has integral coordinates.**
For odd $t,u$ satisfying $t^2-mu^2=4s$ with $s=\pm1$, the radicand is $5$ modulo $8$.
The coefficients of $((t+u\sqrt m)/2)^3$ in the basis $1,\sqrt m$ are the two displayed
integers, and their Pell norm is $s$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf),
§3.1, pp. 35–36. -/
public theorem odd_half_integral_pell_unit_cube {K : Type*} [Field K] [CharZero K]
    (m t u s : ℤ) (_hm : 0 < m) (ht : Odd t) (hu : Odd u) (hs : s = 1 ∨ s = -1)
    (h : t ^ 2 - m * u ^ 2 = 4 * s) (θ : K) (hθ : θ ^ 2 = m) :
    let A : ℤ := t * (t ^ 2 + 3 * m * u ^ 2) / 8
    let B : ℤ := u * (3 * t ^ 2 + m * u ^ 2) / 8
    m % 8 = 5 ∧ ((t + u * θ) / 2) ^ 3 = (A : K) + B * θ ∧ A ^ 2 - m * B ^ 2 = s := by
  dsimp only
  have M := congrArg (fun z : ℤ ↦ (z : ZMod 8)) h
  push_cast at M; rw [oddSq ht,oddSq hu,mul_one] at M
  have mm : (m : ZMod 8) = 5 := by
    rcases hs with rfl | rfl
    · exact (show ∀ a : ZMod 8, 1-a=4*(1:ℤ) → a=5 by decide +kernel) m M
    · exact (show ∀ a : ZMod 8, 1-a=4*((-1:ℤ):ZMod 8) → a=5 by decide +kernel) m M
  have ht' : 8 ∣ t*(t^2+3*m*u^2) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp; push_cast; rw [oddSq ht,oddSq hu,mm]
    rw [show (1+3*5*1 : ZMod 8)=0 by decide,mul_zero]
  have hu' : 8 ∣ u*(3*t^2+m*u^2) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp; push_cast; rw [oddSq ht,oddSq hu,mm]
    rw [show (3*1+5*1 : ZMod 8)=0 by decide,mul_zero]
  let A := t*(t^2+3*m*u^2)/8; let B := u*(3*t^2+m*u^2)/8
  have ea : 8*A = t*(t^2+3*m*u^2) := Int.mul_ediv_cancel' ht'
  have eb : 8*B = u*(3*t^2+m*u^2) := Int.mul_ediv_cancel' hu'
  refine ⟨?_,?_,?_⟩
  · have E : (m : ZMod 8) = ((5 : ℤ) : ZMod 8) := mm
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub m 5 8).mp E; omega
  · have E := congrArg (fun z : ℤ ↦ (z:K)) ea; have G := congrArg (fun z : ℤ ↦ (z:K)) eb
    push_cast at E G; change ((t+u*θ)/2)^3 = (A:K)+B*θ; field_simp
    linear_combination (norm := ring) -E - θ*G + (3*t*u^2+u^3*θ)*hθ
  · change A^2-m*B^2=s
    have en : (8*A)^2-m*(8*B)^2 = (t^2-m*u^2)^3 := by rw [ea,eb]; ring
    rw [h] at en; rcases hs with rfl | rfl <;> nlinarith

end MetaMathlibExt
