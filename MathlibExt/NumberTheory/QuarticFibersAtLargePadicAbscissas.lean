/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Local points at a prescribed abscissa on a quartic fiber -/

namespace MetaMathlibExt
open Polynomial PadicInt

private lemma fiber (p : ℕ) [Fact p.Prime] (x a : ℚ_[p]) (hx : x ≠ 0)
    (h : ‖a / x ^ 4‖ < ‖(2 : ℚ_[p])‖ ^ 2) : ∃ y : ℚ_[p], y^2=x^4+a := by
  have d : ‖(2:ℚ_[p])‖≤1 := by exact_mod_cast Padic.norm_int_le_one (p:=p) 2
  have u : ‖a/x^4‖≤1 := by
    have b := mul_nonneg (norm_nonneg (2:ℚ_[p])) (sub_nonneg.mpr d); nlinarith
  let b : ℤ_[p] := ⟨a/x^4,u⟩
  let f : ℤ_[p][X] := X^2-C (1+b)
  have E (z : ℤ_[p]) : (aeval z) f=z^2-(1+b) := by simp [f]
  have D : (aeval 1) f.derivative=(2:ℤ_[p])  := by norm_num [f]
  obtain ⟨z,Z,_,_,_⟩ := hensels_lemma (F:=f) (a:=1) (by
    rw [E,D,one_pow,show (1:ℤ_[p])-(1+b)= -b by ring,norm_neg]; exact h)
  rw [E,sub_eq_zero] at Z
  have eq : (z:ℚ_[p])^2=1+a/x^4 := congrArg Subtype.val Z
  refine ⟨(z:ℚ_[p])*x^2,?_⟩; rw [mul_pow,eq]; field_simp

/-- **The quartic has a local point at each abscissa satisfying the prime-dependent bound.**
For an odd prime $p$ and $x, a \in \mathbb{Q}_p$ with $x \ne 0$ and $|a|_p < |x|_p^4$, there is
$y \in \mathbb{Q}_p$ with $y^2 = x^4 + a$. For $x, a \in \mathbb{Q}_2$ with $x \ne 0$ and
$8|a|_2 \le |x|_2^4$, there is $y \in \mathbb{Q}_2$ with $y^2 = x^4 + a$. Both bounds are sufficient
conditions. There is no $y \in \mathbb{Q}_3$ with $y^2 = 1^4 + 1$, and no $y \in \mathbb{Q}_2$ with
$y^2 = 1^4 + 4$; so, with $x = 1$, the bound cannot be relaxed to $|a|_3 \le |x|_3^4$ at $p = 3$, or
to $4|a|_2 \le |x|_2^4$ at $p = 2$.

Source: K. Conrad, [*Hensel’s lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf),
Examples 2.11 and 4.6, pp. 4, 7, for the two existence statements; Example 2.9, p. 4, with $u = 2$
and $p = 3$ (not read; unverified), and Theorem 4.5, p. 7, with $u = 5$ (not read; unverified), for
the two non-existence statements. The choice of the witnesses $x = 1$, $a = 1$ and $x = 1$, $a = 4$
is made here. -/
public theorem quartic_fibers_at_large_padic_abscissas :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ x a : ℚ_[p], x ≠ 0 → ‖a‖ < ‖x‖^4 →
      ∃ y : ℚ_[p], y^2=x^4+a) ∧
    (∀ x a : ℚ_[2], x ≠ 0 → 8*‖a‖ ≤ ‖x‖^4 → ∃ y : ℚ_[2], y^2=x^4+a) ∧
    (¬∃ y : ℚ_[3], y^2=(1:ℚ_[3])^4+1) ∧ ¬∃ y : ℚ_[2], y^2=(1:ℚ_[2])^4+4 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p hP ne x a hx ha
    apply fiber p x a hx; rw [norm_div,norm_pow]
    have C : p.Coprime 2 := (Nat.coprime_comm ..).mp (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro d; exact ne (((Nat.dvd_prime hP.out).mp d).resolve_left (by decide)).symm))
    have N : ‖(2:ℚ_[p])‖=1 := Padic.norm_natCast_eq_one_iff.mpr C
    rw [N,one_pow]; exact (div_lt_one (pow_pos (norm_pos_iff.mpr hx) _)).mpr ha
  · intro x a hx ha; apply fiber 2 x a hx
    rw [norm_div,norm_pow,show ‖(2:ℚ_[2])‖=1/2 by simpa using Padic.norm_p (p:=2)]
    apply (div_lt_iff₀ (pow_pos (norm_pos_iff.mpr hx) _)).mpr
    nlinarith [pow_pos (norm_pos_iff.mpr hx) 4]
  · rintro ⟨y,h⟩; norm_num at h
    have I := congrArg norm h; rw [norm_pow] at I
    have N : ‖(2:ℚ_[3])‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 2)
    let z : ℤ_[3] := ⟨y,by
      change ‖y‖≤1; rw [N] at I; by_contra! k; exact (one_lt_pow₀ k (by decide : 2≠0)).ne I.symm⟩
    have Z : z^2=2 := by apply Subtype.ext; exact h
    have J := congrArg (toZModPow (p:=3) 1) Z; rw [map_pow,map_ofNat] at J
    exact (by decide : ∀ x : ZMod 3, x^2≠2) _ J
  · rintro ⟨y,h⟩; norm_num at h
    have I := congrArg norm h; rw [norm_pow] at I
    have N : ‖(5:ℚ_[2])‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 2 5)
    let z : ℤ_[2] := ⟨y,by
      change ‖y‖≤1; rw [N] at I; by_contra! k; exact (one_lt_pow₀ k (by decide : 2≠0)).ne I.symm⟩
    have Z : z^2=5 := by apply Subtype.ext; exact h
    have J := congrArg (toZModPow (p:=2) 3) Z; rw [map_pow,map_ofNat] at J
    exact (by decide : ∀ x : ZMod 8, x^2≠5) _ J

end MetaMathlibExt
