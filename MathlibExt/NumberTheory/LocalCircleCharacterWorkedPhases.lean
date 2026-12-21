/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.Ring

/-! # Worked phases of standard local circle characters

The theorem evaluates finite-residue characters of `ℤ_[p]` at specified integral inputs.

Context, not proved here: on the lattice $p^{-n}\mathbb Z_p$ of $\mathbb Q_p$ a point is
$u/p^n$ with $u\in\mathbb Z_p$, and the standard character of $\mathbb Q_p$ pulls back along
$u\mapsto u/p^n$ to $\psi_{p,n}$. For instance at $p=5$ the representative $u$ with $2u=21$
gives $u/25=21/50$, the rational point of the source's example.
-/

namespace MetaMathlibExt
open PadicInt Complex Polynomial

private lemma ratio (p a b : ℕ) [Fact p.Prime] (h : p.Coprime b) :
    ∃ u : ℤ_[p], b*u=a := by
  obtain ⟨w,W⟩ := isUnit_iff.mpr (norm_natCast_eq_one_iff.mpr h)
  exact ⟨(w⁻¹:ℤ_[p]ˣ)*a,by rw [← W,← mul_assoc,w.mul_inv,one_mul]⟩

/-- **Finite-residue phases of standard circle characters at specified inputs.**
For a prime $p$ and $n\ge0$ let $\psi_{p,n}:\mathbb Z_p\to S^1$ be reduction
$\mathbb Z_p\to\mathbb Z/p^n\mathbb Z$ followed by `ZMod.toCircle`, so
$\psi_{p,n}(u)=e(v/p^n)$, where $v\in\{0,\dots,p^n-1\}$ is the residue of $u$ and
$e(t)=\exp(2\pi i t)$. Then some $u\in\mathbb Z_2$ with $25u=21$ has $\psi_{2,1}(u)=-1$;
some $u\in\mathbb Z_3$ with $50u=21$ has $\psi_{3,0}(u)=1$; some $u\in\mathbb Z_5$ with
$2u=21$ has $\psi_{5,2}(u)=e(23/25)$ and $\psi_{5,2}(uy)=e(7/25)$ for every
$y\in\mathbb Z_5$ with $y\equiv9\pmod{25}$; some $a\in\mathbb Z_7$ has $a^2=2$ and
$a\equiv3\pmod 7$; and every such $a$ satisfies $a\equiv108\pmod{343}$ and
$\psi_{7,3}(a)=e(108/343)$.

Source: K. Conrad, [*The character group of Q*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/characterQ.pdf),
Examples 2.3, 2.4 and 2.6, pp. 4–5. -/
public theorem local_circle_character_worked_phases :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let e (t : ℚ) := Complex.exp (2 * Real.pi * I * t)
    let ψ (p n : ℕ) [Fact p.Prime] : AddChar ℤ_[p] Circle :=
      ZMod.toCircle.compAddMonoidHom (toZModPow n).toAddMonoidHom
    (∃ u : ℤ_[2], 25 * u = 21 ∧ (ψ 2 1 u : ℂ) = -1) ∧
    (∃ u : ℤ_[3], 50 * u = 21 ∧ ψ 3 0 u = 1) ∧
    (∃ u : ℤ_[5], 2 * u = 21 ∧ (ψ 5 2 u : ℂ) = e (23 / 25) ∧
      ∀ y : ℤ_[5], toZModPow 2 y = 9 → (ψ 5 2 (u * y) : ℂ) = e (7 / 25)) ∧
    (∃ a : ℤ_[7], a ^ 2 = 2 ∧ toZModPow 1 a = 3) ∧
    ∀ a : ℤ_[7], a ^ 2 = 2 → toZModPow 1 a = 3 →
      toZModPow 3 a = 108 ∧ (ψ 7 3 a : ℂ) = e (108 / 343) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨u₂,H₂⟩ := ratio 2 21 25 (by decide)
  obtain ⟨u₃,H₃⟩ := ratio 3 21 50 (by decide)
  obtain ⟨u₅,H₅⟩ := ratio 5 21 2 (by decide)
  norm_num only [Nat.cast_ofNat] at H₂ H₃ H₅
  have val₂ := congrArg (toZModPow (p:=2) 1) H₂; rw [map_mul,map_ofNat,map_ofNat] at val₂
  have A := (show ∀ v : ZMod 2, 25*v=21 → v=1 by decide) _ val₂
  have val₅ := congrArg (toZModPow (p:=5) 2) H₅; rw [map_mul,map_ofNat,map_ofNat] at val₅
  have B := (show ∀ v : ZMod 25, 2*v=21 → v=23 by decide) _ val₅
  refine ⟨⟨u₂,H₂,?_⟩,⟨u₃,H₃,?_⟩,⟨u₅,H₅,?_,?_⟩,?_,?_⟩
  · change (ZMod.toCircle (toZModPow 1 u₂):ℂ)=_; rw [A,ZMod.toCircle_apply]
    rw [show (1:ZMod 2).val=1 by decide]; convert exp_pi_mul_I using 2; push_cast; ring
  · change ZMod.toCircle (N:=1) (toZModPow 0 u₃)=1
    have V : (toZModPow 0 u₃ : ZMod 1)=0 := @Subsingleton.elim (ZMod 1) _ _ _
    rw [V]; exact AddChar.map_zero_eq_one _
  · change (ZMod.toCircle (toZModPow 2 u₅):ℂ)=_; rw [B,ZMod.toCircle_apply]
    rw [show (23:ZMod 25).val=23 by decide]; congr 1; push_cast; ring
  · intro y Y; change (ZMod.toCircle (toZModPow 2 (u₅*y)):ℂ)=_
    rw [map_mul,B,Y,show (23:ZMod 25)*9=7 by decide,ZMod.toCircle_apply]
    rw [show (7:ZMod 25).val=7 by decide]; congr 1; push_cast; ring
  · let P : ℤ[X] := X^2-2
    have E (x : ℤ_[7]) : P.aeval x=x^2-2 := by simp [P,map_ofNat]
    have D : P.derivative.aeval (3:ℤ_[7])=6 := by norm_num [P,map_ofNat]
    have U : ‖(6:ℤ_[7])‖=1 := norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 6)
    have seven : ‖(7:ℤ_[7])‖=1/7 := by simpa using PadicInt.norm_p (p:=7)
    obtain ⟨a,F,L,_,_⟩ := hensels_lemma (a:=3) (F:=P) (by
      rw [E,D,U,show (3:ℤ_[7])^2-2=7 by norm_num,seven]; norm_num)
    rw [D,U,norm_lt_one_iff_dvd] at L; rw [E,sub_eq_zero] at F
    obtain ⟨s,S⟩ := L; have H := congrArg (toZModPow (p:=7) 1) S
    norm_num only [map_sub,map_mul,map_ofNat,map_natCast,Nat.cast_ofNat] at H
    have z : (7:ZMod (7^1))=0 := by decide
    rw [z,zero_mul,sub_eq_zero] at H; exact ⟨a,F,H⟩
  · intro a F L; have H := congrArg (toZModPow (p:=7) 3) F; rw [map_pow,map_ofNat] at H
    have C : (toZModPow 3 a : ZMod 343).cast = (3:ZMod 7) :=
      (cast_toZModPow 1 3 (by decide) a).trans L
    have V := (show ∀ v : ZMod 343, v^2=2 → (v.cast:ZMod 7)=3 → v=108 by decide +kernel) _ H C
    refine ⟨V,?_⟩; change (ZMod.toCircle (toZModPow 3 a):ℂ)=_; rw [V,ZMod.toCircle_apply]
    rw [show (108:ZMod 343).val=108 by decide]; congr 1; push_cast; ring

end MetaMathlibExt
