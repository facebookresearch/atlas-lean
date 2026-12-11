/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Tactic

/-!
# Consecutive quadratic residues and nonresidues

The mixed character moment is a quadratic Jacobi sum. The two terms at zero and minus one
must be removed before the products of sign indicators count nonzero pairs.

## References

* Keith Conrad, *Quadratic residue patterns modulo a prime*, §3, table on p. 5,
  <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QuadraticResiduePatterns.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset

private lemma adjacent (p : ℕ) [Fact p.Prime] (hp : Odd p) (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    let χ := quadraticChar (ZMod p)
    4 * ((univ.filter fun x : ZMod p ↦ χ x = a ∧ χ (x+1) = b).card : ℤ) =
      p - a*b - (1+b) - (1+a*χ (-1)) := by
  classical intro χ
  have h2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; obtain ⟨k,hk⟩ := hp; omega
  have hneg : (-1:ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hz : ∑ x, χ x = 0 := quadraticChar_sum_zero h2
  have hz' : ∑ x : ZMod p, χ (x+1) = 0 :=
    (Equiv.sum_comp (Equiv.addRight (1:ZMod p)) (fun x : ZMod p ↦ χ x)).trans hz
  have jac := jacobiSum_nontrivial_inv (quadraticChar_ne_one (F := ZMod p) h2)
  rw [(quadraticChar_isQuadratic _).inv,jacobiSum] at jac
  have mixed : ∑ x : ZMod p, χ x * χ (x+1) = -1 := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x ↦ χ x*χ (x+1))]
    have funEq (y : ZMod p) : χ (-y)*χ (-y+1) = χ (-1)*(χ y*χ (1-y)) := by
      rw [show -y+1=1-y by ring,show -y=(-1)*y by ring,map_mul,mul_assoc]
    simp only [Equiv.neg_apply,funEq,← mul_sum]; change χ (-1)*(∑ x, χ x*χ (1-x)) = -1
    rw [show ∑ x, χ x*χ (1-x) = -χ (-1) from jac]; nlinarith [quadraticChar_sq_one hneg]
  have localEq (x : ZMod p) :
      (1+a*χ x)*(1+b*χ (x+1)) = (if χ x=a ∧ χ (x+1)=b then 4 else 0) +
        (if x=0 then 1+b else 0) + (if x= -1 then 1+a*χ (-1) else 0) := by
    by_cases H : x=0
    · subst x; rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [χ]
    by_cases J : x= -1
    · subst x; rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [H,χ]
    have x1 : x+1≠0 := fun h ↦ J (eq_neg_of_add_eq_zero_left h)
    have hA : χ x=1 ∨ χ x= -1 := quadraticChar_dichotomy H
    have hB : χ (x+1)=1 ∨ χ (x+1)= -1 := quadraticChar_dichotomy x1
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hA with h|h <;>
      rcases hB with j|j <;> norm_num [h,j,H,J]
  have hsum := sum_congr (rfl : (univ : Finset (ZMod p)) = univ) (fun x _ ↦ localEq x)
  have expn (x : ZMod p) : (1+a*χ x)*(1+b*χ (x+1)) =
      1+a*χ x+b*χ (x+1)+(a*b)*(χ x*χ (x+1)) := by ring
  simp only [expn,sum_add_distrib,← mul_sum,hz,hz',mixed,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,mul_one,mul_zero,add_zero] at hsum
  simp only [sum_ite_eq',mem_univ,ite_true] at hsum
  rw [← sum_filter, sum_const,nsmul_eq_mul] at hsum; linarith

/-- **Aladov's four counts of consecutive quadratic-character signs.**
For an odd prime $p$, let $N(a,b)$ count $x$ modulo $p$ with quadratic characters $a$ at $x$
and $b$ at $x+1$, where each sign is $+1$ or $-1$. Neither zero nor minus one contributes.
If $p=1\bmod4$, only $(+,+)$ has count $(p-5)/4$ and the rest have $(p-1)/4$.
If $p=3\bmod4$, only $(+,-)$ has count $(p+1)/4$ and the rest have $(p-3)/4$.

Source: Keith Conrad, *Quadratic residue patterns modulo a prime*, §3, table on p. 5,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QuadraticResiduePatterns.pdf>.
Conrad reports these four exact counts and attributes them to Aladov. The proof via a
Jacobi sum with both zero-coordinate corrections is derived here. -/
public theorem aladov_adjacent_signs (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    let N (a b : ℤ) := (Finset.univ.filter fun x : ZMod p ↦ quadraticChar (ZMod p) x = a ∧
      quadraticChar (ZMod p) (x+1) = b).card
    let counts := (4*(N 1 1:ℤ),4*(N 1 (-1):ℤ),4*(N (-1) 1:ℤ),4*(N (-1) (-1):ℤ))
    counts = if p%4=1 then ((p:ℤ)-5,(p:ℤ)-1,(p:ℤ)-1,(p:ℤ)-1)
      else ((p:ℤ)-3,(p:ℤ)+1,(p:ℤ)-3,(p:ℤ)-3) := by
  intro N counts
  have h2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; obtain ⟨k,hk⟩ := hp; omega
  have hn := quadraticChar_neg_one (F := ZMod p) h2
  rw [ZMod.card] at hn
  have pp := adjacent p hp 1 1 (Or.inl rfl) (Or.inl rfl)
  have pm := adjacent p hp 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have mp := adjacent p hp (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have mm := adjacent p hp (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  dsimp only at pp pm mp mm
  dsimp only [counts,N]; rw [pp,pm,mp,mm,hn]; split_ifs with h
  · rw [ZMod.χ₄_nat_one_mod_four h]; ring_nf
  · have h3 : p%4=3 := by obtain ⟨j,hj⟩ := hp; omega
    rw [ZMod.χ₄_nat_three_mod_four h3]; ring_nf

end MathlibExt.NumberTheory
