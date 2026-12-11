/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.NormNum

/-!
# Recognizing a quadratic by its quadratic-character values

## References

* F. Lemmermeyer, [*Elliptic Curves*, Lecture 24](http://www.fen.bilkent.edu.tr/~franz/ta/ta24.pdf), Lemma 7 and Proposition 8, pp. 9–10.
-/

namespace MetaMathlibExt
open Polynomial

/-- **Identical powers of quadratic values imply proportional polynomials.**
Let $p$ be prime, $f,g$ quadratic polynomials over $\mathbb F_p$, and $n$ a positive integer
with $2n<p$. If $f(t)^n=g(t)^n$ for every element $t$ of the field, then $f^n=g^n$ as
polynomials and $f=cg$ for a nonzero field element $c$.

Source: F. Lemmermeyer, [*Elliptic Curves*, Lecture 24](http://www.fen.bilkent.edu.tr/~franz/ta/ta24.pdf), Lemma 7, p. 9.
The positivity requirement on $n$ is derived here, since the claim fails for $n=0$. -/
public theorem quadratic_value_powers_rigidity {p : ℕ} [Fact p.Prime] (f g : (ZMod p)[X])
    (hf : f.natDegree = 2) (hg : g.natDegree = 2) {n : ℕ} (hn : 0 < n) (hb : 2 * n < p)
    (h : ∀ t, f.eval t ^ n = g.eval t ^ n) :
    f^n=g^n ∧ ∃ c : ZMod p, c ≠ 0 ∧ f=C c*g := by
  have hD : (f^n-g^n).natDegree < p := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    simpa only [natDegree_pow,hf,hg,max_self,mul_comm n] using hb
  have he : f^n=g^n := by
    apply sub_eq_zero.mp; apply eq_zero_of_forall_eval_zero_of_natDegree_lt_card
    · intro t; simp [h t]
    · simpa [Cardinal.mk_fintype] using hD
  obtain ⟨a,ha⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn.ne').mp he.symm.dvd
  have hgn : g ≠ 0 := by intro hh; simp [hh] at hg
  have han : a ≠ 0 := by intro hh; simp [hh] at ha; simp [ha] at hf
  have hdeg := congrArg natDegree ha
  rw [hf,natDegree_mul hgn han,hg] at hdeg
  have hC := eq_C_of_natDegree_eq_zero (p := a) (by omega)
  refine ⟨he,a.coeff 0,fun hh ↦ han (by simpa [hh] using hC),?_⟩
  calc f = g*a := ha
       _ = C (a.coeff 0)*g := by nth_rw 1 [hC]; rw [mul_comm]

/-- **Quadratic-character profiles determine a quadratic up to square scaling.**
For an odd prime $p$, let $f,g$ have degree two over $\mathbb F_p$. The quadratic character
(with value zero at zero) takes equal values on $f(t)$ and $g(t)$ at every field element $t$
if and only if $f=cg$ for some nonzero square $c$ in $\mathbb F_p$.

Source: F. Lemmermeyer, [*Elliptic Curves*, Lecture 24](http://www.fen.bilkent.edu.tr/~franz/ta/ta24.pdf), Proposition 8, p. 10.
That the scalar is a square, and the converse, are derived here. -/
public theorem quadratic_character_profile_rigidity {p : ℕ} [hp : Fact p.Prime] (hp₂ : p ≠ 2)
    (f g : (ZMod p)[X]) (hf : f.natDegree = 2) (hg : g.natDegree = 2) :
    (∀ t, quadraticChar (ZMod p) (f.eval t) = quadraticChar (ZMod p) (g.eval t)) ↔
      ∃ c : ZMod p, c ≠ 0 ∧ IsSquare c ∧ f=C c*g := by
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hgt : 2<p := lt_of_le_of_ne hp.out.two_le hp₂.symm
  have ho := hp.out.odd_of_ne_two hp₂
  constructor
  · intro H
    have he t := congrArg (fun z : ℤ ↦ (z : ZMod p)) (H t)
    simp only [quadraticChar_eq_pow_of_char_ne_two' hc,ZMod.card] at he
    obtain ⟨_,c,hcn,hcg⟩ := quadratic_value_powers_rigidity f g hf hg (n := p/2)
      (by omega) (by obtain ⟨k,hk⟩ := ho; omega) he
    obtain ⟨t,ht⟩ : ∃ t, g.eval t ≠ 0 := by
      by_contra! hz; have hh := eq_zero_of_forall_eval_zero_of_natDegree_lt_card g hz
        (by simpa [hg,Cardinal.mk_fintype] using hgt)
      simp [hh] at hg
    have Ht := H t; rw [hcg,eval_mul,eval_C,map_mul] at Ht
    have hn : quadraticChar (ZMod p) (g.eval t) ≠ 0 := fun h ↦ ht (quadraticChar_eq_zero_iff.mp h)
    have h1 : quadraticChar (ZMod p) c = 1 := by
      apply mul_right_cancel₀ hn; simpa using Ht
    exact ⟨c,hcn,(quadraticChar_one_iff_isSquare hcn).mp h1,hcg⟩
  · rintro ⟨c,hc,hs,rfl⟩ t; simp [map_mul,(quadraticChar_one_iff_isSquare hc).mpr hs]

end MetaMathlibExt
