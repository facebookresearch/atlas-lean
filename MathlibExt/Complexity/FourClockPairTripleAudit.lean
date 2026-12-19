/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial

private theorem gainUnique (x y z t b c : ℝ) (px : 0 < x) (py : 0 < y) (pz : 0 < z) (pt : 0 < t)
    (pc : 0 < c) (posX : 0 < x ^ 2 - 2 * b) (posY : 0 < y ^ 2 - 2 * b)
    (lin : c * x - z = c * y - t)
    (high : z * (x ^ 2 - 2 * b) = t * (y ^ 2 - 2 * b)) : x=y ∧ z=t := by
  have forbid (x y z t : ℝ) (px : 0<x) (py : 0<y) (pt : 0<t) (posX : 0<x^2-2*b)
      (lin : c*x-z=c*y-t) (high : z*(x^2-2*b)=t*(y^2-2*b)) : ¬y<x := by
    intro less; have tz : t<z := by nlinarith only [lin,mul_pos pc (sub_pos.mpr less)]
    have sq := mul_pos (sub_pos.mpr less) (add_pos px py)
    nlinarith only [high,mul_pos (sub_pos.mpr tz) posX,mul_pos pt sq]
  have eq := le_antisymm (le_of_not_gt (forbid _ _ _ _ px py pt posX lin high))
    (le_of_not_gt (forbid _ _ _ _ py px pz posY lin.symm high.symm))
  exact ⟨eq,by rw [eq] at lin; linarith only [lin]⟩

/-- **One triple-survivor count resolves four clocks that all pair-count audits can confuse.**
Four independent clocks remain live for $k$ ticks with probabilities $a^k,b^k,c^k,d^k$.
At each audit count every unordered pair still live, without naming its members. Three
mean counts at depths one, two and three, and the mean number of live triples at depth
one, determine the four rates as a multiset, including multiplicities. The algebraic
implication only needs positive rates. Pair counts alone do not suffice even if every
depth is used: for $0<s<1$ the exponent rosters $(2,3,4,7)$ and $(6,5,4,1)$ on base $s$
have the same six pair products. Both are genuine four-distinct-rate populations and
one contains $s$ while the other does not. The extra triple reading separates them.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent clock outcomes. The short
pair-and-triple audit and the all-depth pair ambiguity are proved here. -/
theorem four_clock_pair_triple_audit :
    let P := fun (a b c d : ℝ) (k : ℕ) =>
      (a*b)^k+(a*c)^k+(a*d)^k+(b*c)^k+(b*d)^k+(c*d)^k
    let H := fun a b c d : ℝ => a*b*c+a*b*d+a*c*d+b*c*d
    (∀ a b c d A B C D : ℝ,(0<a ∧ 0<b ∧ 0<c ∧ 0<d) → (0<A ∧ 0<B ∧ 0<C ∧ 0<D) →
      P a b c d 1=P A B C D 1 → P a b c d 2=P A B C D 2 → P a b c d 3=P A B C D 3 →
      H a b c d=H A B C D → ({a,b,c,d}:Multiset ℝ)={A,B,C,D}) ∧
      ∀ s∈Set.Ioo (0:ℝ) 1,(∀ k,P (s^2) (s^3) (s^4) (s^7) k=P (s^6) (s^5) (s^4) s k) ∧
        H (s^2) (s^3) (s^4) (s^7)≠H (s^6) (s^5) (s^4) s := by
  intro P H
  let S := fun a b c d : ℝ => a+b+c+d; let T := fun a b c d : ℝ => a*b*c*d
  have sec a b c d : ((P a b c d 1)^2-P a b c d 2)/2=S a b c d*H a b c d-T a b c d := by
    dsimp only [P,H,S,T]; ring
  have third a b c d : ((P a b c d 1)^3-3*P a b c d 1*P a b c d 2+2*P a b c d 3)/6=
      (H a b c d)^2+T a b c d*((S a b c d)^2-2*P a b c d 1) := by dsimp only [P,H,S,T]; ring
  have poly a b c d : (X-Polynomial.C a)*(X-Polynomial.C b)*(X-Polynomial.C c)*(X-Polynomial.C d)=
      X^4-Polynomial.C (S a b c d)*X^3+Polynomial.C (P a b c d 1)*X^2-
        Polynomial.C (H a b c d)*X+Polynomial.C (T a b c d) := by
    dsimp only [P,H,S,T]; simp only [map_add,map_mul,pow_one]; ring
  have solve a b c d A B C D (l : 0<a ∧ 0<b ∧ 0<c ∧ 0<d) (r : 0<A ∧ 0<B ∧ 0<C ∧ 0<D)
      (v1 : P a b c d 1=P A B C D 1) (v2 : P a b c d 2=P A B C D 2)
      (v3 : P a b c d 3=P A B C D 3) (tr : H a b c d=H A B C D) :
      ({a,b,c,d}:Multiset ℝ)={A,B,C,D} := by
    obtain ⟨pa,pb,pc,pd⟩ := l; obtain ⟨pA,pB,pC,pD⟩ := r
    have e := sec a b c d; have m := third a b c d
    rw [v1,v2,sec,tr] at e; rw [v1,v2,v3,third,tr] at m
    have ps w x y z (nz : w≠0) : 0<(S w x y z)^2-2*P w x y z 1 := by
      dsimp only [P,S]; nlinarith only [sq_pos_of_ne_zero nz,sq_nonneg x,sq_nonneg y,sq_nonneg z]
    have ps1 : 0<S a b c d := by dsimp only [S]; positivity
    have ps2 : 0<S A B C D := by dsimp only [S]; positivity
    have t1 : 0<T a b c d := by dsimp only [T]; positivity
    have t2 : 0<T A B C D := by dsimp only [T]; positivity
    have ph : 0<H A B C D := by dsimp only [H]; positivity
    have lb := ps a b c d pa.ne'; rw [v1] at lb
    obtain ⟨tot,pr⟩ := gainUnique _ _ _ _ _ _ ps1 ps2 t1 t2 ph lb (ps _ _ _ _ pA.ne')
      (by linarith only [e]) (by linarith only [m])
    have ep := poly a b c d; rw [tot,pr,v1,tr,←poly] at ep
    have roots := congrArg Polynomial.roots ep
    simpa [Polynomial.roots_mul,mul_ne_zero,Polynomial.X_sub_C_ne_zero,Multiset.insert_eq_cons,
      ←Multiset.singleton_add,add_assoc] using roots
  refine ⟨solve,?_⟩; intro s box
  have eq (k : ℕ) : P (s^2) (s^3) (s^4) (s^7) k=P (s^6) (s^5) (s^4) s k := by
    dsimp only [P]; ring_nf
  refine ⟨eq,?_⟩; intro tr; have p := box.1
  have m := solve _ _ _ _ _ _ _ _
    (by exact ⟨by positivity,by positivity,by positivity,by positivity⟩)
    (by exact ⟨by positivity,by positivity,by positivity,p⟩) (eq 1) (eq 2) (eq 3) tr
  have hr : s∈({s^6,s^5,s^4,s}:Multiset ℝ) := by simp
  rw [←m] at hr; simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at hr
  have anti := pow_right_strictAnti₀ p box.2
  rcases hr with h|h|h|h <;> first
    | exact (show s^2<s by simpa using anti (show 1<2 by decide)).ne h.symm
    | exact (show s^3<s by simpa using anti (show 1<3 by decide)).ne h.symm
    | exact (show s^4<s by simpa using anti (show 1<4 by decide)).ne h.symm
    | exact (show s^7<s by simpa using anti (show 1<7 by decide)).ne h.symm

end MathlibExt.Probability
