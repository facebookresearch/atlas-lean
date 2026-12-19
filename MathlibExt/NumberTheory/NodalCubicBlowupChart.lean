/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-!
# The strict transform of a nodal cubic on one blow-up chart

## References

* J. S. Milne, *Elliptic Curves*, second edition, II, Example 7.2.
-/

namespace Polynomial
open Ideal

/-- **Saturation removes exactly the double exceptional factor of the nodal cubic.**
Let $\alpha\ne0$ in an algebraically closed field of characteristic zero, and let $C$ be the nodal
cubic $y^2=x^3+\alpha x^2$. On the chart $(x,v)\mapsto(x,xv)$ the total transform $x^2v^2-x^3-\alpha
x^2$ equals $x^2(v^2-\alpha-x)$, and the proper transform is the graph $x=v^2-\alpha$. Its
derivative with respect to $x$ is a unit. Its intersection with the exceptional axis is cut out
there by $v^2-\alpha$; for nonzero $\alpha$ in characteristic zero it consists over an algebraically
closed field of the two distinct tangent slopes.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), II, Example 7.2, pp. 78–79. The ideal-saturation calculation makes the chart description explicit. -/
public theorem nodal_cubic_blowup_chart_strict_transform {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] (a : K) (ha : a ≠ 0) :
    let v := (X : K[X]); let x := (X : K[X][X]); let S := C (v^2-C a)-x
    let T := (x*C v)^2-x^3-C (C a)*x^2
    T=x^2*S ∧ (∀ f : K[X][X], (∃ n : ℕ, x^n*f∈Ideal.span {T}) ↔ f∈Ideal.span {S}) ∧
      derivative S= -1 ∧ (Ideal.span {S}).map (evalRingHom (0:K[X]))=Ideal.span {v^2-C a} ∧
      ∃ s : K, s^2=a ∧ s≠ -s ∧ ∀ u : K, eval u (v^2-C a)=0 ↔ u=s ∨ u= -s := by
  intro v x S T; let d := v^2-C a
  have nz : d≠0 := X_pow_sub_C_ne_zero (by decide : 0<2) a
  have split : T=x^2*S := by simp only [T,S,map_sub,map_pow]; ring
  have ev (f : K[X][X]) : f∈Ideal.span {S} ↔ eval d f=0 := by
    rw [Ideal.mem_span_singleton]; change C d-X∣f ↔ _
    rw [←neg_sub X (C d)]; constructor
    · rintro ⟨g,h⟩; rw [h,eval_mul,eval_neg,eval_sub,eval_X,eval_C]; ring
    · intro h; obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr h; exact ⟨-g,by rw [hg]; ring⟩
  refine ⟨split,?_,by simp [S,x],?_,?_⟩
  · intro f; constructor
    · rintro ⟨n,hn⟩; rw [Ideal.mem_span_singleton] at hn; obtain ⟨g,eg⟩ := hn
      apply (ev _).mpr
      have eq := congrArg (eval d) eg
      simp only [split,eval_mul,eval_pow,x,eval_X,S,eval_sub,eval_C,show v^2-C a=d from rfl,
        sub_self,mul_zero,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ nz)
    · intro h; use 2; rw [Ideal.mem_span_singleton] at h ⊢
      obtain ⟨g,rfl⟩ := h; exact ⟨g,by rw [split]; ring⟩
  · simp [Ideal.map_span,S,x]
  · obtain ⟨s,e⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0<2)
    refine ⟨s,e,?_,?_⟩
    · intro h; apply ha; rw [←e]; have z : s=0 := by linear_combination h/2
      rw [z]; norm_num
    · intro u; simp only [v,eval_sub,eval_pow,eval_X,eval_C,←e]
      rw [show u^2-s^2=(u-s)*(u+s) by ring,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]

end Polynomial
