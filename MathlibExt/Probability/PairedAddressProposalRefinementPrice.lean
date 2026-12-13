/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Reversal of address pairings under a worst-case sampler objective

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines a sampler for mean estimation. The discrete choice
of how to enforce equality of proposal probabilities and its robust reversal are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedAddressProposalRefinementPrice

/-- **One paired proposal for four addresses with specified pair sums.** Each
address in the first pair gets proposal mass $u$, each in the other pair gets
$1/2-u$. For pair sums $l,r$ of the squared importance numerators the resulting
second moment is this bill. Both admissible masses must be strictly positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan studies estimation by oracle sampling. Enforced equal
probabilities inside a selectable pair partition are introduced here. -/
noncomputable def bill (l r u : ℝ) := l/u+r/(1/2-u)

private theorem minimum (l r : ℝ) (pl : 0 < l) (pr : 0 < r) :
    let x := Real.sqrt l; let y := Real.sqrt r; let u := x/(2*(x+y)); let V := 2*(x+y)^2
    u∈Set.Ioo (0:ℝ) (1/2) ∧ bill l r u=V ∧ ∀ w∈Set.Ioo (0:ℝ) (1/2),
      V≤bill l r w ∧ (bill l r w=V ↔ w=u) := by
  intro x y u V; have px : 0<x := Real.sqrt_pos.mpr pl; have py : 0<y := Real.sqrt_pos.mpr pr
  have sx : x^2=l := Real.sq_sqrt pl.le; have sy : y^2=r := Real.sq_sqrt pr.le
  have d : 0<2*(x+y) := by linarith only [px,py]
  have hu : u∈Set.Ioo (0:ℝ) (1/2) := ⟨div_pos px d,(div_lt_iff₀ d).mpr (by linarith only [py])⟩
  have eq w (h : w∈Set.Ioo (0:ℝ) (1/2)) : (bill l r w-V)*(2*w*(1/2-w))=(x-2*w*(x+y))^2 := by
    dsimp only [bill,V]; rw [←sx,←sy]
    field_simp [h.1.ne',(sub_pos.mpr h.2).ne',show 1-w*2≠0 by linarith only [h.2]]; ring
  have root w (h : w∈Set.Ioo (0:ℝ) (1/2)) : bill l r w=V ↔ w=u := by
    have e := eq w h; have p : 0<2*w*(1/2-w) := mul_pos (by linarith only [h.1]) (sub_pos.mpr h.2)
    constructor
    · intro z; rw [z,sub_self,zero_mul] at e; apply (eq_div_iff d.ne').mpr; nlinarith only [e]
    · rintro rfl; have z : u*(2*(x+y))=x := div_mul_cancel₀ _ d.ne'
      have zero : x-2*u*(x+y)=0 := by linear_combination -z
      rw [zero,zero_pow (by decide : 2≠0)] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right p.ne')
  refine ⟨hu,(root u hu).mpr rfl,?_⟩; intro w h; refine ⟨?_,root w h⟩
  by_contra! lt
  have nh := mul_neg_of_neg_of_pos (sub_neg.mpr lt)
    (mul_pos (by linarith only [h.1] : 0<2*w) (sub_pos.mpr h.2))
  nlinarith only [nh,eq w h,sq_nonneg (x-2*w*(x+y))]

/-- **Two laws can agree on their cheapest pairing and both lose that choice at minimax.**
The first profile has positive scores $a,c,b,d$ in increasing order (at named
addresses $0,2,1,3$); the other exchanges addresses within $01$ and within $23$.
The separately optimized pure bills for both profiles strictly prefer $02|13$.
Yet the unique robust pairing is $01|23$: the other pairings each cost at least
four times the total score, attained at uniform sampling. Give the robust value
and all its matching weights, not just a counterexample at four fixed numbers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan motivates random sampling for averages. The reversal
between separately and jointly optimal pair partitions is derived here. -/
theorem reversal (a b c d : ℝ) (pa : 0 < a) (ac : a < c) (cb : c < b) (bd : b < d) :
    let L := a+b; let R := c+d; let N := L+R
    let price := fun l r : ℝ ↦ 2*(Real.sqrt l+Real.sqrt r)^2
    let V := price L R; let u := Real.sqrt L/(2*(Real.sqrt L+Real.sqrt R))
    (∀ l r : ℝ,0<l → 0<r → IsLeast {z | ∃ w∈Set.Ioo (0:ℝ) (1/2),bill l r w=z} (price l r)) ∧
      price (a+c) (b+d)<price L R ∧ price (a+c) (b+d)<price (a+d) (b+c) ∧ V<4*N ∧
      u∈Set.Ioo (0:ℝ) (1/2) ∧ bill L R u=V ∧ ∀ w∈Set.Ioo (0:ℝ) (1/2),
        (bill L R w=V ↔ w=u) ∧ ∀ l r : ℝ,0<l → 0<r → l+r=N →
          4*N≤max (bill l r w) (bill r l w) ∧ max (bill l r (1/4)) (bill r l (1/4))=4*N := by
  intro L R N price V u; have pc := pa.trans ac; have pb := pc.trans cb; have pd := pb.trans bd
  have pL : 0<L := add_pos pa pb; have pR : 0<R := add_pos pc pd
  have cmp (l r s t : ℝ) (pl : 0<l) (pr : 0<r) (ps : 0<s) (pt : 0<t) (sum : l+r=s+t)
      (prod : l*r<s*t) : price l r<price s t := by
    have eq u v (pu : 0<u) (pv : 0<v) : price u v=2*(u+v+2*Real.sqrt (u*v)) := by
      dsimp only [price]; rw [Real.sqrt_mul pu.le]
      nlinarith only [Real.sq_sqrt pu.le,Real.sq_sqrt pv.le]
    rw [eq _ _ pl pr,eq _ _ ps pt,sum]; linarith only [Real.sqrt_lt_sqrt (mul_pos pl pr).le prod]
  have a1 := cmp (a+c) (b+d) L R (add_pos pa pc) (add_pos pb pd) pL pR (by dsimp [L,R]; ring)
    (by
      dsimp only [L,R]
      nlinarith only [mul_pos (sub_pos.mpr cb) (sub_pos.mpr (ac.trans (cb.trans bd)))])
  have a2 := cmp (a+c) (b+d) (a+d) (b+c) (add_pos pa pc) (add_pos pb pd)
    (add_pos pa pd) (add_pos pb pc) (by ring)
    (by nlinarith only [mul_pos (sub_pos.mpr (ac.trans cb)) (sub_pos.mpr (cb.trans bd))])
  have nr : L<R := by dsimp only [L,R]; linarith only [ac,bd]
  have vv : V<4*N := by
    have ne := Real.sqrt_lt_sqrt pL.le nr; dsimp only [V,price,N]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne.ne),Real.sq_sqrt pL.le,Real.sq_sqrt pR.le]
  obtain ⟨hu,eu,opt⟩ := minimum L R pL pR
  refine ⟨?_,a1,a2,vv,hu,eu,?_⟩
  · intro l r pl pr; obtain ⟨mem,e,h⟩ := minimum l r pl pr
    exact ⟨⟨_,mem,e⟩,by rintro z ⟨w,ok,rfl⟩; exact (h w ok).1⟩
  · intro w pw; refine ⟨(opt w pw).2,?_⟩; intro l r pl pr total
    have pair : 8*N≤bill l r w+bill r l w := by
      have e : (bill l r w+bill r l w-8*N)*(w*(1/2-w))=8*N*(w-1/4)^2 := by
        dsimp only [bill]; rw [←total]
        field_simp [pw.1.ne',(sub_pos.mpr pw.2).ne',show 1-w*2≠0 by linarith only [pw.2]]; ring
      have pos := mul_pos pw.1 (sub_pos.mpr pw.2); by_contra! z
      nlinarith only [e,mul_neg_of_neg_of_pos
        (by linarith only [z] : bill l r w+bill r l w-8*N<0) pos,
        mul_nonneg (by linarith only [pl,pr,total] : 0≤8*N) (sq_nonneg (w-1/4))]
    constructor
    · linarith only [pair,le_max_left (bill l r w) (bill r l w),
        le_max_right (bill l r w) (bill r l w)]
    · rw [←total]; dsimp [bill]; ring_nf; simp

end MathlibExt.Probability.PairedAddressProposalRefinementPrice
