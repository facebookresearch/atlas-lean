/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset

/-- **The smallest atom determines the negative endpoint of keep-or-redraw noise.**
Let a positive law on at least two symbols have minimum mass $l$. The kernel
$K(i,j)=r1_{i=j}+(1-r)p_j$ has row sums one and satisfies detailed balance.
All entries are nonnegative exactly for $-l/(1-l)\le r\le1$. At the lower endpoint
the diagonal entry at a symbol is zero precisely when its mass is $l$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.26, p. 214, gives keep-or-redraw noise for nonnegative
correlations. Exercise 8.12(a–d), p. 236, asks for its negative extension on a uniform alphabet.
The exact interval and endpoint self-loops for any strictly positive finite law are proved here. -/
theorem nonuniform_refresh_endpoint {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, 0 < p i) (mass : ∑ i, p i = 1) (j : I) (least : ∀ i, p j ≤ p i) :
    let K := fun (r : ℝ) (a b : I) => (if a = b then r else 0) + (1-r)*p b
    let r₀ := -p j / (1-p j)
    (∀ r a, (∑ b, K r a b) = 1) ∧ (∀ r a b, p a*K r a b = p b*K r b a) ∧
      (∀ r, (∀ a b, 0 ≤ K r a b) ↔ r ∈ Set.Icc r₀ 1) ∧ (∀ a, K r₀ a a = 0 ↔ p a = p j) := by
  classical
  intro K r₀
  obtain ⟨k,ne⟩ := exists_ne j
  have rest := sum_erase_add (s := univ) p (mem_univ j)
  have ub := single_le_sum (s := univ.erase j) (fun i _ => (hp i).le)
    (mem_erase.mpr ⟨ne,mem_univ k⟩)
  rw [mass] at rest; have den : 0 < 1-p j := by linarith [hp k]
  refine ⟨?_,?_,?_,?_⟩
  · intro r a; dsimp [K]; rw [sum_add_distrib,←mul_sum,mass]; simp
  · intro r a b; dsimp [K]; by_cases e : a=b <;> simp [e,Ne.symm, mul_left_comm,mul_comm]
  · intro r; constructor
    · intro all; have diag := all j j; have off := all j k
      simp only [K,ite_eq_right ne.symm,zero_add] at off
      simp only [K,ite_true] at diag
      refine ⟨(div_le_iff₀ den).mpr (by linarith only [diag]), ?_⟩
      have h := (mul_nonneg_iff_of_pos_right (hp k)).mp off; linarith
    · rintro ⟨lo,hi⟩ a b; dsimp [K]; split_ifs with eq
      · have t := (div_le_iff₀ den).mp lo
        nlinarith only [t,mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (least b))]
      · simpa only [zero_add] using mul_nonneg (sub_nonneg.mpr hi) (hp b).le
  · intro a; have val : K r₀ a a = (p a-p j)/(1-p j) := by simp [K,r₀]; field_simp; ring
    rw [val,div_eq_zero_iff]; simp [den.ne',sub_eq_zero]

end MathlibExt.Probability
