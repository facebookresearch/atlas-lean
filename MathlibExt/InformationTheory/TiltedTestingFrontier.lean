/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset Set

/-- **Geometric tilts on the testing-exponent frontier.** Let $p,q$ be strictly positive
probability laws on the same finite alphabet (nonempty by normalization). For every $b$ between
zero and $D(q\Vert p)$ there is $t\in[0,1]$ such that the normalized geometric mixture
$r_x\propto p_x^{1-t}q_x^t$ has $D(r\Vert p)=b$. This law minimizes $D(s\Vert q)$ over
probability laws $s$ with $D(s\Vert p)\le b$, including laws vanishing on some letters.
Divergences use natural logarithms and zero summands contribute zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §16.2, Theorem 16.3, (16.6)–(16.7), pp. 317–318, for the variational
frontier rather than the operational testing limit.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem tilted_testing_frontier {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1) :
    let D := fun (s v : X → ℝ) => ∑ x, s x * log (s x/v x)
    let w := fun (t : ℝ) x => p x ^ (1-t) * q x ^ t
    let R := fun t x => w t x / ∑ y, w t y
    ∀ b, 0 ≤ b → b ≤ D q p → ∃ t ∈ Icc (0:ℝ) 1, ∑ x, R t x = 1 ∧ D (R t) p = b ∧
      ∀ s : X → ℝ, (∀ x, 0 ≤ s x) → ∑ x, s x = 1 → D s p ≤ b → D (R t) q ≤ D s q := by
  classical
  letI : Nonempty X := by
    by_contra hX
    letI : IsEmpty X := not_nonempty_iff.mp hX
    simpa using pn
  intro D w R b hb hb'
  let Z := fun t => ∑ x, w t x
  have wp t x : 0 < w t x := mul_pos (rpow_pos_of_pos (hp _) _) (rpow_pos_of_pos (hq _) _)
  have zp t : 0 < Z t := sum_pos (fun x _ => wp t x) univ_nonempty
  have rp t x : 0 < R t x := div_pos (wp _ _) (zp _)
  have rn t : ∑ x, R t x = 1 := by dsimp only [R]; rw [← sum_div,div_self (zp t).ne']
  have r0 : R 0 = p := by funext x; simp [R,w,pn]
  have r1 : R 1 = q := by funext x; simp [R,w,qn]
  have cR x : Continuous fun t => R t x := by
    dsimp only [R,w]
    fun_prop (disch := first | exact (hp _).ne' | exact (hq _).ne' | exact fun t => (zp t).ne')
  have cont : Continuous fun t => D (R t) p := by
    dsimp only [D]; fun_prop (disch := exact fun t => div_ne_zero (rp _ _).ne' (hp _).ne')
  obtain ⟨t,ht,hbval⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) cont.continuousOn
    (show b ∈ Icc (D (R 0) p) (D (R 1) p) by simpa [r0,r1,D,(hp _).ne'] using And.intro hb hb')
  change D (R t) p = b at hbval
  refine ⟨t,ht,rn _,hbval,?_⟩; intro s hs sn budget
  have id (u v : X → ℝ) (vp : ∀ x, 0 < v x) (un : ∑ x, u x = 1) (vn : ∑ x, v x = 1) :
      D u v = ∑ x, v x*klFun (u x/v x) := by
    have atom x : v x*klFun (u x/v x) = u x*log (u x/v x)+v x-u x := by
      dsimp [klFun]; field_simp [(vp x).ne']
    simp_rw [atom,sum_sub_distrib,sum_add_distrib,un,vn]; ring
  have nonnegative : 0 ≤ D s (R t) := by
    rw [id s _ (rp t) sn (rn t)]
    exact sum_nonneg fun x _ =>
      mul_nonneg (rp _ _).le (klFun_nonneg (div_nonneg (hs _) (rp _ _).le))
  by_cases z : t = 0
  · subst t; rw [r0] at hbval ⊢
    rw [r0] at nonnegative
    have b0 : b = 0 := by rw [← hbval]; simp [D,(hp _).ne']
    have zeroD : D s p = 0 := (budget.trans_eq b0).antisymm nonnegative
    rw [id s p hp sn pn] at zeroD
    have eq x : s x = p x := by
      have h := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hp j).le
        (klFun_nonneg (div_nonneg (hs j) (hp j).le)))).mp zeroD x (mem_univ _)
      exact (div_eq_one_iff_eq (hp _).ne').mp ((klFun_eq_zero_iff (div_nonneg (hs _) (hp _).le)).mp
        ((mul_eq_zero.mp h).resolve_left (hp _).ne'))
    rw [funext eq]
  have lr x : log (R t x) = (1-t)*log (p x)+t*log (q x)-log (Z t) := by
    rw [log_div (wp t x).ne' (zp t).ne',
      log_mul (rpow_pos_of_pos (hp x) _).ne' (rpow_pos_of_pos (hq x) _).ne',
      log_rpow (hp x),log_rpow (hq x)]
  have decomposition (u : X → ℝ) (un : ∑ x, u x = 1) :
      (1-t)*D u p + t*D u q = D u (R t)-log (Z t) := by
    have normal : log (Z t) = ∑ x, u x*log (Z t) := by rw [← sum_mul,un,one_mul]
    dsimp only [D]; rw [mul_sum,mul_sum,← sum_add_distrib,normal,← sum_sub_distrib]
    apply sum_congr rfl; intro x _; by_cases ux : u x = 0
    · simp [ux]
    · rw [log_div ux (hp _).ne',log_div ux (hq _).ne',log_div ux (rp _ _).ne',lr]; ring
  have h1 := decomposition s sn; have h2 := decomposition (R t) (rn t)
  have self : D (R t) (R t) = 0 := by simp [D,(rp t _).ne']
  rw [self,hbval] at h2; apply le_of_not_gt; intro bad
  nlinarith [mul_pos (lt_of_le_of_ne ht.1 (Ne.symm z)) (sub_pos.mpr bad),
    mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr budget)]

end InformationTheory
