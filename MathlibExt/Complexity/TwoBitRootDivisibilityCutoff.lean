/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Two-bit additive noise can have any prescribed finite convolution divisibility cutoff.**
For $N\ge2$, prescribe the two singleton Walsh means as $(3/4)^N$ and the parity mean
as $(1/2)^N$. The resulting four cell probabilities are all strictly positive. An iid
$n$-fold root is a probability law whose three Walsh means raised to the $n$th power
give the prescribed means. A stochastic root exists exactly when $1\le n\le N$, even
when $n$ does not divide $N$. Roots with negative Walsh means do not evade this limit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.20, p. 29, describes densities on the binary cube. The
finite cutoff for stochastic convolution roots is proved here. -/
theorem two_bit_root_divisibility_cutoff (N : ℕ) (hN : 2 ≤ N) :
    let A := (3/4:ℝ)^N; let C := (1/2:ℝ)^N
    let cells := fun x y z : ℝ => (![(1+x+y+z)/4,(1+x-y-z)/4,(1-x+y-z)/4,(1-x-y+z)/4] : Fin 4 → ℝ)
    (∀ i,0<cells A A C i) ∧ ∀ n : ℕ,0<n →
      ((∃ x y z : ℝ,(∀ i,0≤cells x y z i) ∧ x^n=A ∧ y^n=A ∧ z^n=C) ↔ n≤N) := by
  intro A C cells
  have mid (s : ℝ) (large : 1<s) : 2*(3/4:ℝ)^s<1+(1/2:ℝ)^s := by
    have h := (strictConvexOn_rpow large).2 (show (1:ℝ)∈Ici 0 by norm_num)
      (show (1/2:ℝ)∈Ici 0 by norm_num) (by norm_num) (by norm_num : (0:ℝ)<1/2)
      (by norm_num : (0:ℝ)<1/2) (by norm_num)
    change ((1/2:ℝ)*1+1/2*(1/2))^s<1/2*(1:ℝ)^s+1/2*(1/2:ℝ)^s at h
    rw [show (1/2:ℝ)*1+1/2*(1/2)=3/4 by norm_num,one_rpow] at h; linarith only [h]
  have reverse (s : ℝ) (ps : 0<s) (small : s<1) : 1+(1/2:ℝ)^s<2*(3/4:ℝ)^s := by
    have h := (strictConcaveOn_rpow ps small).2 (show (1:ℝ)∈Ici 0 by norm_num)
      (show (1/2:ℝ)∈Ici 0 by norm_num) (by norm_num) (by norm_num : (0:ℝ)<1/2)
      (by norm_num : (0:ℝ)<1/2) (by norm_num)
    change 1/2*(1:ℝ)^s+1/2*(1/2:ℝ)^s<((1/2:ℝ)*1+1/2*(1/2))^s at h
    rw [show (1/2:ℝ)*1+1/2*(1/2)=3/4 by norm_num,one_rpow] at h; linarith only [h]
  have edge : 2*A<1+C := by
    have h := mid (N:ℝ) (by exact_mod_cast (show 1<N by omega)); simpa [A,C] using h
  have pc : 0<C := by dsimp only [C]; positivity
  have pa : 0<A := by dsimp only [A]; positivity
  have less : C<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  refine ⟨?_,?_⟩
  · intro i; fin_cases i <;> dsimp [cells] <;> linarith only [edge,pc,pa,less]
  · intro n pn; let t : ℝ := N/n; let u := (3/4:ℝ)^t; let v := (1/2:ℝ)^t
    have pN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have dn : (0:ℝ)<n := by exact_mod_cast pn
    have pt : 0<t := div_pos pN dn; have pu : 0<u := rpow_pos_of_pos (by norm_num) _
    have pv : 0<v := rpow_pos_of_pos (by norm_num) _
    have powr (a : ℝ) (aa : 0≤a) : (a^t)^n=a^N := by
      rw [←rpow_mul_natCast aa,div_mul_cancel₀ _ dn.ne',rpow_natCast]
    have au : u^n=A := powr _ (by norm_num); have av : v^n=C := powr _ (by norm_num)
    constructor
    · rintro ⟨x,y,z,box,ex,ey,ez⟩; by_contra! big
      have mag (q v : ℝ) (pos : 0≤v) (eq : q^n=v^n) : |q|=v := by
        apply (pow_left_inj₀ (abs_nonneg q) pos pn.ne').mp
        rw [←abs_pow,eq,abs_of_nonneg (pow_nonneg pos _)]
      have mx := mag x u pu.le (ex.trans au.symm); have my := mag y u pu.le (ey.trans au.symm)
      have mz := mag z v pv.le (ez.trans av.symm)
      have gap := reverse t pt ((div_lt_one dn).mpr (by exact_mod_cast big))
      have l := box 0; have b := box 1; have c := box 2; have d := box 3
      dsimp [cells] at l b c d; change 1+v<2*u at gap
      rcases le_or_gt 0 x with hx|hx <;> rcases le_or_gt 0 y with hy|hy <;>
        simp_all only [abs_of_nonneg,abs_of_neg] <;> linarith [le_abs_self z,neg_le_abs z]
    · intro ok; have bound : 2*u≤1+v := by
        rcases ok.lt_or_eq with h|h
        · exact (mid t ((one_lt_div dn).mpr (by exact_mod_cast h))).le
        · subst n; dsimp only [u,v,t]; rw [div_self pN.ne']; norm_num
      have sm : v≤1 := rpow_le_one (by norm_num) (by norm_num) pt.le
      refine ⟨u,u,v,?_,au,au,av⟩; intro i; fin_cases i <;> dsimp [cells] <;>
        linarith only [bound,pu,pv,sm]

end MathlibExt.Probability
