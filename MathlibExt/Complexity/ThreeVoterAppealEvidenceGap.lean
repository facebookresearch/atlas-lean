/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Pooled ballots and panel majorities leave a gap of avoidable errors in an appeal.**
There are $4k+1$ independent panels of three voters, $k\ge1$, and a fair prior on the
binary truth. At each panel all votes copy one voter with probability $r\in[0,1)$;
otherwise they are independent, with correctness $2/3$ in either case. An appeal reveals
which local verdicts were unanimous. In units where a split verdict has log evidence one,
let $h$ be the weight of a unanimous verdict: $2^h=(8+10r)/(1+8r)$. After cancelling
opposite verdicts of
the same kind, write $g,s$ for opposed unanimous and split counts. Their sum is odd and
at most $4k+1$. For all such profiles, voting by one verdict per panel is Bayes-optimal
exactly when $2kh\le2k+1$; pooling the raw ballots is Bayes-optimal exactly when
$3k-1\le kh$. Both criteria allow a Bayes tie. Every $1<h\le3$ is attainable by exactly
one copy rate, so the gap between the two criteria is genuine. The regression counts
three-voter tickets realizing a strict counterexample to each rule at the same copy rate.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite-coordinate sampling.
The split and unanimous evidence boundaries for the two aggregation rules are derived here. -/
theorem three_voter_appeal_evidence_gap (k : ℕ) (pk : 0 < k) :
    let ok := fun g s : ℕ => g+s≤4*k+1 ∧ Odd (g+s)
    let works := fun (m : ℕ) (h : ℝ) => ∀ g s,ok g s →
      ((m*g<s → h*g≤s) ∧ (s<m*g → (s:ℝ)≤h*g))
    let odds := fun r : ℝ => (8+10*r)/(1+8*r)
    (∀ h∈Ioc (1:ℝ) 3,∃! r : ℝ,r∈Ico (0:ℝ) 1 ∧ odds r=2^h) ∧
      ∀ h∈Ioc (1:ℝ) 3,
      (works 1 h ↔ h*(2*k)≤2*k+1) ∧ (works 3 h ↔ 3*k-1≤h*k) := by
  intro ok works odds
  constructor
  · intro h hh; let p := (2:ℝ)^h
    have lo : 2<p := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
        (by norm_num : (1:ℝ)<2) hh.1
    have hi : p≤8 := by
      have v := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hh.2
      norm_num at v; exact v
    have D : 0<8*p-10 := by linarith only [lo]
    let r := (8-p)/(8*p-10)
    have eq : r*(8*p-10)=8-p := div_mul_cancel₀ _ D.ne'
    have rr : r∈Ico (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hi) D.le,
      (div_lt_one D).mpr (by linarith only [lo])⟩
    have den : (1+8*r:ℝ)≠0 := by positivity [rr.1]
    refine ⟨r,⟨rr,(div_eq_iff den).mpr (by linear_combination -eq)⟩,?_⟩
    rintro s ⟨hs,e⟩; have w := (div_eq_iff (by positivity [hs.1] : (1+8*s:ℝ)≠0)).mp e
    apply mul_right_cancel₀ D.ne'; change 8+10*s=p*(1+8*s) at w; linear_combination -w-eq
  · intro h hh; have K : 0<(k:ℝ) := by exact_mod_cast pk
    have pos := zero_lt_one.trans hh.1; constructor
    · constructor
      · intro W; have good : ok (2*k) (2*k+1) := ⟨by omega,⟨2*k,by omega⟩⟩
        have z := (W _ _ good).1 (by omega); push_cast at z; exact z
      · intro bound g s good; obtain ⟨budget,odd⟩ := good; constructor
        · intro wins; have lim : g≤2*k := by omega
          have range : (g:ℝ)≤2*k := by exact_mod_cast lim
          have cost : 0≤2*(k:ℝ)-g := sub_nonneg.mpr range
          have v := mul_nonneg cost (sub_pos.mpr hh.1).le
          have z : (g:ℝ)+1≤s := by exact_mod_cast (show g+1≤s by omega)
          nlinarith only [v,z,bound]
        · intro wins; have le : (s:ℝ)≤g := by exact_mod_cast (show s≤g by omega)
          nlinarith only [le,mul_nonneg (show 0≤(g:ℝ) by positivity) (sub_pos.mpr hh.1).le]
    · constructor
      · intro W; have good : ok k (3*k-1) := by
          refine ⟨by omega,⟨2*k-1,by omega⟩⟩
        have z := (W _ _ good).2 (by omega)
        rw [Nat.cast_sub (by omega : 1≤3*k)] at z; push_cast at z; exact z
      · intro bound g s good; obtain ⟨budget,odd⟩ := good; constructor
        · intro wins; have ge : (3:ℝ)*g≤s := by exact_mod_cast (show 3*g≤s by omega)
          nlinarith only [ge,mul_nonneg (sub_nonneg.mpr hh.2) (show 0≤(g:ℝ) by positivity)]
        · intro wins; by_cases small : g≤k
          · have lim : (g:ℝ)≤k := by exact_mod_cast small
            have w : (s:ℝ)+1≤3*g := by exact_mod_cast (show s+1≤3*g by omega)
            nlinarith only [w,bound,mul_nonneg (sub_nonneg.mpr lim) (sub_nonneg.mpr hh.2)]
          · have lim : (k:ℝ)+1≤g := by exact_mod_cast (show k+1≤g by omega)
            have w : (s:ℝ)≤3*k := by exact_mod_cast (show s≤3*k by omega)
            have z := mul_nonneg (show 0≤(g:ℝ)-k-1 by linarith only [lim]) pos.le
            nlinarith only [w,bound,z,hh.1.le]

end MathlibExt.Probability
