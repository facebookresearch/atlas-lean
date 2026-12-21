/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Distance moments under repeated disjoint swaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures the fraction of disagreeing coordinates. The
count-distance observation under two rounds of random swaps is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RepeatedSwapDistanceMoments

/-- **Two means, a variance and a covariance for repeated random swaps.** For natural numbers
$d,u,v$ and real $p$, the panel is the tuple $(d+2p(u-v),\ d+4p(1-p)(u-v),\ V,\ (1-2p)V)$ with
$V=4(u+v)p(1-p)$, defined by these formulas on that whole domain. When $p\in[0,1]$ and the
counts come from a realisable disjoint-pair census (in particular $2v\le d$), with baseline
mismatch count $d$, $u$ disjoint swaps that would add two mismatches and $v$ that would remove
two, each toggling independently with chance $p$ at each round, these entries are read as the two
mean distances, the first-round variance and the covariance of the two readings; that reading
is not formalized here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines distance by the fraction of differing sites. These
count-distance moments for disjoint random transpositions are defined here. -/
def panel (d u v : ℕ) (p : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let s := (u:ℝ)+v; let a := (u:ℝ)-v; let V := 4*s*p*(1-p)
  ((d:ℝ)+2*p*a,(d:ℝ)+4*p*(1-p)*a,V,(1-2*p)*V)

/-- **The fair-swap ambiguity is the only one in a two-pass distance panel.** The theorem classifies
equality of these tuples. Only the reference side needs an interior rate $0<p<1$ and a positive
active count $u+v$. Two panels are equal exactly when the rate and total active count agree and
either all three counts agree or the common rate is one half and the baseline plus the signed swap
count agrees. Thus balanced gains do not obstruct rate recovery.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures coordinate disagreement. The repeated-swap moment
classification, including the fair-rate exception, is derived here. -/
theorem fibers (d u v D U V : ℕ) (p q : ℝ) (live : 0 < u + v) (hp : 0 < p ∧ p < 1) :
    panel d u v p=panel D U V q ↔ p=q ∧ u+v=U+V ∧
      ((d=D ∧ u=U ∧ v=V) ∨ (p=1/2 ∧ (d:ℤ)+u-v=(D:ℤ)+U-V)) := by
  constructor
  · intro e; simp only [panel,Prod.mk.injEq] at e; obtain ⟨m,n,var,cov⟩ := e
    have nz : 4*((u:ℝ)+v)*p*(1-p)≠0 := by
      have h : 0<(u:ℝ)+v := by exact_mod_cast live
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h.ne') hp.1.ne')
        (sub_ne_zero.mpr hp.2.ne')
    rw [← var] at cov; have rate := mul_right_cancel₀ nz cov; have pq : p=q := by linarith
    subst q
    have sum : (u:ℝ)+v=(U:ℝ)+V := by
      apply mul_right_cancel₀ (mul_ne_zero hp.1.ne' (sub_ne_zero.mpr hp.2.ne'))
      linear_combination var/4
    refine ⟨rfl,by exact_mod_cast sum,?_⟩; by_cases fair : p=1/2
    · right; refine ⟨fair,?_⟩; rw [fair] at m
      exact_mod_cast (show (d:ℝ)+u-v=(D:ℝ)+U-V by linarith only [m])
    · left; have nz2 : 1-2*p≠0 := by intro h; apply fair; linarith
      have diff : (u:ℝ)-v=(U:ℝ)-V := by
        apply mul_left_cancel₀ (mul_ne_zero hp.1.ne' nz2); linear_combination (n-m)/2
      have uu : u=U := by exact_mod_cast (show (u:ℝ)=U by linarith only [diff,sum])
      have vv : v=V := by exact_mod_cast (show (v:ℝ)=V by linarith only [diff,sum])
      subst U; subst V; exact ⟨by exact_mod_cast (show (d:ℝ)=D by linarith only [m]),rfl,rfl⟩
  · rintro ⟨rfl,s,(⟨rfl,rfl,rfl⟩|⟨rfl,z⟩)⟩
    · rfl
    · have h : (u:ℝ)+v=(U:ℝ)+V := by exact_mod_cast s
      have k : (d:ℝ)+u-v=(D:ℝ)+U-V := by exact_mod_cast z
      simp only [panel,Prod.mk.injEq]; exact ⟨by linarith,by linarith,by linarith,by ring⟩

end MathlibExt.InformationTheory.RepeatedSwapDistanceMoments
