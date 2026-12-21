/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Discordance bands under a common odds multiplier

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§3.5, Definition 3.21, p. 64. Vadhan considers marginal and joint output laws. Here two
experiments with the same single-bit laws differ only in their reuse of a hidden source.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedOddsDiscordanceIslands
open Finset Real

/-- **One-bit success probability at a given log odds.**
The input $z$ is real. Multiplying odds by a positive constant translates $z$ by
its logarithm. Two independent bits with the same success probability $p$ disagree
with probability $2p(1-p)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§3.5, Definition 3.21, p. 64. Vadhan compares marginal and joint distributions. This
parametrization describes the marginal of a bit under a common odds change. -/
noncomputable def bit (z : ℝ) := exp z / (1+exp z)

private theorem sumOne (z : ℝ) : bit z + bit (-z) = 1 := by
  unfold bit; rw [exp_neg]; field_simp [exp_ne_zero]; ring

private theorem inc : StrictMono bit := by
  intro x y xy; dsimp [bit]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [exp_lt_exp.mpr xy]

private theorem tail (z L : ℝ) (h : L ≤ |z|) : bit z * (1 - bit z) ≤ exp (-L) := by
  have low (x : ℝ) : bit x*(1-bit x)≤exp x := by
    have b0 : 0≤bit x := by dsimp [bit]; positivity
    have ub : bit x≤exp x := by
      apply (div_le_iff₀ (by positivity : 0<1+exp x)).mpr
      nlinarith only [sq_nonneg (exp x)]
    exact (mul_le_of_le_one_right b0 (by linarith)).trans ub
  rcases le_or_gt 0 z with l|r
  · rw [abs_of_nonneg l] at h; have e := sumOne z
    have same : bit z*(1-bit z)=bit (-z)*(1-bit (-z)) := by
      rw [show bit (-z)=1-bit z by linarith only [e]]; ring
    rw [same]; exact (low _).trans (exp_le_exp.mpr (by linarith only [h]))
  · exact (low _).trans (exp_le_exp.mpr (by rw [abs_of_neg r] at h; linarith only [h]))

/-- **Reusing the latent source creates arbitrarily many separated discordance bands.**
Choose $n+1$ equally likely states with log odds $(2i-n)L$, $0≤i≤n$, where
$L=\log(16(n+1))$. At a tilt $t$ add $t$ to every log odds. Write $M(t)$ for
the mean success probability. If the same state supplies two independent bits,
their disagreement probability reaches at least $1/(2(n+1))$ at each of the
$n+1$ individual centers and is at most $1/(8(n+1))$ at each intervening midpoint.
If the state is independently redrawn for the second bit, the two one-bit laws
are unchanged, yet their disagreement $2M(t)(1-M(t))$ is strictly smaller at
every nonzero tilt than at zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§3.5, Definition 3.21, p. 64. Vadhan distinguishes marginal and joint behavior. The two coupling
protocols and the separation of their high-disagreement regions are proved here. -/
theorem islands (n : ℕ) :
    let N := (n:ℝ)+1; let L := log (16*N); let shift := fun i : ℕ ↦ (2*(i:ℝ)-n)*L
    let mean := fun t : ℝ ↦ (∑ i∈range (n+1),bit (t+shift i))/N
    let shared := fun t : ℝ ↦ 2*(∑ i∈range (n+1),bit (t+shift i)*(1-bit (t+shift i)))/N
    let redraw := fun t : ℝ ↦ 2*mean t*(1-mean t)
    (∀ j≤n,1/(2*N)≤shared (-shift j)) ∧
      (∀ j<n,shared (-shift j-L)≤1/(8*N)) ∧
      mean 0=1/2 ∧ ∀ t : ℝ,t≠0 → redraw t<redraw 0 := by
  intro N L shift mean shared redraw
  have pn : 0<N := by dsimp [N]; positivity
  have pl : 0<L := log_pos (by dsimp [N]; nlinarith only [Nat.cast_nonneg n (α:=ℝ)])
  have marg (x : ℝ) : 0≤bit x ∧ bit x≤1 := ⟨by dsimp [bit]; positivity,
    (div_le_one (by positivity : 0<1+exp x)).mpr (by linarith)⟩
  have pivot j (hj : j≤n) : 1/(2*N)≤shared (-shift j) := by
    let f := fun i ↦ bit (-shift j+shift i)*(1-bit (-shift j+shift i))
    have le := single_le_sum (s:=range (n+1)) (f:=f) (fun i _ ↦ mul_nonneg (marg _).1
        (sub_nonneg.mpr (marg _).2)) (mem_range.mpr (show j<n+1 by omega))
    have val : f j=1/4 := by norm_num [f,bit]
    rw [val] at le; change 1/(2*N)≤2*(∑ i∈range (n+1),f i)/N
    apply (le_div_iff₀ pn).mpr; field_simp [pn.ne']; linarith only [le]
  have valley (j : ℕ) : shared (-shift j-L)≤1/(8*N) := by
    have line (i : ℕ) : L≤|-shift j-L+shift i| := by
      have e : -shift j-L+shift i=(2*(i:ℝ)-2*j-1)*L := by dsimp [shift]; ring
      rw [e,abs_mul,abs_of_pos pl]; apply le_mul_of_one_le_left pl.le
      rw [le_abs]; rcases le_or_gt i j with lo|hi
      · right; have h : (i:ℝ)≤j := by exact_mod_cast lo
        linarith only [h]
      · left; have h : (j:ℝ) + 1 ≤ (i:ℝ) := by exact_mod_cast hi
        linarith only [h]
    have sum := sum_le_sum (s:=range (n+1)) (fun i _ ↦ tail _ L (line i))
    rw [sum_const,card_range,nsmul_eq_mul] at sum
    rw [exp_neg,exp_log (by positivity : 0<16*N)] at sum
    change 2*_/N≤1/(8*N); apply (div_le_iff₀ pn).mpr
    have id : (↑(n+1:ℕ):ℝ)*(16*N)⁻¹=1/16 := by push_cast; change N*(16*N)⁻¹=_; field_simp
    rw [id] at sum; field_simp [pn.ne']; linarith only [sum]
  have flip i (hi : i∈range (n+1)) : shift (n+1-1-i)= -shift i := by
    have le : i≤n := by simpa [Nat.lt_succ_iff] using mem_range.mp hi
    dsimp [shift]; rw [Nat.cast_sub le]; ring
  have reflect := sum_range_reflect (fun i ↦ bit (shift i)) (n+1)
  have mat := sum_congr (s₁:=range (n+1)) rfl (fun i hi ↦ congrArg bit (flip i hi))
  rw [mat] at reflect
  have pair : (∑ i∈range (n+1),(bit (shift i)+bit (-shift i)))=N := by simp [sumOne,N]
  rw [sum_add_distrib,reflect] at pair
  have half : mean 0=1/2 := by
    dsimp only [mean]
    simp only [zero_add]
    apply (div_eq_iff pn.ne').mpr
    linarith only [pair]
  have mono : StrictMono mean := by
    intro x y xy; apply div_lt_div_of_pos_right _ pn
    exact sum_lt_sum_of_nonempty (⟨0,mem_range.mpr (Nat.succ_pos _)⟩) (fun i _ ↦ inc (by
        linarith only [xy]))
  refine ⟨pivot,fun j _ ↦ valley j,half,?_⟩
  intro t nt; have ne := mono.injective.ne nt; dsimp only [redraw]; rw [half] at ne ⊢
  nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

end MathlibExt.Probability.SharedOddsDiscordanceIslands
