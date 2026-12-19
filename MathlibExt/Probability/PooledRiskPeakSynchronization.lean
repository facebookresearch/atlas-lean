/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Worst common decision prior for two overlapping observation bins

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan studies comparison of finite laws by tests.
The exact shared-prior two-pivot audit of pooling loss is local.

For nonnegative masses, `loss` is meant as the extra prior-weighted Bayes error caused by
merging the cells of a bin: deciding cell by cell collects the positive part of each signed
advantage $(1-p)x_i-p$, while a single action for the bin takes the positive part of the sum.
This reading is not proved here.
-/

@[expose] public section

namespace MathlibExt.Probability.PooledRiskPeakSynchronization
open Finset

private def v (x p : ℝ) := (1-p)*x-p
private def plus {I : Type*} [Fintype I] (w x : I → ℝ) (p : ℝ) := ∑ i,w i*max 0 (v (x i) p)
private def minus {I : Type*} [Fintype I] (w x : I → ℝ) (p : ℝ) := ∑ i,w i*max 0 (-v (x i) p)

/-- **Excess binary decision loss when observations within a bin are pooled.**
For a finite index type $I$, real families $w=(w_i)_{i\in I}$ and $x=(x_i)_{i\in I}$ and a
real number $p$,
$$\mathrm{loss}(w,x,p)=\sum_{i\in I} w_i\max\bigl(0,(1-p)x_i-p\bigr)
-\max\Bigl(0,\sum_{i\in I} w_i\bigl((1-p)x_i-p\bigr)\Bigr).$$
No sign condition is imposed on $w$, $x$ or $p$. In the intended reading, $p$ is the prior
probability of the reference law and cell $i$ of a bin has reference mass $w_i$ and
likelihood ratio $x_i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares laws with event tests. The
prior-weighted binning loss is defined here. -/
def loss {I : Type*} [Fintype I] (w x : I → ℝ) (p : ℝ) :=
  (∑ i,w i*max 0 ((1-p)*x i-p))-max 0 (∑ i,w i*((1-p)*x i-p))

private theorem sides {I : Type*} [Fintype I] (w x : I → ℝ) (a p : ℝ)
    (nw : ∀ i, 0 ≤ w i) (nx : ∀ i, 0 ≤ x i) (pivot : (∑ i, w i * v (x i) a) = 0) :
    (p≤a → loss w x p=minus w x p) ∧ (a≤p → loss w x p=plus w x p) := by
  have mono {p q : ℝ} (h : p≤q) : (∑ i,w i*v (x i) q)≤∑ i,w i*v (x i) p := by
    apply sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (nw i); dsimp [v]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (nx i),h]
  change (p≤a → plus w x p-max 0 (∑ i,w i*v (x i) p)=minus w x p) ∧ _
  constructor
  · intro h; rw [max_eq_right (pivot ▸ mono h)]; dsimp [plus,minus]; rw [←sum_sub_distrib]
    apply sum_congr rfl; intro i _; rw [←mul_sub]; congr 1; grind
  · intro h
    change plus w x p-max 0 (∑ i,w i*v (x i) p)=_
    rw [max_eq_left ((mono h).trans_eq pivot),sub_zero]

private theorem monotones {I : Type*} [Fintype I] (w x : I → ℝ) (nw : ∀ i, 0 ≤ w i) (nx : ∀ i,
    0 ≤ x i) :
    Antitone (plus w x) ∧ Monotone (minus w x) := by
  have le (p q : ℝ) (h : p≤q) (i) : v (x i) q≤v (x i) p := by
    dsimp [v]; nlinarith only [h,mul_nonneg (sub_nonneg.mpr h) (nx i)]
  exact ⟨fun p q h ↦ sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (max_le_max_left 0 (le p q
      h i)) (nw i)),
    fun p q h ↦ sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (max_le_max_left 0 (neg_le_neg
        (le p q h i))) (nw i))⟩

private theorem chord {I : Type*} [Fintype I] (w x : I → ℝ) (nw : ∀ i, 0 ≤ w i) (e a b t : ℝ)
    (at' : a ≤ t) (tb : t ≤ b) :
    let f := fun s ↦ ∑ i,w i*max 0 (e*v (x i) s)
    (b-a)*f t≤(b-t)*f a+(t-a)*f b := by
  intro f
  dsimp only [f]
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have A := le_max_right 0 (e*v (x i) a); have B := le_max_right 0 (e*v (x i) b)
  have C := le_max_left 0 (e*v (x i) a); have D := le_max_left 0 (e*v (x i) b)
  have cell : (b-a)*max 0 (e*v (x i) t)≤(b-t)*max 0 (e*v (x i) a)+(t-a)*max 0 (e*v (x i) b) := by
    rcases le_total 0 (e*v (x i) t) with h|h
    · rw [max_eq_right h]; have l := mul_le_mul_of_nonneg_left A (sub_nonneg.mpr tb)
      have r := mul_le_mul_of_nonneg_left B (sub_nonneg.mpr at')
      calc
        _ = (b-t)*(e*v (x i) a)+(t-a)*(e*v (x i) b) := by dsimp [v]; ring
        _ ≤ _ := add_le_add l r
    · rw [max_eq_left h,mul_zero]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr tb) C) (mul_nonneg (sub_nonneg.mpr at') D)
  nlinarith only [mul_le_mul_of_nonneg_left cell (nw i)]

/-- **Two distinct pivots price the worst common prior even when the bins overlap.**
Let $I$ and $J$ be finite index types, and let $w,x:I\to\mathbb R$ and $u,y:J\to\mathbb R$
be nonnegative (the weights need not sum to $1$). Let $0<a<b<1$ satisfy
$\sum_{i\in I} w_i((1-a)x_i-a)=0$ and $\sum_{j\in J} u_j((1-b)y_j-b)=0$, and put
$G(t)=\mathrm{loss}(w,x,t)+\mathrm{loss}(u,y,t)$, where `loss` is the pooling loss. Then
$\max(G(a),G(b))$ is the greatest value of $G$ on $[0,1]$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan discusses comparing finite probability laws
by tests. The two-pivot common-prior audit of a coarsened binary decision rule is derived here.
-/
theorem worst {I J : Type*} [Fintype I] [Fintype J] (w x : I → ℝ) (u y : J → ℝ) (a b : ℝ)
    (nw : ∀ i, 0 ≤ w i) (nx : ∀ i, 0 ≤ x i) (nu : ∀ i, 0 ≤ u i) (ny : ∀ i, 0 ≤ y i)
    (pa : 0 < a) (ab : a < b) (pb : b < 1)
    (first : (∑ i, w i * ((1 - a) * x i - a)) = 0) (second : (∑ j, u j * ((1 - b) * y j - b)) = 0) :
    let G := fun t ↦ loss w x t+loss u y t
    IsGreatest (G '' Set.Icc 0 1) (max (G a) (G b)) := by
  intro G
  have f := sides w x a; have s := sides u y b
  have F (p) := f p nw nx first; have S (p) := s p nu ny second
  obtain ⟨fx,fy⟩ := monotones w x nw nx; obtain ⟨sx,sy⟩ := monotones u y nu ny
  have ai : a∈Set.Icc 0 1 := ⟨pa.le,(ab.trans pb).le⟩
  have bi : b∈Set.Icc 0 1 := ⟨(pa.trans ab).le,pb.le⟩
  constructor
  · rcases le_total (G a) (G b) with h|h
    · exact ⟨b,bi,(max_eq_right h).symm⟩
    · exact ⟨a,ai,(max_eq_left h).symm⟩
  · rintro _ ⟨t,_,rfl⟩; rcases le_total t a with lo|at'
    · apply le_trans _ (le_max_left ..); dsimp only [G]
      rw [(F t).1 lo,(F a).1 le_rfl,(S t).1 (lo.trans ab.le),(S a).1 ab.le]
      exact add_le_add (fy lo) (sy lo)
    rcases le_total b t with hi|tb
    · apply le_trans _ (le_max_right ..); dsimp only [G]
      rw [(F t).2 (ab.le.trans hi),(F b).2 ab.le,(S t).2 hi,(S b).2 le_rfl]
      exact add_le_add (fx hi) (sx hi)
    have C := chord w x nw 1 a b t at' tb; have D := chord u y nu (-1) a b t at' tb
    simp only [one_mul,neg_one_mul] at C D
    change (b-a)*plus w x t≤(b-t)*plus w x a+(t-a)*plus w x b at C
    change (b-a)*minus u y t≤(b-t)*minus u y a+(t-a)*minus u y b at D
    have mid : (b-a)*G t≤(b-t)*G a+(t-a)*G b := by
      dsimp only [G]
      rw [(F t).2 at',(F a).2 le_rfl,(F b).2 ab.le,(S t).1 tb,(S a).1 ab.le,(S b).1 le_rfl]
      linarith only [C,D]
    let M := max (G a) (G b)
    have l := mul_le_mul_of_nonneg_left (show G a≤M from le_max_left ..) (sub_nonneg.mpr tb)
    have r := mul_le_mul_of_nonneg_left (show G b≤M from le_max_right ..) (sub_nonneg.mpr at')
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr ab)).1
    change (b-a)*G t≤(b-a)*M
    linarith only [mid,l,r]

end MathlibExt.Probability.PooledRiskPeakSynchronization
