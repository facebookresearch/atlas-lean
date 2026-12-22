/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset
open scoped symmDiff

/-- **The two-row likelihood test for binary noise is a nearest-input test.**
Fix $n$ and a flip probability $0<p<1/2$. Points of the cube are the subsets of the $n$
coordinates. For an input $x$ and an output $z$ let $P(x,z)=w(|x\triangle z|)$, where
$w(k)=p^k(1-p)^{n-k}$: the probability of $z$ when each coordinate of $x$ is flipped
independently with probability $p$. For every $x$, $\sum_z P(x,z)=1$. For inputs $x,y$ and an
event $A$ (a set of outputs) let the gain of $A$ be $\sum_{z\in A}\bigl(P(x,z)-P(y,z)\bigr)$.
For all inputs $x,y$, the event of outputs $z$ with $|x\triangle z|<|y\triangle z|$ has the
largest gain among all events. For the particular pair where $x$ is the empty set and $y$ is the
set of all $n$ coordinates, this largest gain equals the sum of
$\binom nk\bigl(w(k)-w(n-k)\bigr)$ over the $k\in\{0,\dots,n\}$ with $k<n-k$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.40, p. 53, specifies the independent-coordinate noise law
with bit-flip probability (1−ρ)/2. The maximizing signed row-difference event and the exact
binomial formula for the pair of the empty set and the full set are proved here for flip
probability strictly between zero and one-half; they are not part of that definition. -/
theorem hamming_noise_row_testing (n : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let w := fun k : ℕ => p^k * (1-p)^(n-k)
    let P := fun x z : Finset (Fin n) => w (x ∆ z).card
    let B := fun x y : Finset (Fin n) => univ.filter fun z => (x ∆ z).card < (y ∆ z).card
    let gain := fun x y (A : Finset (Finset (Fin n))) => ∑ z ∈ A, (P x z - P y z)
    (∀ x, (∑ z, P x z) = 1) ∧
      (∀ x y, IsGreatest (Set.range (gain x y)) (gain x y (B x y))) ∧
      gain ∅ univ (B ∅ univ) = ∑ k ∈ range (n+1), (n.choose k : ℝ) *
        (if k < n-k then w k - w (n-k) else 0) := by
  classical
  intro w P B gain
  have q : 0 < 1-p := by linarith [hp.2]
  have dec (k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) : w l < w k ↔ k < l := by
    have form j (hj : j ≤ n) : w j = (1-p)^n * (p/(1-p))^j := by
      dsimp [w]; rw [div_pow]; field_simp [q.ne']
      rw [show (1-p)^n=(1-p)^(n-j)*(1-p)^j by rw [←pow_add,Nat.sub_add_cancel hj]]; ring
    rw [form k hk,form l hl,mul_lt_mul_iff_right₀ (pow_pos q n)]
    exact pow_lt_pow_iff_right_of_lt_one₀ (div_pos hp.1 q) ((div_lt_one q).mpr (by linarith [hp.2]))
  have norm x : ∑ z, P x z = 1 := by
    let e : Finset (Fin n) ≃ Finset (Fin n) := (show Function.Involutive (fun z => x ∆ z) from
      fun _ => symmDiff_symmDiff_cancel_left ..).toPerm
    calc ∑ z, P x z = ∑ z : Finset (Fin n), w z.card := Fintype.sum_equiv e _ _ fun _ => rfl
         _ = 1 := by simpa [w] using Fintype.sum_pow_mul_eq_add_pow (Fin n) p (1-p)
  have sign x y z : 0 < P x z - P y z ↔ z ∈ B x y := by
    dsimp only [P,B]; simp only [mem_filter,mem_univ,true_and,sub_pos]
    exact dec _ _ (by simpa using (x ∆ z).card_le_univ) (by simpa using (y ∆ z).card_le_univ)
  refine ⟨norm, ?_, ?_⟩
  · intro x y; refine ⟨⟨_,rfl⟩,?_⟩; rintro _ ⟨A,rfl⟩
    have f (s : Finset (Finset (Fin n))) : gain x y s = ∑ z, if z ∈ s then P x z-P y z else 0 := by
      simp [gain]
    rw [f,f]; apply sum_le_sum; intro z _; split_ifs with h1 h2 h3
    · rfl
    · exact le_of_not_gt (fun h => h2 ((sign x y z).mp h))
    · exact ((sign x y z).mpr h3).le
    · rfl
  · dsimp only [gain,B,P]; rw [sum_filter]
    have counts z : ((∅ : Finset (Fin n)) ∆ z).card = z.card ∧
        ((univ : Finset (Fin n)) ∆ z).card = n-z.card := by
      have h : (univ : Finset (Fin n)) ∆ z = univ \ z := by ext i; simp [mem_symmDiff]
      rw [h,card_sdiff_of_subset (subset_univ z),card_univ,Fintype.card_fin]
      exact ⟨congrArg Finset.card (show ∅ ∆ z = z by ext i; simp [mem_symmDiff]),rfl⟩
    simp_rw [(counts _).1,(counts _).2]; rw [← powerset_univ]
    simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_powerset_apply_card (x := (univ : Finset (Fin n)))
        (fun k => if k < n-k then w k-w (n-k) else 0)

end MathlibExt.Probability
