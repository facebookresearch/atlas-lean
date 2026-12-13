/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Best independent follow-up to a fixed search lottery -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.IndependentRepeatPrizes
open Finset

/-- **Expected prize at a hidden location in two independent searches.** If the
first draw reaches the location with probability $p$ and the second with probability
$s$, the prize $v$ is paid on the first hit, or on a second hit after a first miss.
The lotteries may differ but the second draw is independent of the first, not a
response to an observed guess. A second hit never earns a second payment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, concerns randomized
choices. The two independent lotteries and the one-prize rule are specified here. -/
def reward (v p s : ℝ) := v * (p + (1 - p) * s)

/-- **A tailored second draw can improve all location payoffs strictly at once.**
On a nonempty finite roster choose a positive reference lottery $q$ of total one,
and give site $i$ prize $1/a_i$ for $a_i=q_i(2-q_i)$. The reference pair $(q,q)$
pays exactly one at every hidden site. Fix any nonnegative first lottery $p$ of
total one with $p_i<a_i$ at every site. The best guaranteed reward using a second
independent draw is $1+E/W$, where $E$ sums $(p_i-q_i)^2/(1-p_i)$ and $W$ sums
$a_i/(1-p_i)$. There is exactly one second lottery attaining this guarantee: start
with $(a_i-p_i)/(1-p_i)$ at each site and add $(E/W)a_i/(1-p_i)$. Its expected
reward is the same at all sites. The improvement over one is strictly positive
unless $p=q$. No assumption about a distribution of hidden locations is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, compares mixed
choices. The independent follow-up and its uniform improvement are derived here. -/
theorem followup {I : Type*} [Fintype I] [Nonempty I] (q p : I → ℝ)
    (ref : (∀ i, 0 < q i) ∧ (∑ i, q i) = 1) (first : (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1)
    (below : ∀ i, p i < q i * (2 - q i)) :
    let a := fun i => q i * (2 - q i); let v := fun i => 1 / a i
    let b := fun i => a i / (1 - p i); let W := ∑ i, b i
    let e := fun i => (p i - q i) ^ 2 / (1 - p i); let E := ∑ i, e i
    let G := 1 + E / W; let s := fun i => (a i - p i) / (1 - p i) + (E / W) * b i
    let law := fun u : I → ℝ => (∀ i, 0≤u i) ∧ (∑ i, u i)=1
    law s ∧ (∀ i, reward (v i) (q i) (q i)=1 ∧ reward (v i) (p i) (s i)=G) ∧
      (∀ u, law u → ((∀ i, G≤reward (v i) (p i) (u i)) ↔ u=s)) ∧
      1≤G ∧ (G=1 ↔ p=q) := by
  classical
  intro a v b W e E G s law
  have cap i : q i≤1 := by rw [← ref.2]; exact single_le_sum (fun j _ => (ref.1 j).le) (mem_univ i)
  have ap i : 0<a i := mul_pos (ref.1 i) (by linarith only [cap i])
  have dp i : 0<1 - p i := by
    have high : q i * (2 - q i)≤1 := by nlinarith only [sq_nonneg (1 - q i)]
    linarith only [below i, high]
  have bp i : 0<b i := div_pos (ap i) (dp i)
  have wp : 0<W := sum_pos (fun i _ => bp i) univ_nonempty
  have pos i : 0≤e i := div_nonneg (sq_nonneg _) (dp i).le
  have ep : 0≤E := sum_nonneg (fun i _ => pos i)
  have direct i : (a i - p i) / (1 - p i)=2 * q i - p i - e i := by
    dsimp [a, e]; field_simp [(dp i).ne']; ring
  have mass : (∑ i, s i)=1 := by
    dsimp only [s]; simp_rw [direct]; rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum,← mul_sum, ref.2, first.2]; change 2 * 1 - 1 - E + E / W * W=1
    rw [div_mul_cancel₀ _ wp.ne']; ring
  have eq i : reward (v i) (p i) (s i)=G := by
    dsimp [reward, v, s, b, G]; field_simp [(dp i).ne', (ap i).ne', wp.ne']; ring
  have pin u (hu : law u) (h : ∀ i, G≤reward (v i) (p i) (u i)) : u=s := by
    have ge i : s i≤u i := by
      have z := (eq i).le.trans (h i); dsimp only [reward] at z
      have less := (mul_le_mul_iff_of_pos_left (one_div_pos.mpr (ap i))).mp z
      apply (mul_le_mul_iff_of_pos_left (dp i)).mp; linarith only [less]
    have total : ∑ i, (u i - s i)=0 := by rw [sum_sub_distrib, hu.2, mass, sub_self]
    funext i; have z := single_le_sum (fun j (_ : j ∈ univ) => sub_nonneg.mpr (ge j)) (mem_univ i)
    rw [total] at z; linarith only [z, ge i]
  have nn i : 0≤s i := add_nonneg (div_nonneg (sub_nonneg.mpr (below i).le) (dp i).le)
    (mul_nonneg (div_nonneg ep wp.le) (bp i).le)
  refine ⟨⟨nn, mass⟩, ?_, fun u hu => ⟨pin u hu, fun same i => same ▸ (eq i).ge⟩, ?_, ?_, ?_⟩
  · intro i; refine ⟨?_, eq i⟩; dsimp [reward, v]
    rw [show q i + (1 - q i) * q i=a i by dsimp [a]; ring]
    field_simp [(ap i).ne']
  · change 1≤1 + E / W; linarith only [div_nonneg ep wp.le]
  · intro same; have z : E / W=0 := by change 1 + E / W=1 at same; linarith only [same]
    have zero := (div_eq_zero_iff.mp z).resolve_right wp.ne'; funext i
    have bound := single_le_sum (fun j (_ : j ∈ univ) => pos j) (mem_univ i)
    have zi : e i=0 := le_antisymm (bound.trans_eq zero) (pos i)
    have zi' := (div_eq_zero_iff.mp zi).resolve_right (dp i).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp zi')
  · rintro rfl; simp [G, E, e]

end MathlibExt.GameTheory.IndependentRepeatPrizes
