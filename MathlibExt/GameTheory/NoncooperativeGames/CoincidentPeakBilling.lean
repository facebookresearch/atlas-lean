/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Two-period load shaping under coincident-peak billing -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CoincidentPeakBilling
open Finset Set

/-- **Peak bill and private discomfort, relative to a flat schedule.** Each customer
uses $1+x$ units in one period and $1-x$ in the other, for $-1≤x≤1$, and prefers a
shift $a$ in the same interval at quadratic cost. The common positive rate $p$ applies
to usage in whichever period has greater total demand. If the aggregate signed shift
$S$ is zero, use the average of the two bills. The constant baseline bill is omitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The tie rule and coincident-peak billing experiment are specified here. -/
def cost (p a S x : ℝ) := (x - a) ^ 2 / 2 + if 0<S then p * x else if S<0 then -p * x else 0

/-- **Perfect aggregate balance does not guarantee an equilibrium under peak pricing.**
Take a finite roster, possibly empty, and any positive peak rate. Preferred shifts
lie in the closed interval from minus one to one and sum to zero. A feasible profile
is a pure equilibrium if and only if every customer uses equal quantities in the two
periods and every preferred shift lies between minus and plus the rate. The comparison
allows every feasible real unilateral change and recomputes the busiest period after
it. Thus if even one preference lies outside that band, no pure equilibrium exists.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns best replies.
The equilibrium test for the discontinuous bill is derived here. -/
theorem equilibrium {I : Type*} [Fintype I] (p : ℝ) (rate : 0 < p) (a : I → ℝ)
    (box : ∀ i, a i ∈ Set.Icc (-1) 1) (preferred : (∑ i, a i) = 0) (x : I → ℝ) :
    let best := fun S t b : ℝ => t ∈ Set.Icc (-1) 1 ∧ ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      cost p b S t≤cost p b (S + z - t) z
    (∀ i, best (∑ j, x j) (x i) (a i)) ↔ ∀ i, x i=0 ∧ |a i|≤p := by
  intro best
  have sym b S t : cost p (-b) (-S) (-t)=cost p b S t := by
    dsimp [cost]; split_ifs <;> first | exfalso; linarith | ring
  have flip b S t (h : best S t b) : best (-S) (-t) (-b) := by
    refine ⟨⟨by linarith only [h.1.2], by linarith only [h.1.1]⟩, ?_⟩; intro z hz
    have v := h.2 (-z) ⟨by linarith only [hz.2], by linarith only [hz.1]⟩
    rw [sym]; rw [← sym b (S+-z - t) (-z)] at v; convert v using 2 <;> ring
  have pos S t b (sg : 0<S) (hb : b ∈ Set.Icc (-1 : ℝ) 1) (h : best S t b) : t≤b := by
    by_contra! gt; let z := max b (t - S / 2)
    have left : b≤z := le_max_left ..; have right : z<t := max_lt gt (by linarith)
    have stays : 0<S + z - t := by have e : t - S / 2≤z := le_max_right ..; linarith
    have v := h.2 z ⟨hb.1.trans left, right.le.trans h.1.2⟩
    dsimp [cost] at v; rw [ite_eq_left sg, ite_eq_left stays] at v
    nlinarith only [v, mul_pos rate (sub_pos.mpr right),
      mul_nonneg (sub_nonneg.mpr right.le) (show 0≤t + z - 2 * b by linarith only [left, gt])]
  have zero t b (h : best 0 t b) : t≤0 := by
    by_contra! gt
    let G := fun z : ℝ => (z - b) ^ 2 / 2 - p * z
    have bound : Set.Ioo 0 t ⊆ {z | cost p b 0 t≤G z} := by
      intro z hz; have v := h.2 z ⟨by linarith only [hz.1], hz.2.le.trans h.1.2⟩
      have s : 0 + z - t<0 := by linarith only [hz.2]
      dsimp [cost] at v; dsimp [G, cost]; split_ifs at v ⊢ <;> linarith
    have cl : IsClosed {z | cost p b 0 t≤G z} := isClosed_le continuous_const (by fun_prop)
    have mem : t ∈ closure (Set.Ioo 0 t) := by rw [closure_Ioo gt.ne]; exact ⟨gt.le, le_rfl⟩
    have v := cl.closure_subset_iff.mpr bound mem; change cost p b 0 t≤G t at v
    dsimp [cost, G] at v; simp only [lt_irrefl,↓reduceIte, add_zero] at v
    linarith only [v, mul_pos rate gt]
  have band b (hb : b ∈ Set.Icc (-1 : ℝ) 1) (h : best 0 0 b) : b≤p := by
    by_contra! gt; let z := b - p; have zp : 0<z := sub_pos.mpr gt
    have v := h.2 z ⟨by linarith, by dsimp [z]; linarith only [rate, hb.2]⟩
    dsimp [cost] at v; simp only [zero_add, sub_zero, lt_irrefl,↓reduceIte, ite_eq_left zp] at v
    dsimp [z] at v; nlinarith only [v, sq_pos_of_pos (sub_pos.mpr gt)]
  constructor
  · intro h; let S := ∑ j, x j
    have noPos (A X : I → ℝ) (bA : ∀ i, A i ∈ Set.Icc (-1 : ℝ) 1) (sA : (∑ i, A i)=0)
        (bh : ∀ i, best (∑ j, X j) (X i) (A i)) : ¬0<∑ i, X i := by
      intro g; have ub := sum_le_sum (s := univ) (fun i _ => pos _ _ _ g (bA i) (bh i))
      linarith only [ub, sA, g]
    have upper := noPos a x box preferred h
    have lower := noPos (fun i => -a i) (fun i => -x i)
        (fun i => ⟨by linarith only [(box i).2], by linarith only [(box i).1]⟩)
        (by simp [preferred]) (fun i => by simpa using flip _ _ _ (h i))
    simp only [sum_neg_distrib] at lower; have flat : (∑ j, x j)=0 := by linarith
    intro i; have z := h i; rw [flat] at z
    have f : best 0 (-x i) (-a i) := by simpa using flip _ _ _ z
    have xi : x i=0 := by linarith only [zero _ _ z, zero _ _ f]
    rw [xi] at z f; simp only [neg_zero] at f
    exact ⟨xi, abs_le.mpr ⟨by linarith only [band _ ⟨by linarith only [(box i).2],
      by linarith only [(box i).1]⟩ f], band _ (box i) z⟩⟩
  · intro h i; have f j := (h j).1; simp only [f, sum_const_zero]
    refine ⟨by constructor <;> norm_num, ?_⟩; intro z _; have b := abs_le.mp (h i).2
    dsimp [cost]; simp only [sub_zero, zero_add, lt_irrefl,↓reduceIte, add_zero]
    split_ifs with g v
    · nlinarith only [sq_nonneg z, mul_nonneg g.le (sub_nonneg.mpr b.2)]
    · nlinarith only [sq_nonneg z, mul_nonneg (neg_nonneg.mpr v.le)
          (show 0≤a i + p by linarith only [b.1])]
    · have e : z=0 := by linarith
      subst z; simp

end MathlibExt.GameTheory.CoincidentPeakBilling
