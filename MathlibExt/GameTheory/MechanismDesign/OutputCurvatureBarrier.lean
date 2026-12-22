/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # The curvature cost of supporting an interior output target -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OutputCurvatureBarrier
open Finset

/-- **Net payoff from deviating from a contract's target output.** Output is measured
relative to the target. The contract pays slope $s$ times the signed output change $x$,
less a penalty $k x^2$. Moving to that output may also save a signed amount $g$ in
production cost. The target's own payoff is normalized to zero. A target is weakly
implemented if every available deviation has nonpositive net payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, concerns incentives for
costly work. The finite output menu and its quadratic contract are defined here. -/
def gain (k s x g : ℝ) := g + s * x - k * x ^ 2

/-- **A worst pair of opposite deviations pins both the curvature barrier and the payment slope.**
Each lower output has positive shortfall $a_i$ and saves cost $g_i$; each higher output
has positive excess $b_j$ and saves $h_j$. The two menus are finite and nonempty. Mix
one deviation on each side so the mean output is the target. Its mean cost saving
divided by its mean squared displacement is $(g_i/a_i+h_j/b_j)/(a_i+b_j)$. If $B$ is
the largest such ratio, a nonnegative curvature implements weakly exactly for $k≥B$,
and strictly exactly for $k>B$. When $B>0$, at the least curvature the payment slope is
forced and both outputs in any maximizing pair tie the target. This holds even if
no single-output cost saving, considered alone, identifies the barrier.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, describes effort choices.
The pair certificate and strict implementation boundary are proved here. -/
theorem barrier {I J : Type*} [Finite I] [Finite J] [Nonempty I] [Nonempty J]
    (a g : I → ℝ) (b h : J → ℝ) (below : ∀ i, 0 < a i) (above : ∀ j, 0 < b j) :
    let R := fun i j => (g i / a i + h j / b j) / (a i + b j)
    let works := fun k s => (∀ i, gain k s (-a i) (g i)≤0) ∧ ∀ j, gain k s (b j) (h j)≤0
    let strict := fun k s => (∀ i, gain k s (-a i) (g i)<0) ∧ ∀ j, gain k s (b j) (h j)<0
    ∃ B : ℝ, (∃ i j, R i j=B) ∧ (∀ i j, R i j≤B) ∧
      (∀ k≥0, ((∃ s, works k s) ↔ B≤k) ∧ ((∃ s, strict k s) ↔ B<k)) ∧
      (0<B → ∀ i j, R i j=B → ∀ s, works B s → s=g i / a i - B * a i ∧
        gain B s (-a i) (g i)=0 ∧ gain B s (b j) (h j)=0) := by
  classical
  let _ := Fintype.ofFinite I; let _ := Fintype.ofFinite J
  intro R works strict
  let L := fun k i => g i / a i - k * a i; let U := fun k j => k * b j - h j / b j
  have left k s i : gain k s (-a i) (g i)=(L k i - s) * a i := by
    dsimp [gain, L]; field_simp [(below i).ne']; ring
  have right k s j : gain k s (b j) (h j)=(s - U k j) * b j := by
    dsimp [gain, U]; field_simp [(above j).ne']; ring
  have cross k i j : L k i - U k j=(R i j - k) * (a i + b j) := by
    dsimp [L, U, R]; rw [sub_mul, div_mul_cancel₀ _ (add_pos (below i) (above j)).ne']; ring
  have order k i j : (L k i≤U k j ↔ R i j≤k) ∧ (L k i<U k j ↔ R i j<k) := by
    have p := add_pos (below i) (above j); have e := cross k i j
    constructor <;> constructor <;> intro z <;> by_contra! nz <;>
      first | nlinarith only [e, z, mul_pos (sub_pos.mpr nz) p] |
        nlinarith only [e, nz, mul_neg_of_neg_of_pos (sub_neg.mpr z) p] |
        nlinarith only [e, z, mul_nonneg (sub_nonneg.mpr nz) p.le] |
        nlinarith only [e, nz, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z) p.le]
  have leProd {x y : ℝ} (p : 0<y) : x * y≤0 ↔ x≤0 := by
    constructor
    · intro h; by_contra! n; exact (mul_pos n p).not_ge h
    · exact fun h => mul_nonpos_of_nonpos_of_nonneg h p.le
  have ltProd {x y : ℝ} (p : 0<y) : x * y<0 ↔ x<0 := by
    constructor
    · intro h; by_contra! n; exact h.not_ge (mul_nonneg n p.le)
    · exact fun h => mul_neg_of_neg_of_pos h p
  have w k s : works k s ↔ (∀ i, L k i≤s) ∧ ∀ j, s≤U k j := by
    dsimp only [works]; simp_rw [left, right, leProd (below _),
      leProd (above _), sub_nonpos]
  have st k s : strict k s ↔ (∀ i, L k i<s) ∧ ∀ j, s<U k j := by
    dsimp only [strict]; simp_rw [left, right, ltProd (below _),
      ltProd (above _), sub_neg]
  obtain ⟨⟨i, j⟩, _, hi⟩ := exists_max_image univ (fun ij : I × J => R ij.1 ij.2) univ_nonempty
  let B := R i j; have mx i' j' : R i' j'≤B := hi (i', j') (mem_univ _)
  refine ⟨B,⟨i, j, rfl⟩, mx, ?_, ?_⟩
  · intro k _; obtain ⟨u, _, hu⟩ := exists_max_image univ (L k) univ_nonempty
    obtain ⟨v, _, hv⟩ := exists_min_image univ (U k) univ_nonempty
    constructor <;> constructor
    · rintro ⟨s, ok⟩; obtain ⟨lo, up⟩ := (w k s).1 ok; exact (order k i j).1.1 ((lo i).trans (up j))
    · intro le; refine ⟨L k u, (w _ _).2 ⟨fun i => hu i (mem_univ _), ?_⟩⟩
      exact fun j => (order k u j).1.2 ((mx u j).trans le)
    · rintro ⟨s, ok⟩; obtain ⟨lo, up⟩ := (st k s).1 ok
      exact (order k i j).2.1 ((lo i).trans (up j))
    · intro lt; have gap := (order k u v).2.2 ((mx u v).trans_lt lt)
      refine ⟨(L k u + U k v) / 2, (st _ _).2 ⟨?_, ?_⟩⟩
      · intro m; linarith only [gap, hu m (mem_univ _)]
      · intro m; linarith only [gap, hv m (mem_univ _)]
  · intro _ u v hit s ok; have e := cross B u v; rw [hit, sub_self, zero_mul, sub_eq_zero] at e
    obtain ⟨lo, up⟩ := (w B s).1 ok; have force := le_antisymm ((up v).trans_eq e.symm) (lo u)
    refine ⟨force, ?_, ?_⟩ <;> first | rw [left, force, sub_self, zero_mul] |
      rw [right, force, e, sub_self, zero_mul]

end MathlibExt.GameTheory.OutputCurvatureBarrier
