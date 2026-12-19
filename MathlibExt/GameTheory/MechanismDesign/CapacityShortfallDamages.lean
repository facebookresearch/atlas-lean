/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Damages for unmatched capacity between complementary firms -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CapacityShortfallDamages

/-- **Net payoff to one of two capacity suppliers.** Ordered capacities $x,y$ are
nonnegative real numbers. Sales equal the smaller capacity. The firm with capacity
$x$ receives share $a$ of sales, pays its own cost $x^2/2$, receives $u$ per unit of
its excess capacity and pays $v$ per unit of its shortfall. Damages are nonnegative
and go entirely to the other supplier, whose sales share is $1-a$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the unilateral
comparison. The complementary production and directional payments are defined here. -/
def profit (a u v x y : ℝ) := a * min x y + u * max 0 (x - y) - v * max 0 (y - x) - x ^ 2 / 2

/-- **Only one directional damage contract selects equal efficient capacities.** Give
the first supplier revenue share $0<a<1/2$. Each firm chooses any nonnegative real
capacity, anticipating the other firm's fixed choice. For arbitrary nonnegative
rates $u,v$, the profile where both choose one half is the unique pure equilibrium
exactly when $u=1/2$ and $v=1/2-a$. These rates make one half strictly best for the
smaller-share supplier against every rival capacity, not just at equilibrium. The
half-capacity benchmark maximizes sales less the two quadratic costs; payments
between the firms do not enter that benchmark.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
actions. The unique coordinating rates and dominance conclusion are derived here. -/
theorem coordinate (a u v : ℝ) (share : 0 < a ∧ a < 1 / 2) (rates : 0 ≤ u ∧ 0 ≤ v) :
    let best := fun s r d x y : ℝ => 0≤x ∧ ∀ z≥0, profit s r d z y≤profit s r d x y
    let eq := fun x y => best a u v x y ∧ best (1 - a) v u y x
    ((∀ x y, eq x y ↔ x=1 / 2 ∧ y=1 / 2) ↔ u=1 / 2 ∧ v=1 / 2 - a) ∧
      (u=1 / 2 → v=1 / 2 - a → ∀ y≥0,∀ x≥0, x≠1 / 2 → profit a u v x y<profit a u v (1 / 2) y) := by
  intro best eq
  have below s r d x y (h : x≤y) : profit s r d x y=(s + d) * x - d * y - x ^ 2 / 2 := by
    dsimp [profit]; rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h),
      max_eq_right (sub_nonneg.mpr h)]; ring
  have above s r d x y (h : y≤x) : profit s r d x y=r * x + (s - r) * y - x ^ 2 / 2 := by
    dsimp [profit]; rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h),
      max_eq_left (sub_nonpos.mpr h)]; ring
  have matchAt s r d t (pos : 0≤s + d) (nn : 0≤t) : best s r d t t ↔ r≤t ∧ t≤s + d := by
    constructor
    · rintro ⟨_, win⟩; constructor
      · by_contra! hi; have w := win r (nn.trans hi.le)
        rw [above _ _ _ _ _ hi.le, above _ _ _ _ _ le_rfl] at w
        nlinarith only [w, sq_pos_of_ne_zero (sub_ne_zero.mpr hi.ne')]
      · by_contra! lo; have w := win (s + d) pos
        rw [below _ _ _ _ _ lo.le, below _ _ _ _ _ le_rfl] at w
        nlinarith only [w, sq_pos_of_ne_zero (sub_ne_zero.mpr lo.ne)]
    · rintro ⟨lo, hi⟩; refine ⟨nn, ?_⟩; intro z _; rcases le_total z t with l|g
      · rw [below _ _ _ _ _ l, below _ _ _ _ _ le_rfl]
        nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hi), sq_nonneg (z - t)]
      · rw [above _ _ _ _ _ g, above _ _ _ _ _ le_rfl]
        nlinarith only [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr lo), sq_nonneg (z - t)]
  have diag t (nn : 0≤t) : eq t t ↔ max u v≤t ∧ t≤min (a + v) (1 - a + u) := by
    dsimp [eq]; rw [matchAt _ _ _ t (by linarith only [share.1, rates.2]) nn,
      matchAt _ _ _ t (by linarith only [share.2, rates.1]) nn, max_le_iff, le_min_iff]; tauto
  have dom (U : u=1 / 2) (V : v=1 / 2 - a) (y x : ℝ) (ne : x≠1 / 2) :
      profit a u v x y<profit a u v (1 / 2) y := by
    have simple z : profit a u v z y=z / 2 + (a - 1 / 2) * y - z ^ 2 / 2 := by
      rcases le_total z y with h | h
      · rw [below _ _ _ _ _ h, V]; ring
      · rw [above _ _ _ _ _ h, U]; ring
    rw [simple, simple]; nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  refine ⟨⟨?_, ?_⟩, fun U V y _ x _ ne => dom U V y x ne⟩
  · intro only; have inBand := (diag (1 / 2) (by norm_num)).1 ((only ..).2 ⟨rfl, rfl⟩)
    let lo := max u v; let hi := min (a + v) (1 - a + u)
    have lp : 0≤lo := rates.1.trans (le_max_left ..); have ord : lo≤hi := inBand.1.trans inBand.2
    have L := ((only lo lo).1 ((diag lo lp).2 ⟨le_rfl, ord⟩)).1
    have H := ((only hi hi).1 ((diag hi (lp.trans ord)).2 ⟨ord, le_rfl⟩)).1
    dsimp [lo] at L; dsimp [hi] at H
    have high : 1 / 2<1 - a + u := by linarith only [share.2, rates.1]
    have AV : a + v=1 / 2 := by
      rcases le_total (a + v) (1 - a + u) with z|z
      · rwa [min_eq_left z] at H
      · rw [min_eq_right z] at H; linarith only [high, H]
    have uv : v<u := by
      by_contra! no; rw [max_eq_right no] at L; linarith only [L, AV, share.1]
    rw [max_eq_left uv.le] at L; exact ⟨L, by linarith only [AV]⟩
  · rintro ⟨U, V⟩ x y; constructor
    · rintro ⟨bx, byy⟩; have X : x=1 / 2 := by
        by_contra ne; exact (dom U V y x ne).not_ge (bx.2 _ (by norm_num))
      subst x; refine ⟨rfl, ?_⟩; by_contra ne; have z := byy.2 (1 / 2) (by norm_num)
      rcases lt_or_gt_of_ne ne with l|g
      · rw [below _ _ _ _ _ le_rfl, below _ _ _ _ _ l.le] at z
        rw [U] at z; nlinarith only [z, sq_pos_of_ne_zero (sub_ne_zero.mpr ne),
          mul_pos (sub_pos.mpr l) (show 0<1 - a by linarith only [share.2])]
      · rw [above _ _ _ _ _ le_rfl, above _ _ _ _ _ g.le, V] at z
        nlinarith only [z, sq_pos_of_ne_zero (sub_ne_zero.mpr ne), mul_pos (sub_pos.mpr g) share.1]
    · rintro ⟨rfl, rfl⟩; apply (diag _ (by norm_num)).2
      rw [U, V, max_le_iff, le_min_iff]; constructor <;> constructor <;> linarith [share.1, share.2]

end MathlibExt.GameTheory.CapacityShortfallDamages
