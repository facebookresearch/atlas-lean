/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # An ownership change invisible in one producer's output -/

@[expose] public section
namespace MathlibExt.GameTheory.OwnershipOutputTwins

/-- **Quantity payoff with a positive stake in the rival's profit.** Quantities are
nonnegative reals. Net demand intercepts are ten for the first firm and nine for the
second, and price falls by one per unit of total supply. Each firm maximizes its own
profit plus $u-1$ times the other's. The arguments $A,B$ are its own and its rival's
intercepts; $x$ is its own output. Negative net unit margins are not clipped.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, considers unilateral
choices. The common-ownership incentives and observation comparison are defined here. -/
def payoff (A B u x y : ℝ) := x * (A - x - y) + (u - 1) * y * (B - x - y)

/-- **One observed output can hide a strict fall in industry supply under greater ownership.**
Assume $1<u≤6/5$. There is exactly one larger $v<9/5$ whose equilibrium output for
the efficient firm agrees with its output at $u$: $v=(36-20u)/(20-9u)$. At these two
weights both firms are active and total supply is strictly smaller at the larger weight.
The equilibrium comparisons allow every nonnegative unilateral quantity, not just small
output adjustments. Neither the zero-ownership market nor an inactive rival is used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, describes pure
incentives. The two observationally identical ownership weights are derived here. -/
theorem twins (u : ℝ) (lo : 1 < u) (hi : u ≤ 6 / 5) :
    let best := fun A B s x y => 0≤x ∧ ∀ z≥0, payoff A B s z y≤payoff A B s x y
    let eq := fun s x y => best 10 9 s x y ∧ best 9 10 s y x
    let v := (36 - 20 * u) / (20 - 9 * u)
    u<v ∧ v<9 / 5 ∧ (∃ x y Y, eq u x y ∧ eq v x Y ∧ 0<x ∧ 0<Y ∧ x + Y<x + y) ∧
      ∀ w ∈ Set.Ioo u (9 / 5), (∃ x y Y, eq u x y ∧ eq w x Y) ↔ w=v := by
  intro best eq v
  have br A B s x y : best A B s x y ↔ x=max 0 ((A - s * y) / 2) := by
    let q := max 0 ((A - s * y) / 2)
    have win z (nz : 0≤z) (ne : z≠q) : payoff A B s z y<payoff A B s q y := by
      have d : payoff A B s q y - payoff A B s z y=(q - z) * (A - s * y - q - z) := by
        dsimp [payoff]; ring
      rcases le_total (A - s * y) 0 with l|l
      · have zero : q=0 := max_eq_left (by linarith)
        rw [zero] at d ne ⊢; have pos := lt_of_le_of_ne nz (Ne.symm ne)
        nlinarith only [d, mul_pos pos (show 0<z - (A - s * y) by linarith)]
      · have raw : q=(A - s * y) / 2 := max_eq_right (by linarith)
        nlinarith only [d, sq_pos_of_ne_zero (sub_ne_zero.mpr ne), congrArg (·*(q - z)) raw]
    constructor
    · intro h; by_contra ne; exact (win x h.1 ne).not_ge (h.2 _ (le_max_left ..))
    · intro e; change x=q at e; subst x; exact ⟨le_max_left .., fun z nz =>
        (eq_or_ne z q).elim (fun e => e ▸ le_rfl) (fun ne => (win _ nz ne).le)⟩
  let X := fun s : ℝ => (20 - 9 * s) / (4 - s ^ 2)
  let Y := fun s : ℝ => (18 - 10 * s) / (4 - s ^ 2)
  have solve s (s1 : 1<s) (s2 : s<9 / 5) x y : eq s x y ↔ x=X s ∧ y=Y s := by
    have den : 0<4 - s ^ 2 := by
      nlinarith only [mul_pos (show 0<2 - s by linarith) (show 0<2 + s by linarith)]
    have xp : 0<X s := div_pos (by linarith) den; have yp : 0<Y s := div_pos (by linarith) den
    have a : 2 * X s + s * Y s=10 := by dsimp [X, Y]; field_simp; ring
    have b : 2 * Y s + s * X s=9 := by dsimp [X, Y]; field_simp; ring
    dsimp only [eq]; rw [br, br]; constructor
    · rintro ⟨xq, yq⟩
      have xn := le_max_left 0 ((10 - s * y) / 2); have yn := le_max_left 0 ((9 - s * x) / 2)
      rw [← xq] at xn; rw [← yq] at yn
      rcases le_or_gt ((10 - s * y) / 2) 0 with neg|pos
      · rw [max_eq_left neg] at xq; subst x; norm_num at yq; subst y; linarith
      rw [max_eq_right pos.le] at xq
      rcases le_or_gt ((9 - s * x) / 2) 0 with neg|pos
      · rw [max_eq_left neg] at yq; subst y; norm_num at xq; subst x; linarith
      rw [max_eq_right pos.le] at yq; constructor
      · apply mul_right_cancel₀ den.ne'
        linear_combination (4 : ℝ) * xq - 2 * s * yq - 2 * a + s * b
      · apply mul_right_cancel₀ den.ne'
        linear_combination (4 : ℝ) * yq - 2 * s * xq - 2 * b + s * a
    · rintro ⟨rfl, rfl⟩; constructor
      · rw [show (10 - s * Y s) / 2=X s by linarith only [a], max_eq_right xp.le]
      · rw [show (9 - s * X s) / 2=Y s by linarith only [b], max_eq_right yp.le]
  have den : 0<20 - 9 * u := by linarith
  have id : v * (20 - 9 * u)=36 - 20 * u := div_mul_cancel₀ _ den.ne'
  have up : u<v := (lt_div_iff₀ den).2 (by nlinarith only [hi, lo, sq_nonneg (u - 6 / 5)])
  have below : v<9 / 5 := (div_lt_iff₀ den).2 (by linarith only [lo])
  have same w (gt : u<w) (endw : w<9 / 5) : X u=X w ↔ w=v := by
    have ud : 0<4 - u ^ 2 := by
      nlinarith only [mul_pos (show 0<2 - u by linarith) (show 0<2 + u by linarith)]
    have wd : 0<4 - w ^ 2 := by
      nlinarith only [mul_pos (show 0<2 - w by linarith) (show 0<2 + w by linarith)]
    dsimp [X]; rw [div_eq_div_iff ud.ne' wd.ne']; constructor
    · intro e; have prod : (w - u) * (w * (20 - 9 * u) - (36 - 20 * u))=0 := by linarith only [e]
      apply mul_right_cancel₀ den.ne'
      linarith only [id, (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr gt.ne')]
    · rintro rfl; linear_combination -(v - u) * id
  have du : 0<4 - u ^ 2 := by
      nlinarith only [mul_pos (show 0<2 - u by linarith) (show 0<2 + u by linarith)]
  have dv : 0<4 - v ^ 2 := by
      nlinarith only [mul_pos (show 0<2 - v by linarith) (show 0<2 + v by linarith)]
  refine ⟨up, below, ?_, ?_⟩
  · have hit := (same v up below).2 rfl
    refine ⟨X u, Y u, Y v, (solve _ lo (by linarith) _ _).2 ⟨rfl, rfl⟩,
      (solve _ (lo.trans up) below _ _).2 ⟨hit, rfl⟩, div_pos (by linarith) du,
      div_pos (by linarith) dv, ?_⟩
    have total s (ds : 0<4 - s ^ 2) (sp : 0<2 + s) : X s + Y s=19 / (2 + s) := by
      dsimp [X, Y]; field_simp; ring
    rw [hit, total _ dv (by linarith),← hit, total _ du (by linarith)]
    exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  · intro w hw; constructor
    · rintro ⟨x, y, z, eu, ew⟩; exact (same _ hw.1 hw.2).1
        (((solve _ lo (by linarith) _ _).1 eu).1.symm.trans
          (((solve _ (lo.trans hw.1) hw.2 _ _).1 ew).1))
    · rintro rfl; exact ⟨X u, Y u, Y v, (solve _ lo (by linarith) _ _).2 ⟨rfl, rfl⟩,
        (solve _ (lo.trans up) below _ _).2 ⟨(same v up below).2 rfl, rfl⟩⟩

end MathlibExt.GameTheory.OwnershipOutputTwins
