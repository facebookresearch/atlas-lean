/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Locating two service desks under correlated outages -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedOutageDepotSiting

/-- **Travel expense with two available desks or only one.** Customers are uniform
on the unit line. Put the first desk $x$ left of the midpoint and the second $y$
right of it, each offset between zero and one half. Use the nearest available desk.
Relative to the frequency with both open, write $a,b$ for the frequencies with
only the first or only the second open. The cost below integrates absolute travel
distance in these three states. Any charge when both close is independent of siting.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares own-payoff
alternatives. The available-desk rule and spatial cost are specified here. -/
def travel (a b x y : ℝ) :=
  (1 / 2 - x) ^ 2 / 2 + (x + y) ^ 2 / 4 + (1 / 2 - y) ^ 2 / 2
    +a * (1 / 4 + x ^ 2) + b * (1 / 4 + y ^ 2)

/-- **The best desk locations reveal outage odds but need a service reading for absolute rates.**
Suppose joint service has positive probability. All nonnegative single-to-joint
odds $a,b$ give a unique optimal pair in the allowed half intervals. Put $s=3+4a$
and $t=3+4b$. The offsets are $X=(t-1)/(st-1)$ and $Y=(s-1)/(st-1)$, both strictly
positive. The desk serving alone more often stays closer to the center. Compared
with putting both desks at the midpoint, the reduction in travel per unit joint
frequency is $(X+Y)/4$. The two offsets uniquely determine $a,b$. For any observed
nonzero service fraction at most one there is exactly one compatible joint-service
frequency, and hence exactly one law on the four availability states.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns comparisons
with alternative choices. The two-desk optimum and reliability readout are derived here. -/
theorem sites (a b : ℝ) (an : 0 ≤ a) (bn : 0 ≤ b) :
    let s := 3 + 4 * a; let t := 3 + 4 * b
    let X := (t - 1) / (s * t - 1); let Y := (s - 1) / (s * t - 1)
    let I := Set.Icc (0 : ℝ) (1 / 2)
    let best := fun u v x y => x ∈ I ∧ y ∈ I ∧
      ∀ i ∈ I,∀ j ∈ I, travel u v x y≤travel u v i j
    (∀ x y, best a b x y ↔ x=X ∧ y=Y) ∧ 0<X ∧ 0<Y ∧ (X<Y ↔ b<a) ∧
      travel a b 0 0 - travel a b X Y=(X + Y) / 4 ∧
      (∀ A B, 0≤A → 0≤B → (best A B X Y ↔ A=a ∧ B=b)) ∧
        ∀ p ∈ Set.Ioc (0 : ℝ) 1,∃! q : ℝ, 0<q ∧ 0≤1 - p ∧ q + a * q + b * q=p := by
  intro s t X Y I best
  have solve u v (un : 0≤u) (vn : 0≤v) :
      let S := 3 + 4 * u; let T := 3 + 4 * v
      let x := (T - 1) / (S * T - 1); let y := (S - 1) / (S * T - 1)
      0<x ∧ 0<y ∧ S * x + y=1 ∧ x + T * y=1 ∧ ∀ i j, best u v i j ↔ i=x ∧ j=y := by
    intro S T x y; have ds : 3≤S := by dsimp [S]; linarith
    have dt : 3≤T := by dsimp [T]; linarith
    have den : 0<S * T - 1 := by nlinarith only [mul_le_mul ds dt (by norm_num) (by linarith : 0≤S)]
    have xp : 0<x := div_pos (by linarith) den; have yp : 0<y := div_pos (by linarith) den
    have eqx : S * x + y=1 := by dsimp [x, y]; field_simp; ring
    have eqy : x + T * y=1 := by
      have l : x * (S * T - 1)=T - 1 := div_mul_cancel₀ _ den.ne'
      have r : y * (S * T - 1)=S - 1 := div_mul_cancel₀ _ den.ne'
      apply mul_right_cancel₀ den.ne'; nlinarith only [l, congrArg (T*·) r]
    have ix : x ∈ I := ⟨xp.le, by nlinarith only [eqx, yp, mul_nonneg (sub_nonneg.mpr ds) xp.le]⟩
    have iy : y ∈ I := ⟨yp.le, by nlinarith only [eqy, xp, mul_nonneg (sub_nonneg.mpr dt) yp.le]⟩
    have gap i j : travel u v i j - travel u v x y=
        (1 / 2 + u) * (i - x) ^ 2 + (1 / 2 + v) * (j - y) ^ 2 + ((i - x) + (j - y)) ^ 2 / 4 := by
      dsimp [S] at eqx; dsimp [T] at eqy; dsimp [travel]
      nlinarith only [congrArg ((i - x)*·) eqx, congrArg ((j - y)*·) eqy]
    have optimal : best u v x y := by
      refine ⟨ix, iy, ?_⟩; intro i _ j _
      nlinarith only [gap i j, mul_nonneg (show 0≤1 / 2 + u by linarith) (sq_nonneg (i - x)),
        mul_nonneg (show 0≤1 / 2 + v by linarith) (sq_nonneg (j - y)),
        sq_nonneg ((i - x) + (j - y))]
    refine ⟨xp, yp, eqx, eqy, ?_⟩; intro i j; constructor
    · rintro ⟨_, _, winner⟩; have eq := winner _ ix _ iy; have g := gap i j
      have c := sq_nonneg ((i - x) + (j - y)); constructor
      · by_contra ne; nlinarith only [g, eq, c, mul_pos (show 0<1 / 2 + u by linarith)
          (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)),
          mul_nonneg (show 0≤1 / 2 + v by linarith) (sq_nonneg (j - y))]
      · by_contra ne; nlinarith only [g, eq, c, mul_pos (show 0<1 / 2 + v by linarith)
          (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)),
          mul_nonneg (show 0≤1 / 2 + u by linarith) (sq_nonneg (i - x))]
    · rintro ⟨rfl, rfl⟩; exact optimal
  obtain ⟨xp, yp, eqx, eqy, wins⟩ := solve a b an bn
  change 0<X at xp; change 0<Y at yp; change s * X + Y=1 at eqx; change X + t * Y=1 at eqy
  refine ⟨wins, xp, yp, ?_, ?_, ?_, ?_⟩
  · have ss : 3≤s := by dsimp [s]; linarith
    have tt : 3≤t := by dsimp [t]; linarith
    have den : 0<s * t - 1 := by nlinarith only [mul_le_mul ss tt (by norm_num) (by linarith : 0≤s)]
    dsimp only [X, Y]; rw [div_lt_div_iff_of_pos_right den]; dsimp [s, t]
    constructor <;> intro h <;> linarith
  · dsimp [travel]; dsimp [s] at eqx; dsimp [t] at eqy
    nlinarith only [congrArg (X*·) eqx, congrArg (Y*·) eqy]
  · intro A B hA hB; obtain ⟨_, _, one, two, fit⟩ := solve A B hA hB
    constructor
    · intro ok; obtain ⟨ex, ey⟩ := (fit _ _).1 ok; rw [← ex,← ey] at one two
      dsimp [s] at eqx; dsimp [t] at eqy; constructor
      · apply mul_right_cancel₀ xp.ne'; nlinarith only [eqx, one]
      · apply mul_right_cancel₀ yp.ne'; nlinarith only [eqy, two]
    · rintro ⟨rfl, rfl⟩; exact (wins _ _).2 ⟨rfl, rfl⟩
  · intro p hp; have den : 0<1 + a + b := by linarith
    refine ⟨p / (1 + a + b),⟨div_pos hp.1 den, sub_nonneg.mpr hp.2, by field_simp⟩, ?_⟩
    rintro q ⟨_, _, eq⟩; apply (eq_div_iff den.ne').2; linarith only [eq]

end MathlibExt.GameTheory.PairedOutageDepotSiting
