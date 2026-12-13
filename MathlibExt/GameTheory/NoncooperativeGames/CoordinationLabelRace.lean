/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Cloning a quiet coordination action can outweigh vanishing response noise -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CoordinationLabelRace

/-- **One sweep of alternating payoff-weighted revisions.** Both players receive three
for high-high, one for low-low and zero otherwise. High has one label; low has $m$
interchangeable labels for each player. At a revision each label receives weight $t^u$
when its payoff against the currently held action is $u$. Row revises first, column
second. Laws list high-high, high-low, low-high and low-low, aggregating all labels of
the same material action. The probability of high is computed before each actual draw.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, considers unilateral
choices. The labels and alternating noisy update are defined here. -/
def sweep (t : ℝ) (m : ℕ) (P : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let r := t ^ 3 / (t ^ 3 + m); let s := 1 / (1 + m * t)
  let q := P 0 + P 2; let x := q * r + (1 - q) * s
  ![x * r, x * (1 - r), (1 - x) * s, (1 - x) * (1 - s)]

/-- **Growing the label set can select the inferior coordinated outcome at high precision.**
For $t>1$ and $m≥1$, the four stationary masses are proportional to $t^3,m,m,m^2t$.
The low-low state is more likely than high-high exactly for $m>t$. At every integer
precision $n≥2$, a single low label makes high-high more likely than $1-2/n$, while
$n^2$ low labels make low-low more likely than $1-2/n$. Neither replication changes the
material payoffs. The stationary law is unique for the alternating updates, not just
an assigned distribution on coordinated outcomes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
actions. The stationary selection reversal under label replication is proved here. -/
theorem race :
    let law := fun (t : ℝ) (m : ℕ) => let Z := t ^ 3 + 2 * m + (m : ℝ) ^ 2 * t
      (![t ^ 3 / Z, m / Z, m / Z, (m : ℝ) ^ 2 * t / Z] : Fin 4 → ℝ)
    (∀ t>1,∀ m : ℕ, 0<m → (∀ P, sweep t m P=P ↔ P=law t m) ∧
      (∀ i, 0≤law t m i) ∧ law t m 0 + law t m 1 + law t m 2 + law t m 3=1 ∧
      (law t m 0<law t m 3 ↔ t<m)) ∧
      ∀ n : ℕ, 2≤n → 1 - 2 / (n : ℝ)<law n 1 0 ∧ 1 - 2 / (n : ℝ)<law n (n ^ 2) 3 := by
  intro law; constructor
  · intro t t1 m live; have tp : 0<t := by linarith
    have mp : (0 : ℝ)<m := by exact_mod_cast live
    let H := t ^ 3; let Z := H + 2 * m + (m : ℝ) ^ 2 * t
    have hp : 0<H := by dsimp [H]; positivity
    have zp : 0<Z := by dsimp [Z]; positivity
    let r := H / (H + m); let s := 1 / (1 + m * t); let q := (H + m) / Z
    have rp : 0<r := by dsimp [r]; positivity
    have r1 : r<1 := (div_lt_one (by positivity)).2 (by linarith)
    have sp : 0<s := by dsimp [s]; positivity
    have s1 : s<1 := (div_lt_one (by positivity)).2 (by nlinarith only [mul_pos mp tp])
    have f : q * r=H / Z := by dsimp [q, r]; field_simp
    have g : (1 - q) * s=m / Z := by dsimp [q, s, Z]; field_simp; ring
    have w : q * (1 - r)=m / Z := by dsimp [q, r]; field_simp; ring
    have z : (1 - q) * (1 - s)=(m : ℝ) ^ 2 * t / Z := by dsimp [q, s, Z]; field_simp; ring
    have qr : q * r + (1 - q) * s=q := by rw [f, g,← add_div]
    have fixed (P : Fin 4 → ℝ) : sweep t m P=P ↔ P=law t m := by
      let c := P 0 + P 2; let x := c * r + (1 - c) * s
      constructor
      · intro eq
        have a := congrFun eq 0; have b := congrFun eq 2
        change x * r=P 0 at a; change (1 - x) * s=P 2 at b
        have e : x * r + (1 - x) * s=c := by rw [a, b]
        have id : (c - q) * (1 - (r - s) ^ 2)=0 := by
          dsimp only [x] at e; nlinarith only [e, congrArg (fun u : ℝ => u * (1 + r - s)) qr]
        have diff : 0<1 - (r - s) ^ 2 := by
          nlinarith only [mul_pos (show 0<1 - r + s by linarith) (show 0<1 + r - s by linarith)]
        have cq := sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_right diff.ne')
        have xq : x=q := by dsimp only [x]; rw [cq]; exact qr
        rw [← eq]; change ![x * r, x * (1 - r), (1 - x) * s, (1 - x) * (1 - s)]=_
        rw [xq, f, w, g, z]
      · rintro rfl; have cq : c=q := by dsimp [c, law, q, Z, H]; ring
        have xq : x=q := by dsimp only [x]; rw [cq]; exact qr
        change ![x * r, x * (1 - r), (1 - x) * s, (1 - x) * (1 - s)]=_; rw [xq, f, w, g, z]
    refine ⟨fixed, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> dsimp [law] <;> positivity
    · dsimp [law]; field_simp; ring
    · change H / Z<(m : ℝ) ^ 2 * t / Z ↔ t<m
      rw [div_lt_div_iff_of_pos_right zp]; dsimp [H]; constructor
      · intro h; by_contra! no; nlinarith only [h, mul_nonneg (sub_nonneg.mpr no)
          (mul_nonneg tp.le (show 0≤t + m by positivity))]
      · intro less; nlinarith only [mul_pos (sub_pos.mpr less)
          (mul_pos tp (show 0<t + m by positivity))]
  · intro n two; have np : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have big : (2 : ℝ)≤n := by exact_mod_cast two
    dsimp [law]; push_cast; constructor <;> field_simp <;>
      nlinarith only [mul_nonneg (show 0≤(n : ℝ) - 2 by linarith) (sq_nonneg (n : ℝ)),
        mul_nonneg (show 0≤(n : ℝ) - 2 by linarith) (show 0≤(n : ℝ) ^ 4 by positivity),
        sq_nonneg (n : ℝ), np, big, pow_pos np 3, pow_pos np 4, pow_pos np 5]

end MathlibExt.GameTheory.CoordinationLabelRace
