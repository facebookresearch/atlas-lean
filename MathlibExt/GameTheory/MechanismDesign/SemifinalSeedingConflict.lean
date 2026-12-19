/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Two incompatible objectives for a four-team draw -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SemifinalSeedingConflict

/-- **Title probability when the favorite opens against a named opponent.** Four
teams with positive strengths play two semifinals and a final. In a match between
strengths $x,y$, the first wins with probability $x/(x+y)$, independently of all
other match draws. Place strength $a$ against $b$ and $c$ against $d$. The title
probability for $a$ includes both possible opponents from the other semifinal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, treats randomized
choices. The bracket and probabilistic match rule are specified here. -/
def title (a b c d : ℝ) := a / (a + b) * (c / (c + d) * (a / (a + c)) + d / (c + d) * (a / (a + d)))

/-- **A top-two final requirement can rule out the best draw for the favorite.**
Assume four strictly ordered positive strengths $a>b>c>d$. The favorite uniquely
maximizes its title probability by facing $d$ first. The top two uniquely maximize
their probability of meeting in the final when $a$ faces $c$ instead. Fix a promised
top-two final probability interpolated at fraction $t∈[0,1]$ between these two
brackets. Among all lotteries over all three draws meeting or exceeding the promise,
the sole best policy for the favorite chooses the $c$ opener with probability $t$
and the $d$ opener otherwise. Opening against $b$ is never optimal, even at the
extremal promises.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, concerns randomized
choices. The seeding conflict and optimal constrained draw are proved here. -/
theorem bracket (a b c d : ℝ) (weak : 0 < d) (dc : d < c) (cb : c < b) (ba : b < a) :
    let D := title a d b c; let C := title a c b d; let B := title a b c d
    let f := a / (a + d) * (b / (b + c)); let g := a / (a + c) * (b / (b + d))
    let score := fun x z : ℝ => x * C + z * B + (1 - x - z) * D
    let finals := fun x z : ℝ => x * g + (1 - x - z) * f
    B<C ∧ C<D ∧ 0<f ∧ f<g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let G := f + t * (g - f)
      (0≤t ∧ t + 0≤1 ∧ finals t 0=G) ∧ ∀ x z, 0≤x → 0≤z → x + z≤1 → G≤finals x z →
        score x z≤score t 0 ∧ (score x z=score t 0 ↔ x=t ∧ z=0) := by
  intro D C B f g score finals
  have pc := weak.trans dc; have pb := pc.trans cb; have pa := pb.trans ba
  let K := (a + b) * (a + c) * (a + d); have kp : 0<K := by dsimp [K]; positivity
  let h := fun r s : ℝ => 2 * r * s / (r + s)
  have read x y z (px : 0<x) (py : 0<y) (pz : 0<z) :
      title a x y z * ((a + x) * (a + y) * (a + z))=a ^ 2 * (a + h y z) := by
    dsimp [title, h]; field_simp; ring
  have db : D * K=a ^ 2 * (a + h b c) := by
    rw [show K=(a + d) * (a + b) * (a + c) by dsimp [K]; ring]; exact read d b c weak pb pc
  have cc : C * K=a ^ 2 * (a + h b d) := by
    rw [show K=(a + c) * (a + b) * (a + d) by dsimp [K]; ring]; exact read c b d pc pb weak
  have bb : B * K=a ^ 2 * (a + h c d) := read b c d pb pc weak
  have inc x y z (px : 0<x) (py : 0<y) (yz : y<z) : h x y<h x z := by
    have pz := py.trans yz; apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_pos (sq_pos_of_pos px) (sub_pos.mpr yz)]
  have one : B<C := by
    apply (mul_lt_mul_iff_left₀ kp).1; rw [bb, cc]
    apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos pa)
    have sw x : h x d=h d x := by dsimp [h]; rw [add_comm x d]; ring
    rw [sw, sw]; linarith only [inc d c b weak pc cb]
  have two : C<D := by
    apply (mul_lt_mul_iff_left₀ kp).1; rw [cc, db]
    apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos pa)
    linarith only [inc b d c pb weak dc]
  have fp : 0<f := by dsimp [f]; positivity
  have better : f<g := by
    dsimp [f, g]; rw [div_mul_div_comm, div_mul_div_comm]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have e := mul_pos (sub_pos.mpr ba) (sub_pos.mpr dc)
    nlinarith only [mul_pos (mul_pos pa pb) e]
  refine ⟨one, two, fp, better, ?_⟩; intro t ht G
  refine ⟨⟨ht.1, by linarith [ht.2], by dsimp [G, finals]; ring⟩, ?_⟩
  intro x z _ zn _ ok; dsimp [G, finals] at ok
  have xt : t≤x := by
    by_contra! no
    nlinarith only [ok, mul_nonneg zn fp.le, mul_pos (sub_pos.mpr no) (sub_pos.mpr better)]
  have gap : score t 0 - score x z=(x - t) * (D - C) + z * (D - B) := by dsimp [score]; ring
  have l := mul_nonneg (sub_nonneg.mpr xt) (sub_nonneg.mpr two.le)
  have r := mul_nonneg zn (sub_nonneg.mpr (one.trans two).le)
  refine ⟨by linarith only [l, r, gap], ?_, ?_⟩
  · intro eq; constructor
    · by_contra ne
      nlinarith only [eq, gap, r, mul_pos (sub_pos.mpr (lt_of_le_of_ne xt (Ne.symm ne)))
        (sub_pos.mpr two)]
    · by_contra ne; nlinarith only [eq, gap, l, mul_pos (lt_of_le_of_ne zn (Ne.symm ne))
        (sub_pos.mpr (one.trans two))]
  · rintro ⟨rfl, rfl⟩; rfl

end MathlibExt.GameTheory.SemifinalSeedingConflict
