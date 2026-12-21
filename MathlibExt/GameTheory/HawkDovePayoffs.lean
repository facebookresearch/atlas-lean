/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.TwoByTwo
public import MathlibExt.GameTheory.CorrelatedEquilibrium
import Mathlib.Tactic

/-!
# Private recommendations and attainable payoffs in a two-action game

The independent Nash profiles and the set of payoffs under obedient joint recommendations are
separate questions. The latter set is a triangle, although many different recommendation laws
can give the same payoff pair.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.13, p. 96, supplies a two-action symmetric
game and asks for its Nash equilibria. The solutions and the additional correlated-payoff
region, its realization and welfare comparisons are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.HawkDovePayoffs

open Convexity LemkeHowsonWanted TwoByTwo
open NoRegretDynamics (IsDistribution)
open CorrelatedEquilibrium (IsCorrelatedEq switchGain)

/-- **Payoffs of the two-action Hawks and Doves exercise.**
Index zero is $D$ and one is $H$. Matching on $D$ pays each player one, matching on $H$ pays
each minus four, and on a mismatch the $H$ player receives three while the $D$ player gets
zero. The table gives the player's own return from its own and the other player's action;
the column payoff at the same ordered profile is the transposed entry.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.13, p. 96, gives these outcomes and asks for Nash equilibria.
This definition encodes the exercise's numerical game, not the parameterized game of §7.1.1. -/
def table (own other : Fin 2) : ℝ :=
  if own = other then (if own = 0 then 1 else -4) else (if own = 0 then 0 else 3)

/-- **Independent equilibria of the numerical Hawks and Doves game.**
Matching on $D,H$ pays one and minus four respectively; a sole $H$ earns three and a sole $D$
earns zero. For independent lotteries $x,y$, the complete list of Nash pairs in terms of their
probabilities of $D$ is $(1,0),(0,1),(2/3,2/3)$. Nash compares a player's expected payoff
against every unilateral mixed alternative while the other player's lottery is unchanged.
This is the crossing case of `MathlibExt.GameTheory.TwoByTwo.isBimatrixNash_iff_of_crossing`
evaluated at this table.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.13, p. 96, asks for the Nash equilibria of its two-action table.
The exhaustive list for independent play is derived here. -/
theorem nash_iff (x y : StdSimplex ℝ (Fin 2)) : IsBimatrixNash table (Function.swap table) x y ↔
    (x.weights 0 = 1 ∧ y.weights 0 = 0) ∨ (x.weights 0 = 0 ∧ y.weights 0 = 1) ∨
    (x.weights 0 = 2 / 3 ∧ y.weights 0 = 2 / 3) := by
  have h := isBimatrixNash_iff_of_crossing table (Function.swap table) x y
  norm_num [rowGap, colGap, table, Function.swap] at h ⊢; tauto

local notation "cost" => fun (i : Fin 2) (s : Fin 2 → Fin 2) => -table (s i) (s (1 - i))
private abbrev Law := (Fin 2 → Fin 2) → ℝ

private theorem four (f : Law) : ∑ s, f s = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, add_assoc, piFinTwoEquiv_symm_apply]

/-- **Complete private-recommendation obedience inequalities.**
In the symmetric game with row payoffs $(1,0),(3,-4)$ in $D,H$ order, write $a,b,c,d$ for
the joint recommendation probabilities of $DD,DH,HD,HH$. A law is an exact correlated
equilibrium if and only if it is a probability distribution and $a\le2b$, $a\le2c$,
$2d\le b$, $2d\le c$. Each player sees only its own recommended action. The inequalities are
unconditional sums over the signal event, so a signal of probability zero needs no division.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.13, p. 96, supplies the table and asks only about Nash equilibria.
The private-signal obedience constraints and their sufficiency for this game are proved here. -/
theorem obedience_iff (μ : (Fin 2 → Fin 2) → ℝ) : IsCorrelatedEq cost μ 0 ↔ IsDistribution μ ∧
    μ ![0, 0] ≤ 2 * μ ![0, 1] ∧ μ ![0, 0] ≤ 2 * μ ![1, 0] ∧
    2 * μ ![1, 1] ≤ μ ![0, 1] ∧ 2 * μ ![1, 1] ≤ μ ![1, 0] := by
  unfold IsCorrelatedEq; apply and_congr_right; intro _
  constructor
  · intro h; have h₁ := h 0 0 1; have h₂ := h 1 0 1; have h₃ := h 1 1 0; have h₄ := h 0 1 0
    norm_num [four, switchGain, Function.update, table] at h₁ h₂ h₃ h₄
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩ i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [four, switchGain, Function.update, table] <;> linarith

/-- **Expected return from following a recommendation.**
For a joint law $\mu$ of the two players' $D,H$ recommendations, sum player $i$'s payoff with
weights $\mu$ on the ordered outcomes. The reward is one on $DD$, minus four on $HH$, three
for the sole $H$ and zero for the sole $D$. This linear expression is defined for arbitrary
real weights, and denotes an expectation for a probability distribution; obedience is separate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.13, p. 96, specifies the pure payoffs and asks for Nash profiles.
The return under a joint recommendation law for this table is defined here. -/
noncomputable def earn (μ : (Fin 2 → Fin 2) → ℝ) (i : Fin 2) : ℝ :=
  ∑ s, μ s * table (s i) (s (1 - i))

private theorem returns (μ : Law) : earn μ 0 = μ ![0, 0] + 3 * μ ![1, 0] - 4 * μ ![1, 1] ∧
    earn μ 1 = μ ![0, 0] + 3 * μ ![0, 1] - 4 * μ ![1, 1] := by
  norm_num [earn, four, table]; constructor <;> ring

private def cells (a b c d : ℝ) (s : Fin 2 → Fin 2) : ℝ :=
  if s 0 = 0 then (if s 1 = 0 then a else b) else (if s 1 = 0 then c else d)

private theorem realize (u v : ℝ) (top : u + v ≤ 3) (left : 6 ≤ 13 * u + 2 * v)
    (right : 6 ≤ 2 * u + 13 * v) : ∃ μ : Law, IsCorrelatedEq cost μ 0 ∧
    earn μ 0 = u ∧ earn μ 1 = v ∧ μ ![0, 0] = 0 := by
  let d := (3 - u - v) / 11; let b := (v + 4 * d) / 3; let c := (u + 4 * d) / 3
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hb : 2 * d ≤ b := by dsimp [b, d]; linarith
  have hc : 2 * d ≤ c := by dsimp [c, d]; linarith
  let μ := cells 0 b c d
  have dist : IsDistribution μ := by
    refine ⟨fun s => ?_, ?_⟩
    · dsimp [μ, cells]; split <;> split <;> linarith
    · norm_num [μ, four, cells, b, c, d]; ring
  refine ⟨μ, (obedience_iff μ).mpr ⟨dist, ?_⟩, ?_, ?_, ?_⟩
  · norm_num [μ, cells]; exact ⟨by linarith, by linarith, hb, hc⟩
  · rw [(returns μ).1]; norm_num [μ, cells, c, d]; ring
  · rw [(returns μ).2]; norm_num [μ, cells, b, d]; ring
  · simp [μ, cells]

private theorem feasible (μ : Law) (h : IsCorrelatedEq cost μ 0) :
    earn μ 0 + earn μ 1 ≤ 3 ∧ 6 ≤ 13 * earn μ 0 + 2 * earn μ 1 ∧
      6 ≤ 2 * earn μ 0 + 13 * earn μ 1 := by
  obtain ⟨dist, _, _, hb, hc⟩ := (obedience_iff μ).mp h
  have sum := dist.2; rw [four] at sum
  obtain ⟨hu, hv⟩ := returns μ
  have a := dist.1 ![0, 0]; have d := dist.1 ![1, 1]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The triangle of attainable correlated-equilibrium payoffs.**
In the $D,H$ game with row payoffs $(1,0),(3,-4)$ and column payoffs transposed, a pair of
real returns $(u,v)$ is attainable by obedient private recommendations exactly when $u+v\le3$,
$13u+2v\ge6$ and $2u+13v\ge6$. These are the three sides of the triangle with vertices
$(3,0),(0,3),(2/5,2/5)$. Both boundary and interior payoffs are included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.13, p. 96, asks only for the Nash equilibria of the specified
table. The complete projected payoff region and its implementation using at most three
recommendation outcomes are proved here. -/
theorem payoff_region (u v : ℝ) : (∃ μ, IsCorrelatedEq cost μ 0 ∧ earn μ 0 = u ∧ earn μ 1 = v) ↔
    u + v ≤ 3 ∧ 6 ≤ 13 * u + 2 * v ∧ 6 ≤ 2 * u + 13 * v := by
  constructor
  · rintro ⟨μ, h, rfl, rfl⟩; exact feasible μ h
  · rintro ⟨ht, hl, hr⟩; obtain ⟨μ, h, hu, hv, _⟩ := realize u v ht hl hr; exact ⟨μ, h, hu, hv⟩

/-- **Unique implementation without a double-dove recommendation.**
For the symmetric game with row table $(1,0),(3,-4)$ in $D,H$ order, suppose $u+v\le3$,
$13u+2v\ge6$, and $2u+13v\ge6$. Exactly one obedient recommendation law gives expected payoffs
$(u,v)$ and never recommends $DD$. With $d=(3-u-v)/11$, its probabilities in order $DD,DH,HD,HH$
are $0,(v+4d)/3,(u+4d)/3,d$. Uniqueness is among laws subject to the prohibition on $DD$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.13, p. 96, asks for Nash play in the specified table. The
three-outcome implementation for correlated payoff pairs and its uniqueness are proved here. -/
theorem unique_noDD (u v : ℝ) (ht : u + v ≤ 3) (hl : 6 ≤ 13 * u + 2 * v) (hr : 6 ≤ 2 * u + 13 * v) :
    ∃! μ, IsCorrelatedEq cost μ 0 ∧ earn μ 0 = u ∧ earn μ 1 = v ∧ μ ![0, 0] = 0 := by
  obtain ⟨μ, he, hu, hv, ha⟩ := realize u v ht hl hr
  refine ⟨μ, ⟨he, hu, hv, ha⟩, ?_⟩
  rintro ν ⟨he', hu', hv', ha'⟩
  have hs := he.1.2; have hs' := he'.1.2; rw [four] at hs hs'
  obtain ⟨h₀, h₁⟩ := returns μ; obtain ⟨h₀', h₁'⟩ := returns ν
  funext s
  have coord : s = ![s 0, s 1] := by funext i; fin_cases i <;> rfl
  have at_pair : ∀ i j : Fin 2, ν ![i, j] = μ ![i, j] := by
    simp only [Fin.forall_fin_two]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [coord]; exact at_pair _ _

/-- **Sharp welfare interval at any prescribed signed payoff difference.**
For the symmetric game with returns one each on $DD$, minus four each on $HH$, and three to
the sole $H$ on a mismatch (zero to the sole $D$), fix a signed row-minus-column payoff gap
$g$. A total payoff $w$ occurs under obedient private recommendations exactly when
$4/5+11|g|/15\le w\le3$. There is no feasible total if $|g|>3$. Conversely every value in
the displayed interval, including each endpoint when $|g|\le3$, is attainable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.13, p. 96, supplies the game and asks for independent Nash play.
This exact interval under an asymmetric payoff constraint is derived here for correlated play. -/
theorem welfare_at_gap (w g : ℝ) :
    (∃ μ, IsCorrelatedEq cost μ 0 ∧ earn μ 0 + earn μ 1 = w ∧ earn μ 0 - earn μ 1 = g) ↔
    4 / 5 + 11 * |g| / 15 ≤ w ∧ w ≤ 3 := by
  constructor
  · rintro ⟨μ, h, rfl, rfl⟩; obtain ⟨ht, hl, hr⟩ := feasible μ h
    constructor
    · rcases le_total (earn μ 0) (earn μ 1) with s | s
      · rw [abs_of_nonpos (sub_nonpos.mpr s)]; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr s)]; linarith
    · exact ht
  · rintro ⟨h, ht⟩
    have hu : 6 ≤ 13 * ((w + g) / 2) + 2 * ((w - g) / 2) := by linarith [neg_le_abs g]
    have hv : 6 ≤ 2 * ((w + g) / 2) + 13 * ((w - g) / 2) := by linarith [le_abs_self g]
    obtain ⟨μ, hc, row, col⟩ :=
      (payoff_region ((w + g) / 2) ((w - g) / 2)).mpr ⟨by linarith, hu, hv⟩
    exact ⟨μ, hc, by rw [row, col]; ring, by rw [row, col]; ring⟩

/-- **Recommendation laws attaining maximum and minimum total payoff.**
In the $D,H$ game with row payoffs $(1,0),(3,-4)$ and the transposed column table, let both
players follow an exact correlated equilibrium. Its total payoff is three exactly when the
recommendations always differ. It is $4/5$ exactly for the single joint law with weights
$(0,2/5,2/5,1/5)$ on $DD,DH,HD,HH$. These are respectively the maximum and minimum totals
without any requirement that the two players receive the same expected payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.13, p. 96, asks about Nash equilibria. The extremizing
recommendation laws, including the equality cases for this game, are proved here. -/
theorem extremizers (μ : (Fin 2 → Fin 2) → ℝ) (he : IsCorrelatedEq cost μ 0) :
    (earn μ 0 + earn μ 1 = 3 ↔ μ ![0, 0] = 0 ∧ μ ![1, 1] = 0) ∧
    (earn μ 0 + earn μ 1 = 4 / 5 ↔ μ ![0, 0] = 0 ∧ μ ![0, 1] = 2 / 5 ∧
      μ ![1, 0] = 2 / 5 ∧ μ ![1, 1] = 1 / 5) := by
  obtain ⟨dist, _, _, hb, hc⟩ := (obedience_iff μ).mp he
  have hs := dist.2; rw [four] at hs
  have h₀ := dist.1 ![0, 0]; have h₁ := dist.1 ![1, 1]
  obtain ⟨hu, hv⟩ := returns μ
  constructor
  · constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, d⟩; linarith
  · constructor
    · intro h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨a, b, c, d⟩; linarith

end MathlibExt.GameTheory.HawkDovePayoffs
