/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.GameTheory.EvolutionaryGame
import Mathlib.Tactic

/-!
# A uniform payoff barrier for strict pure residents

The fraction of agents using the invading lottery need not equal the frequency of actions
different from the resident's: the lottery may itself put mass on the resident action.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 7.3, p. 147, asks for stability under a strict
resident-column advantage. Section 7.1, equations (7.2)–(7.3), p. 139, gives the population
returns. The quantitative barrier against all mixed invaders and its sharpness are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.StrictResident

open Convexity LemkeHowsonWanted EvolutionaryGame Finset Set

variable {X : Type*} [Fintype X]

/-- **Pure resident's payoff advantage at a given invading share.**
In a finite symmetric bimatrix game with row matrix $A$ and column matrix its transpose,
let the resident always play $i$ and the invader use lottery $q$. Each player meets an invader
with probability $e$ and a resident otherwise. Within a match, the actions are independently
drawn. The advantage is the resident's expected payoff minus the invader's against the same
population. Only $0\le e\le1$ denotes a fraction; the expression is affine in any real $e$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, equations (7.2)–(7.3), p. 139, give the two returns under population mixing.
Exercise 7.3, p. 147, asks about a pure resident with a strict advantage. The definition here
specializes the difference of those returns to a pure resident and any mixed invader. -/
noncomputable def advantage (A : X → X → ℝ) (i : X) (q : StdSimplex ℝ X) (e : ℝ) : ℝ :=
  let r : StdSimplex ℝ X := .single i
  (1 - e) * (bilinPayoff A r r - bilinPayoff A q r) + e * (bilinPayoff A r q - bilinPayoff A q q)

private theorem total (q : StdSimplex ℝ X) : ∑ j, q.weights j = 1 := by
  simp

omit [Fintype X] in
private theorem away_pos [Finite X] (i : X) (q : StdSimplex ℝ X) (hd : q ≠ .single i) :
    0 < 1 - q.weights i := by
  classical
  let := Fintype.ofFinite X
  by_contra! h; have hi : q.weights i = 1 := by linarith [q.weights_apply_le_one i]
  have hz : ∑ j ∈ univ.erase i, q.weights j = 0 := by
    rw [sum_erase_eq_sub (mem_univ i), total, hi]; ring
  have he := (sum_eq_zero_iff_of_nonneg fun j _ => q.nonneg j).mp hz
  apply hd; apply StdSimplex.ext; apply Finsupp.ext; intro j
  by_cases hj : j = i
  · subst j; simpa [StdSimplex.weights_single] using hi
  · simpa [StdSimplex.weights_single, Finsupp.single_apply, hj, Ne.symm hj] using
      he j (by simp [hj])

private noncomputable abbrev col (A : X → X → ℝ) (i : X) (q : StdSimplex ℝ X) (k : X) : ℝ :=
  A i k - ∑ j, q.weights j * A j k

private theorem col_bound (A : X → X → ℝ) (i k : X) (q : StdSimplex ℝ X) (b : ℝ)
    (h : ∀ j, j ≠ i → b ≤ A i k - A j k) : (1 - q.weights i) * b ≤ col A i q k := by
  classical
  have low := sum_le_sum (s := univ.erase i) (fun j hj =>
    mul_le_mul_of_nonneg_left (h j (ne_of_mem_erase hj)) (q.nonneg j))
  rw [← sum_mul, sum_erase_eq_sub (mem_univ i), total] at low
  have ident : ∑ j ∈ univ.erase i, q.weights j * (A i k - A j k) = col A i q k := by
    rw [sum_erase_eq_sub (mem_univ i)]; simp only [sub_self, mul_zero, sub_zero, mul_sub,
      sum_sub_distrib, ← sum_mul, total, one_mul, col]
  rwa [ident] at low

private theorem adv_col (A : X → X → ℝ) (i : X) (q : StdSimplex ℝ X) (e : ℝ) : advantage A i q e =
    (1 - e) * col A i q i + e * ∑ k, q.weights k * col A i q k := by
  classical
  have mix : ∀ z : StdSimplex ℝ X, bilinPayoff A (.single i) z - bilinPayoff A q z =
      ∑ k, z.weights k * col A i q k := by
    intro z
    have pure : bilinPayoff A (.single i) z = ∑ k, A i k * z.weights k := by
      simp [bilinPayoff, Finsupp.single_apply]
    rw [pure, bilinPayoff]; simp only [col, mul_sub, sum_sub_distrib]
    congr 1
    · apply sum_congr rfl; intro k _; ring
    · rw [sum_comm]; apply sum_congr rfl; intro k _; rw [mul_sum]
      apply sum_congr rfl; intro j _; ring
  rw [advantage, mix, mix]; simp [StdSimplex.weights_single, Finsupp.single_apply]

/-- **Quantitative protection against every mixed invader.**
In a finite symmetric game with payoffs $A$ to a player and the transposed table to its
opponent, suppose each alternative action loses at least $g>0$ to resident action $i$ against
$i$. In any other column an alternative can outperform $i$ by at most $R\ge0$; the range of
all payoff entries is one valid choice of $R$. For invader lottery $q$ write $t=1-q_i$, and
let $e\in[0,1]$ be its population share. The resident advantage is at least
$t[g-(g+R)et]$. In particular every distinct lottery loses whenever $et<g/(g+R)$, hence also
under the common bound $e<g/(g+R)$. No positive advantage is promised for an identical type.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 7.3, p. 147, asks about stability given strict pure payoff comparisons;
equations (7.2)–(7.3), p. 139, give the two types' population returns. The finite-share inequality,
its constants and the effective off-resident probability for mixed invaders are proved here. -/
theorem advantage_bound (A : X → X → ℝ) (i : X) (g R : ℝ) (hg : 0 < g) (hR : 0 ≤ R)
    (gap : ∀ j, j ≠ i → g ≤ A i i - A j i)
    (loss : ∀ j k, j ≠ i → k ≠ i → A j k - A i k ≤ R)
    (q : StdSimplex ℝ X) (e : ℝ) (he : e ∈ Icc (0 : ℝ) 1) :
    let t := 1 - q.weights i
    t * (g - (g + R) * e * t) ≤ advantage A i q e ∧
    (q ≠ .single i → e * t < g / (g + R) → 0 < advantage A i q e) := by
  classical
  let t := 1 - q.weights i
  have h₁ := col_bound A i i q g gap
  have lower (k : X) (hk : k ≠ i) : t * (-R) ≤ col A i q k :=
    col_bound A i k q (-R) fun j hj => by linarith only [loss j k hj hk]
  have h₂ := sum_le_sum (s := univ.erase i) (fun k hk =>
    mul_le_mul_of_nonneg_left (lower k (ne_of_mem_erase hk)) (q.nonneg k))
  rw [← sum_mul, sum_erase_eq_sub (mem_univ i), total] at h₂
  have hc := sum_erase_add univ (fun k => q.weights k * col A i q k) (mem_univ i)
  have coef : 0 ≤ 1 - e + e * q.weights i :=
    add_nonneg (sub_nonneg.mpr he.2) (mul_nonneg he.1 (q.nonneg i))
  have bound : t * (g - (g + R) * e * t) ≤ advantage A i q e := by
    rw [adv_col, ← hc]; dsimp [t] at h₂ ⊢
    nlinarith only [mul_le_mul_of_nonneg_left h₁ coef, mul_le_mul_of_nonneg_left h₂ he.1]
  refine ⟨bound, fun hq h => lt_of_lt_of_le (mul_pos (away_pos i q hq) ?_) bound⟩
  have := (lt_div_iff₀ (add_pos_of_pos_of_nonneg hg hR)).mp h; dsimp [t]; linarith

/-- **Common invasion-share guarantee from the range of the payoffs.**
Take a finite symmetric game with every entry of its row matrix $A$ in $[L,U]$. Suppose
against pure resident $i$ every other action loses at least $g>0$ relative to $i$. Then
in a population containing any distinct mixed invader $q$ with share $0\le e\le1$, the
resident earns strictly more whenever $e<g/(g+U-L)$. There is no lower bound on the amount
of mass the invading lottery puts off $i$, other than its being nonzero. At the displayed
threshold strictness is not asserted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 7.3, p. 147, asks to infer evolutionary stability from strict
comparisons, without a numerical share. This common bound in terms of the gap and range,
for every mixed invader, is proved here. -/
theorem range_barrier (A : X → X → ℝ) (i : X) {g L U : ℝ} (hg : 0 < g)
    (gap : ∀ j, j ≠ i → g ≤ A i i - A j i) (box : ∀ j k, A j k ∈ Icc L U)
    (q : StdSimplex ℝ X) (hq : q ≠ .single i) (e : ℝ) (he : e ∈ Icc (0 : ℝ) 1)
    (small : e < g / (g + (U - L))) : 0 < advantage A i q e := by
  have hR := sub_nonneg.mpr ((box i i).1.trans (box i i).2)
  have bd (j k : X) (_ : j ≠ i) (_ : k ≠ i) : A j k - A i k ≤ U - L :=
    sub_le_sub (box j k).2 (box i k).1
  apply (advantage_bound A i g (U - L) hg hR gap bd q e he).2 hq
  exact lt_of_le_of_lt (by nlinarith only [mul_nonneg he.1 (q.nonneg i)]) small

/-- **Strict pure resident stability against mixed types at one common share threshold.**
Let $A$ give a player's payoff in a symmetric game with finitely many actions, and suppose
$A_{ii}>A_{ji}$ whenever $j\ne i$. The point mass on $i$ is evolutionarily stable against every
distinct mixed strategy. Furthermore some $b\in(0,1]$ works for all such strategies: at each
mutant share $0\le e<b$ the resident earns strictly more than the mutant in that population.
With just one available action there are no distinct mutants and the comparison is vacuous.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 7.3, p. 147, asks for stability under these strict entry comparisons;
Definition 7.1.1, p. 139, formulates the test for pure mutants. The extension to all mixed
mutants with a common share threshold, including the singleton convention, is proved here. -/
theorem ess_and_common_share (A : X → X → ℝ) (i : X) (strict : ∀ j, j ≠ i → A j i < A i i) :
    IsEvolutionarilyStable (bilinPayoff A) (.single i) ∧ ∃ b ∈ Ioc (0 : ℝ) 1,
      ∀ q : StdSimplex ℝ X, q ≠ .single i → ∀ e ∈ Ico (0 : ℝ) b, 0 < advantage A i q e := by
  classical
  obtain ⟨g, hg, gap⟩ : ∃ g > (0 : ℝ), ∀ j, j ≠ i → g ≤ A i i - A j i := by
    by_cases h : (univ.erase i).Nonempty
    · obtain ⟨j, hj, hm⟩ := (univ.erase i).exists_min_image (fun j => A i i - A j i) h
      exact ⟨_, sub_pos.mpr (strict j (ne_of_mem_erase hj)), fun k hk => hm k (by simp [hk])⟩
    · exact ⟨1, zero_lt_one, fun j hj => (h ⟨j, by simp [hj]⟩).elim⟩
  have ne : (univ : Finset (X × X)).Nonempty := ⟨(i, i), Finset.mem_univ _⟩
  obtain ⟨a, _, lo⟩ := univ.exists_min_image (fun z : X × X => A z.1 z.2) ne
  obtain ⟨z, _, hi⟩ := univ.exists_max_image (fun z : X × X => A z.1 z.2) ne
  let L := A a.1 a.2; let U := A z.1 z.2
  have box (j k : X) : A j k ∈ Icc L U :=
    ⟨lo (j, k) (Finset.mem_univ _), hi (j, k) (Finset.mem_univ _)⟩
  have hR := sub_nonneg.mpr ((box i i).1.trans (box i i).2)
  let b := g / (g + (U - L)); have den := add_pos_of_pos_of_nonneg hg hR
  have bp : 0 < b := div_pos hg den
  have bl : b ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
  have h (q : StdSimplex ℝ X) (hq : q ≠ .single i) (e : ℝ) (he : e ∈ Ico (0 : ℝ) b) :=
    range_barrier A i hg gap box q hq e ⟨he.1, he.2.le.trans bl⟩ he.2
  refine ⟨fun q hq => Or.inl ?_, b, ⟨bp, bl⟩, h⟩
  simpa [advantage, sub_pos] using h q hq 0 ⟨le_rfl, bp⟩

/-- **The gap-to-range threshold is sharp already for two actions.**
Given $0<g\le R$, a two-action symmetric game has entries in $[0,R]$, a resident-column gap
of exactly $g$ at action zero, and actual resident advantage $t[g-(g+R)et]$ against every
mixed invader, with $t$ the probability of action one and $e$ its type's population share.
Against the pure alternative, exactly the shares below $g/(g+R)$ give a strict advantage; the
types tie at equality. Thus the common range-only threshold cannot be increased in general.
The identity holds algebraically for real $e$, with only $e\in[0,1]$ interpreted as a share.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 7.3, p. 147, asks about stability of a pure strategy, not optimal
constants. This parameterized extremal game, mixed-payoff identity and tie case are proved here. -/
theorem sharp_two_actions (g R : ℝ) (hg : 0 < g) (hR : g ≤ R) :
    ∃ A : Fin 2 → Fin 2 → ℝ, (∀ j k, A j k ∈ Icc 0 R) ∧ A 0 0 - A 1 0 = g ∧
      (∀ (q : StdSimplex ℝ (Fin 2)) (e : ℝ), advantage A 0 q e =
        q.weights 1 * (g - (g + R) * e * q.weights 1)) ∧
      advantage A 0 (.single 1) (g / (g + R)) = 0 ∧
      ∀ e, 0 < advantage A 0 (.single 1) e ↔ e < g / (g + R) := by
  let A : Fin 2 → Fin 2 → ℝ := ![![g, 0], ![0, R]]
  have eq (q : StdSimplex ℝ (Fin 2)) (e : ℝ) : advantage A 0 q e =
      q.weights 1 * (g - (g + R) * e * q.weights 1) := by
    have hw : q.weights 0 = 1 - q.weights 1 := by linarith [q.total_fin_two]
    simp [A, advantage, bilinPayoff, Fin.sum_univ_two, hw, Finsupp.single_apply]; ring
  refine ⟨A, ?_, by simp [A], eq, ?_, ?_⟩
  · intro j k; fin_cases j <;> fin_cases k <;> simp [A, Set.Icc] <;> grind
  · rw [eq]; simp [mul_div_cancel₀ _ (by linarith : g + R ≠ 0)]
  · intro e; rw [eq, lt_div_iff₀ (by linarith : 0 < g + R)]
    simp only [StdSimplex.weights_single, Finsupp.single_eq_same, one_mul, mul_one, sub_pos]
    rw [mul_comm]

/-- **Pointwise strictness on infinitely many actions need not give a uniform barrier.**
There is a symmetric game on the natural-number actions, with all entries in $[-1,1]$, where
zero strictly outperforms each alternative against zero but those positive payoff gaps have
no common positive lower bound. At every population share $0<e\le1$ some pure alternative
earns strictly more than zero against the population with fraction $e$ of that alternative
and the rest resident. The invader can depend on $e$: this is failure of a uniform threshold,
not a claim that a fixed invader beats the resident at arbitrarily small shares.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 7.3, p. 147, asks about strict comparisons in a finite table. This
bounded countable example, its shrinking column gaps and the failure of a common share bound
even for pure invaders are proved here, not attributed to the exercise. -/
theorem countable_obstruction : ∃ A : ℕ → ℕ → ℝ,
    (∀ j k, A j k ∈ Icc (-1 : ℝ) 1) ∧ (∀ j ≠ 0, A j 0 < A 0 0) ∧
    (∀ g > 0, ∃ j ≠ 0, A 0 0 - A j 0 < g) ∧
    ∀ e ∈ Ioc (0 : ℝ) 1, ∃ j ≠ 0,
      (1 - e) * (A 0 0 - A j 0) + e * (A 0 j - A j j) < 0 := by
  let A (j k : ℕ) : ℝ := if j = 0 then 0 else if k = 0 then -(1 / (j : ℝ)) else 1
  have small (x : ℝ) (hx : 0 < x) : ∃ j : ℕ, j ≠ 0 ∧ 1 / (j : ℝ) < x := by
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / x)
    have hjp := lt_trans (one_div_pos.mpr hx) hj
    refine ⟨j, by exact_mod_cast hjp.ne', (div_lt_iff₀ hjp).mpr ?_⟩
    simpa [mul_comm] using (div_lt_iff₀ hx).mp hj
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro j k; by_cases h : j = 0
    · simp [A, h, Set.mem_Icc]
    · have hj : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have hpos : (0 : ℝ) < j := by linarith
      have hr : 1 / (j : ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
      by_cases hk : k = 0
      · simp only [A, ite_eq_right h, ite_eq_left hk, Set.mem_Icc]; constructor <;>
          linarith [one_div_pos.mpr hpos]
      · simp [A, h, hk, Set.mem_Icc]
  · intro j hj; simp [A, hj, Nat.pos_of_ne_zero hj]
  · intro g hg; obtain ⟨j, hj, h⟩ := small g hg; exact ⟨j, hj, by simpa [A, hj] using h⟩
  · intro e he; obtain ⟨j, hj, h⟩ := small e he.1
    refine ⟨j, hj, ?_⟩
    have hj₀ : A j 0 = -(1 / (j : ℝ)) := by simp [A, hj]
    have hjj : A j j = 1 := by simp [A, hj]
    rw [hj₀, hjj]; change (1 - e) * (0 - -(1 / (j : ℝ))) + e * (0 - 1) < 0
    nlinarith only [h, mul_nonneg he.1.le (by positivity : 0 ≤ 1 / (j : ℝ))]

end MathlibExt.GameTheory.StrictResident
