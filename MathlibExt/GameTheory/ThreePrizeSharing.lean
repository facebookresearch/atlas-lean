/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# Sharing one of three prizes

Two players choose independently. An unshared prize pays its full value; a shared prize pays
half its value to each player. The third action can have zero equilibrium probability even
though its value is positive. We separate the boundary at which it enters the symmetric mix.
-/

@[expose] public noncomputable section

open Convexity Finset
open MathlibExt.GameTheory.LemkeHowsonWanted

namespace MathlibExt.GameTheory.ThreePrizeSharing

/-- **Payoff when players split a prize only on collision.** With a common list of prizes,
a player choosing $i$ against $j$ gets $v_i$ when $i\ne j$, and $v_i/2$ when $i=j$. The other
player's matrix is the transpose. The definition permits any finite number of prizes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.5, p. 95, specifies the three-prize game and
asks for its matrix. The formula for an arbitrary finite prize list is defined here. -/
def share {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) : ℝ := if i = j then v i / 2 else v i

/-- **Row payoff matrix for three prizes.** Order the actions by the prizes $l,s,t$. The
row choosing a prize receives its full value in the two off-diagonal cells and half its value
on the diagonal. The second player's entries are the transpose of this row-payoff matrix.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.2.2 and Figure 4.3, pp. 77–78, use equal sharing
for two choices; Exercise 4.5, p. 95, asks for the three-choice table. The entries below are
calculated here without needing order assumptions on the three real values. -/
theorem three_prize_matrix (l s t : ℝ) : share ![l, s, t] =
    ![![l / 2, l, l], ![s, s / 2, s], ![t, t, t / 2]] := by
  funext i j; fin_cases i <;> fin_cases j <;> norm_num [share]

private abbrev Law (n : ℕ) := StdSimplex ℝ (Fin n)
private def score {n : ℕ} (v : Fin n → ℝ) (p : Law n) (i : Fin n) := v i * (1 - p.weights i / 2)

private theorem gain {n : ℕ} (v : Fin n → ℝ) (p : Law n) (i : Fin n) :
    ∑ j, share v i j * p.weights j = score v p i := by
  have h (j) : share v i j * p.weights j =
      v i * p.weights j - (if j = i then v i * p.weights j / 2 else 0) := by
    by_cases eq : j = i <;> simp [share, eq, Ne.symm]; ring
  simp_rw [h]; rw [sum_sub_distrib, ← mul_sum, p.total_of_fintype, Fintype.sum_ite_eq'];
  unfold score; ring

private theorem criterion {n : ℕ} (v : Fin n → ℝ) (x y : Law n) :
    IsBimatrixNash (share v) (Function.swap (share v)) x y ↔
      (∀ i, x.weights i ≠ 0 → ∀ j, score v y j ≤ score v y i) ∧
      (∀ i, y.weights i ≠ 0 → ∀ j, score v x j ≤ score v x i) := by
  rw [isBimatrixNash_iff]; simp only [bestResponses₁, bestResponses₂, mem_filter, mem_univ,
    true_and, Function.swap, gain, mul_comm (x.weights _)]

private theorem unique {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) {x y : Law n}
    (hx : IsBimatrixNash (share v) (Function.swap (share v)) x x)
    (hy : IsBimatrixNash (share v) (Function.swap (share v)) y y) : x = y := by
  have h₁ := ((criterion v x x).mp hx).1
  have h₂ := ((criterion v y y).mp hy).1
  have exists_lt {p q : Law n} (hne : p ≠ q) : ∃ i, p.weights i < q.weights i := by
    by_contra! hh
    apply hne; apply StdSimplex.ext; ext i
    exact ((sum_eq_sum_iff_of_le (fun a _ => hh a)).mp
      (q.total_of_fintype.trans p.total_of_fintype.symm) i (mem_univ i)).symm
  by_contra neq
  obtain ⟨i, hi⟩ := exists_lt neq
  obtain ⟨j, hj⟩ := exists_lt (Ne.symm neq)
  have hxi := h₁ j (ne_of_gt ((y.weights_nonneg j).trans_lt hj)) i
  have hyj := h₂ i (ne_of_gt ((x.weights_nonneg i).trans_lt hi)) j
  dsimp [score] at hxi hyj
  nlinarith [mul_lt_mul_of_pos_left hi (hv i), mul_lt_mul_of_pos_left hj (hv j)]

private theorem pureScore {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    score v (StdSimplex.single j) i = share v i j := by
  by_cases h : i = j <;> simp [score, share, h, StdSimplex.weights_single, eq_comm]; ring

/-- **Pure equilibria for three decreasing prize values.** Write actions $0,1,2$ in decreasing
order of positive values $l>s>t$. Suppose $l<2s$. The pure Nash profiles of the symmetric
sharing game are exactly $(0,1)$ and $(1,0)$, even allowing arbitrary unilateral lotteries.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.2.2, p. 78, gives the opposite pure choices for
two prizes. Exercise 4.5, p. 95, asks about three prizes with an additional lower bound on the
third value. The full three-prize classification without that extra bound is proved here. -/
theorem pure_pairs {l s t : ℝ} (ht : 0 < t) (hts : t < s) (hsl : s < l) (hls : l < 2 * s)
    (i j : Fin 3) : IsBimatrixNash (share ![l, s, t]) (Function.swap (share ![l, s, t]))
      (.single i) (.single j) ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  rw [criterion]; simp_rw [pureScore]
  fin_cases i <;> fin_cases j <;> norm_num [share, Fin.forall_fin_succ, StdSimplex.weights_single,
    Finsupp.single_apply] <;> grind

private def weights (l s t : ℝ) : Fin 3 → ℝ :=
  if t ≤ 3 * l * s / (2 * (l + s)) then ![(2 * l - s) / (l + s), (2 * s - l) / (l + s), 0]
  else
    let u := 5 * l * s * t / (2 * (l * s + l * t + s * t))
    ![2 * (1 - u / l), 2 * (1 - u / s), 2 * (1 - u / t)]

private theorem cert {l s t : ℝ} (ht : 0 < t) (hts : t < s) (hsl : s < l) (hls : l < 2 * s) :
    ∃ p : Law 3, (∀ i, p.weights i = weights l s t i) ∧
      IsBimatrixNash (share ![l, s, t]) (Function.swap (share ![l, s, t])) p p := by
  have hs : 0 < s := ht.trans hts
  have hl : 0 < l := hs.trans hsl
  have den : 0 < l + s := by positivity
  by_cases h : t ≤ 3 * l * s / (2 * (l + s))
  · let a := (2 * l - s) / (l + s); let b := (2 * s - l) / (l + s)
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    have ha : 0 ≤ a := div_nonneg (by linarith) den.le
    have hb : 0 ≤ b := div_nonneg (by linarith) den.le
    let p : Law 3 := StdSimplex.ofWeights ![a, b, 0] (fun i => by fin_cases i <;> simp [ha, hb])
      (by simpa [Fin.sum_univ_three] using hab)
    have e0 : score ![l, s, t] p 0 = 3 * l * s / (2 * (l + s)) := by
      simp [score, p, a]; field_simp; ring
    have e1 : score ![l, s, t] p 1 = 3 * l * s / (2 * (l + s)) := by
      simp [score, p, b]; field_simp; ring
    have e2 : score ![l, s, t] p 2 = t := by simp [score, p]
    have br (i : Fin 3) (hi : p.weights i ≠ 0) (j : Fin 3) :
        score ![l, s, t] p j ≤ score ![l, s, t] p i := by
      fin_cases i <;> fin_cases j <;> simp_all [p]
    exact ⟨p, fun i => by fin_cases i <;> simp [p, weights, h, a, b],
      (criterion _ _ _).mpr ⟨br, br⟩⟩
  · let u := 5 * l * s * t / (2 * (l * s + l * t + s * t))
    let v := ![l, s, t]
    have d3 : 0 < 2 * (l * s + l * t + s * t) := by positivity
    have hu : u < t := by
      apply (div_lt_iff₀ d3).mpr
      have z := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) den)).mp (lt_of_not_ge h)
      nlinarith [mul_lt_mul_of_pos_right z ht]
    have vr (i : Fin 3) : 0 < v i := by fin_cases i <;> simp [v, hl, hs, ht]
    have lt (i : Fin 3) : u < v i := by fin_cases i <;> simp [v] <;> linarith
    have nonneg (i : Fin 3) : 0 ≤ 2 * (1 - u / v i) := by
      have := (div_lt_one (vr i)).mpr (lt i); linarith
    have add : ∑ i, 2 * (1 - u / v i) = 1 := by
      simp [Fin.sum_univ_three, v, u]; field_simp; ring
    let p := StdSimplex.ofWeights (fun i => 2 * (1 - u / v i)) nonneg add
    have scores (i : Fin 3) : score v p i = u := by
      simp [score, p]; field_simp [(vr i).ne']
    have br (i : Fin 3) (_ : p.weights i ≠ 0) (j : Fin 3) : score v p j ≤ score v p i :=
      le_of_eq ((scores j).trans (scores i).symm)
    refine ⟨p, fun i => ?_, (criterion v p p).mpr ⟨br, br⟩⟩
    fin_cases i <;> simp [p, v, weights, h, u]

/-- **Symmetric mixed equilibrium and the entry threshold for the third prize.** For two
independently mixing players with ordered prize values $0<t<s<l<2s$, equal choices halve
the chosen prize. Put $H=3ls/(2(l+s))$. There is exactly one symmetric Nash lottery. For
$t\le H$ it assigns weights $(2l-s)/(l+s),(2s-l)/(l+s),0$ in decreasing prize order. For
$t>H$ the weight on each value $v$ is $2(1-U/v)$, with $U=5lst/(2(ls+lt+st))$.
At $t=H$ the smallest prize is a best reply but receives no mass.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.2.2, equation (4.1), p. 78, gives the first
weight for the two-prize game. Exercise 4.5, p. 95, asks for the three-prize equilibria with
an additional lower bound on $t$. The entry threshold, the three active weights and the
uniqueness claim throughout the larger ordered range are proved here. -/
theorem symmetric_lottery {l s t : ℝ} (ht : 0 < t) (hts : t < s) (hsl : s < l) (hls : l < 2 * s) :
    let H := 3 * l * s / (2 * (l + s)); let U := 5 * l * s * t / (2 * (l * s + l * t + s * t))
    ∃ p : StdSimplex ℝ (Fin 3), (∀ q,
      IsBimatrixNash (share ![l, s, t]) (Function.swap (share ![l, s, t])) q q ↔ q = p) ∧
      ∀ i, p.weights i = (if t ≤ H then ![(2 * l - s) / (l + s), (2 * s - l) / (l + s), 0]
        else ![2 * (1 - U / l), 2 * (1 - U / s), 2 * (1 - U / t)]) i := by
  intro H U
  obtain ⟨p, hp, ne⟩ := cert ht hts hsl hls
  refine ⟨p, fun q => ⟨fun hq => unique _ ?_ hq ne, fun eq => eq ▸ ne⟩, hp⟩
  intro i; fin_cases i <;> simp <;> linarith

end MathlibExt.GameTheory.ThreePrizeSharing
