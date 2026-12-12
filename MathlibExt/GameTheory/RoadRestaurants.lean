/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-! # Competing for a uniform customer on a four-mile road -/

@[expose] public section

open MeasureTheory Matrix Convexity Set Finset
open MathlibExt.GameTheory.ZeroSumOptimal MathlibExt.GameTheory.ZeroSumLP

namespace MathlibExt.GameTheory.RoadRestaurants

/-- **The single restaurant's share of customers.**
A customer is uniform on the real interval $[0,4]$. The first firm has one outlet at $a$;
the second has outlets at $b$ and $c$, which need not be distinct. The customer selects the
nearest occupied site, breaking ties between distinct sites in favor of the smaller coordinate,
and then chooses uniformly among all outlets at the selected site. The first firm's payoff
is the resulting visit probability, computed by integrating the conditional share against
Lebesgue length and dividing by four. In particular, outlets sharing a site do not count as
additional sites in the nearest-site decision.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.12 and Figure 2.7, pp. 51–52, give the nearest-site rule, uniform choice at that
site and a uniform customer on the road. The arbitrary-coordinate integral and leftward
choice at a tie between distinct sites are the formulation used here. -/
noncomputable def visitShare (a b c : ℝ) : ℝ :=
  let wins (z t : ℝ) := |t - a| < |t - z| ∨ (|t - a| = |t - z| ∧ a ≤ z)
  let cell := {t ∈ Icc (0 : ℝ) 4 | wins b t ∧ wins c t}
  let count : ℝ := 1 + (if b = a then 1 else 0) + (if c = a then 1 else 0)
  (∫ t : ℝ, cell.indicator (fun _ => 1 / count) t) / 4

private noncomputable def lowerCut (a z : ℝ) := if z < a then (a + z) / 2 else 0
private noncomputable def upperCut (a z : ℝ) := if a < z then (a + z) / 2 else 4

private theorem nearer_left {t a z : ℝ} (haz : a < z) (ht : t < (a + z) / 2) :
    |t - a| < |t - z| := by
  rw [abs_of_nonpos (show t - z ≤ 0 by linarith), abs_lt]
  constructor <;> linarith

private theorem nearer_right {t a z : ℝ} (haz : a < z) (ht : (a + z) / 2 < t) :
    |t - z| < |t - a| := by
  rw [abs_of_nonneg (show 0 ≤ t - a by linarith), abs_lt]
  constructor <;> linarith

private theorem bisector {t a z : ℝ} (ht : t ∈ Icc (0 : ℝ) 4) (hm : t ≠ (a + z) / 2) :
    (|t-a| < |t-z| ∨ (|t-a| = |t-z| ∧ a ≤ z)) ↔
      lowerCut a z ≤ t ∧ t ≤ upperCut a z := by
  rcases lt_trichotomy a z with h | rfl | h
  · rcases lt_or_gt_of_ne hm with l | r
    · simp [lowerCut, upperCut, h, h.not_gt, ht.1, l.le, nearer_left h l]
    · have strict := nearer_right h r
      simp [lowerCut, upperCut, h, h.not_gt, r.not_ge, strict.not_gt, strict.ne']
  · simp [lowerCut, upperCut, ht.1, ht.2]
  · rw [add_comm a z] at hm
    rcases lt_or_gt_of_ne hm with l | r
    · have strict := nearer_left h l
      simp [lowerCut, upperCut, h, h.not_gt, add_comm a z, l.not_ge, strict.not_gt]
    · simp [lowerCut, upperCut, h, h.not_gt, add_comm a z, r.le, ht.2, nearer_right h r]

private theorem off_point (m : ℝ) : ∀ᵐ t : ℝ, t ≠ m := by
  rw [ae_iff]; simp

private theorem share_formula (a b c : ℝ) :
    visitShare a b c =
      max (min 4 (min (upperCut a b) (upperCut a c)) -
        max 0 (max (lowerCut a b) (lowerCut a c))) 0 /
      (1 + (if b = a then 1 else 0) + (if c = a then 1 else 0)) / 4 := by
  let l := max 0 (max (lowerCut a b) (lowerCut a c))
  let r := min 4 (min (upperCut a b) (upperCut a c))
  let count : ℝ := 1 + (if b = a then 1 else 0) + (if c = a then 1 else 0)
  unfold visitShare
  apply congrArg (· / 4)
  calc
    _ = ∫ t : ℝ, (Icc l r).indicator (fun _ => 1 / count) t := by
      apply integral_congr_ae
      filter_upwards [off_point ((a+b)/2), off_point ((a+c)/2)] with t hb hc
      let W (z : ℝ) := |t-a| < |t-z| ∨ (|t-a| = |t-z| ∧ a ≤ z)
      have iff : (t ∈ Set.Icc (0 : ℝ) 4 ∧ W b ∧ W c) ↔ t ∈ Set.Icc l r := by
        by_cases ht : t ∈ Set.Icc (0 : ℝ) 4
        · change (_ ∧ (_ ∨ _) ∧ (_ ∨ _)) ↔ _
          rw [bisector ht hb, bisector ht hc]
          simp only [Set.mem_Icc, l, r, max_le_iff, le_min_iff] at *; tauto
        · simp only [Set.mem_Icc, l, r, max_le_iff, le_min_iff] at *; tauto
      by_cases yes : t ∈ Set.Icc l r
      · rw [indicator_of_mem (iff.mpr yes), indicator_of_mem yes]
      · rw [indicator_of_notMem (mt iff.mp yes), indicator_of_notMem yes]
    _ = _ := by rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc];
                simp [smul_eq_mul, div_eq_mul_inv, count, l, r]

/-- **Two-outlet placements at the three mileposts.**
Number the allowed restaurant sites $0,1,2$ from left to right, at mileposts $1,2,3$ of the
four-mile road. The two-outlet firm's six actions are the unordered pairs with repetition,
listed as $LL,LC,LR,CC,CR,RR$. In particular a double placement still opens two restaurants.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.12 and Figure 2.7, pp. 51–52, specify three sites and permit co-location. This
enumeration and indexing are defined here. -/
def placement : Fin 6 → Fin 3 × Fin 3 :=
  ![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

/-- **Visit-probability matrix of the three-site road game.**
The first firm maximizes its visit probability and selects one of the three mileposts on
$[0,4]$, indexed left to right. The second firm minimizes this share and chooses the columns
$LL,LC,LR,CC,CR,RR$. Each entry uses the uniform customer's nearest occupied location and a
uniform pick among restaurants at that location. A tie between distinct nearest sites goes
to the left, a convention immaterial to the probability under uniform road length.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.12, pp. 51–52, defines the visit payoff; Figure 2.7 gives the mile intervals.
The matrix of integrated visit shares in this column order is defined here. -/
noncomputable def roadGame : Matrix (Fin 3) (Fin 6) ℝ := Matrix.of fun i j =>
  visitShare ((i : ℝ) + 1) (((placement j).1 : ℝ) + 1) (((placement j).2 : ℝ) + 1)

/-- **The six columns account for every ordered pair of outlets.**
A customer on $[0,4]$ is uniform and chooses at the nearest occupied site, uniformly among
its restaurants. Let $u,v$ be any two site indices from $0,1,2$, including equal indices,
corresponding to mileposts $1,2,3$. There is a column of the three-site game representing
$(u,v)$ or its reversal, whose row payoff at every site is the visit share against those two
outlets in their given order. Thus treating the second firm's two outlets as distinguishable
does not add a new pure payoff vector.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.12, pp. 51–52, permits two outlets to occupy the same site. The reduction of
all nine ordered choices to six payoff columns is verified here. -/
theorem ordered_placements_covered (u v : Fin 3) : ∃ j : Fin 6,
    (placement j = (u, v) ∨ placement j = (v, u)) ∧ ∀ i : Fin 3,
      roadGame i j = visitShare ((i : ℝ) + 1) ((u : ℝ) + 1) ((v : ℝ) + 1) := by
  obtain ⟨j, h⟩ := (by decide : ∀ u v : Fin 3, ∃ j : Fin 6,
    placement j = (u, v) ∨ placement j = (v, u)) u v
  refine ⟨j, h, fun i => ?_⟩
  rcases h with h | h
  · simp [roadGame, h]
  · simp only [roadGame, Matrix.of_apply, h, share_formula]
    rw [min_comm (upperCut _ _) (upperCut _ _), max_comm (lowerCut _ _) (lowerCut _ _)]
    congr 2; ring

/-- **Exact customer shares for the eighteen road placements.**
A single-outlet firm competes with a two-outlet firm at mileposts $1,2,3$ along $[0,4]$.
Under a uniform customer and uniform restaurant choice at the nearest occupied site, the
matrix of visit probabilities for the single-outlet firm has rows $L,C,R$ and columns
$LL,LC,LR,CC,CR,RR$. Its rows, respectively, are
$(1/3,3/16,1/4,3/8,3/8,1/2)$, $(5/8,5/16,1/4,1/3,5/16,5/8)$ and
$(1/2,3/8,1/4,3/8,3/16,1/3)$. Nearest-site ties between distinct mileposts have zero length.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.12 and Figure 2.7, pp. 51–52, specify the placement and customer rules. The
payoff entries and the Lebesgue midpoint-cell computation are derived here. -/
theorem roadGame_entries : roadGame =
    !![1/3, 3/16, 1/4, 3/8, 3/8, 1/2;
       5/8, 5/16, 1/4, 1/3, 5/16, 5/8;
       1/2, 3/8, 1/4, 3/8, 3/16, 1/3] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [roadGame, placement, share_formula, lowerCut, upperCut, max_def, min_def]

private noncomputable abbrev center := StdSimplex.single (R := ℝ) (1 : Fin 3)
private noncomputable abbrev flank := StdSimplex.single (R := ℝ) (2 : Fin 6)

private theorem certificate : matrixGameValue roadGame = 1/4 ∧ IsMaximinStrategy roadGame center ∧
    IsMinimaxStrategy roadGame flank := by
  apply matrixGameValue_eq_of_certificate
  · intro j
    fin_cases j <;> norm_num [roadGame_entries, center, vecMul, dotProduct, Fin.sum_univ_three,
      Finsupp.single_eq_pi_single, Pi.single_apply]
  · intro i
    fin_cases i <;> norm_num [roadGame_entries, flank, mulVec, dotProduct, Fin.sum_univ_succ,
      Finsupp.single_eq_pi_single, Pi.single_apply]

/-- **The one-outlet firm's equilibrium share is one quarter.**
On a four-mile road with candidate sites one, two and three miles from the left endpoint,
the first firm opens one restaurant and the second opens two, possibly together. A uniform
customer picks a closest occupied site, then a uniformly chosen restaurant there; ties between
distinct nearest sites concern only isolated points. The game value in the first firm's visit
probability is $1/4$. Opening at the center is maximin; the pair consisting of the left and
right sites is minimax. Alternatively, a fair lottery on the left and right sites is maximin
for the first firm. The guarantees allow either firm any lottery on its placements.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.12 and Figure 2.7, pp. 51–52, ask for a value and optimal strategies with one and
two outlets. The exact value, pure saddle and mixed maximizing strategy are proved here. -/
theorem value_and_placements : matrixGameValue roadGame = 1 / 4 ∧
    IsMaximinStrategy roadGame (.single 1) ∧ IsMinimaxStrategy roadGame (.single 2) ∧
    IsMaximinStrategy roadGame (.duple 0 2 (s := 1 / 2) (t := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)) := by
  refine ⟨certificate.1, certificate.2.1, certificate.2.2, ?_⟩
  rw [isMaximinStrategy_iff (by decide) (by decide), certificate.1, roadGame_entries]
  intro j
  fin_cases j <;> norm_num [vecMul, dotProduct, Fin.sum_univ_three, StdSimplex.weights_duple,
    Finsupp.single_apply]

/-- **All optimal lotteries in the four-mile restaurant game.**
The first firm selects one of the left, center and right sites at miles $1,2,3$, with respective
probabilities $p_L,p_C,p_R$. The second firm selects an unordered pair of these sites, allowing
repetitions. Both randomize independently. A uniform customer on $[0,4]$ selects a nearest
occupied site and chooses uniformly among the outlets there. The first firm maximizes its
visit probability and the second minimizes it. The first firm's lottery is optimal exactly
when $3p_L+p_C\le2$ and $3p_R+p_C\le2$. The only optimal second-firm law puts probability one
on the left-right pair. Thus a fair lottery on the two outer sites is another optimal first-firm
strategy, without requiring either firm to put positive mass on every action.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.12, pp. 51–52, requests some optimal strategies. The two inequalities describing
all maximizing lotteries and the uniqueness of the minimizing placement law are derived here. -/
theorem optimal_lotteries (p : StdSimplex ℝ (Fin 3)) (q : StdSimplex ℝ (Fin 6)) :
    (IsMaximinStrategy roadGame p ↔
      3 * p.weights 0 + p.weights 1 ≤ 2 ∧ 3 * p.weights 2 + p.weights 1 ≤ 2) ∧
    (IsMinimaxStrategy roadGame q ↔ q = .single 2) := by
  have v := certificate.1
  have ptotal := p.total_of_fintype
  rw [Fin.sum_univ_three] at ptotal
  have nn0 := p.weights_nonneg 0
  have nn1 := p.weights_nonneg 1
  have nn2 := p.weights_nonneg 2
  constructor
  · rw [isMaximinStrategy_iff (by decide) (by decide), v, roadGame_entries]
    constructor
    · intro best; have h₁ := best 1; have h₄ := best 4
      norm_num [vecMul, dotProduct, Fin.sum_univ_three] at h₁ h₄
      constructor <;> linarith
    · rintro ⟨h₁, h₄⟩ j
      fin_cases j <;> norm_num [vecMul, dotProduct, Fin.sum_univ_three] <;> linarith
  · constructor
    · intro opt
      have cap := (isMinimaxStrategy_iff (by decide) (by decide) roadGame q).1 opt 1
      rw [v, roadGame_entries] at cap
      have total := q.total_of_fintype
      rw [Fin.sum_univ_succ] at total
      norm_num [Fin.sum_univ_succ] at total
      norm_num [mulVec, dotProduct, Fin.sum_univ_succ] at cap
      have n₀ := q.weights_nonneg 0; have n₁ := q.weights_nonneg 1
      have n₃ := q.weights_nonneg 3; have n₄ := q.weights_nonneg 4
      have n₅ := q.weights_nonneg 5
      apply StdSimplex.ext; ext j
      fin_cases j <;> norm_num [Finsupp.single_eq_pi_single, Pi.single_apply] <;> linarith
    · rintro rfl; exact certificate.2.2

end MathlibExt.GameTheory.RoadRestaurants
