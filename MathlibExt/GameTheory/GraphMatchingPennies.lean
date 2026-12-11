/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-! # Generalized matching pennies on a weighted digraph -/

@[expose] public section

open Matrix Finset Convexity ProbabilityTheory
open MathlibExt.GameTheory.ZeroSumOptimal MathlibExt.GameTheory.ZeroSumLP

namespace MathlibExt.GameTheory.GraphMatchingPennies

/-- **Payoff matrix for vertex matching pennies.**
Index a finite directed graph by a vertex type with decidable equality. Write $w_{ij}$ for
its nonnegative real arc weights, using zero for a missing edge. Players simultaneously select
vertices $i$ (row) and $j$ (column). The row player maximizes and receives $w_{ij}$ if they
differ and $w_{ii}-\sum_k w_{ik}$ otherwise; the column player pays that amount. A loop weight
therefore cancels from the game. The matrix formula itself accepts arbitrary real entries.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.17, p. 53, defines this payoff on a nonnegatively weighted digraph. The matrix
representation here fills absent edges with zero. -/
def payoff {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  w - diagonal (fun i => ∑ k, w i k)

private theorem drift {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Matrix ι ι ℝ) (y : ι → ℝ)
    (i : ι) : (payoff w *ᵥ y) i = ∑ j, w i j * (y j - y i) := by
  simp only [payoff, sub_mulVec, Pi.sub_apply, mulVec_diagonal, mul_sub, sum_sub_distrib, sum_mul]
  rfl

private theorem balance {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Matrix ι ι ℝ) (x : ι → ℝ)
    (j : ι) : (x ᵥ* payoff w) j = ∑ i, x i * w i j - x j * ∑ k, w j k := by
  simp only [payoff, vecMul_sub, Pi.sub_apply, vecMul_diagonal]; rfl

private theorem sums_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Matrix ι ι ℝ)
    (x : ι → ℝ) : ∑ j, (x ᵥ* payoff w) j = 0 := by
  simp only [balance, sum_sub_distrib, mul_sum]; rw [sum_comm]; simp

variable {n : ℕ}
private abbrev Vtx (n : ℕ) := Fin (n + 1)

/-- **Zero value and an equalizing row in graph matching pennies.**
On $n+1$ vertices ($n\ge0$), take any directed array of nonnegative real weights $w$, with
zero permitted for missing arcs and any loop weights. Both players mix independently over the
vertices. The row payoff matrix is $A=w-\operatorname{diag}(\sum_j w_{ij})$; the row maximizes
and the column minimizes the expected payoff. The value is zero, there is a maximizing
probability row $x$ with $x^T A=0$, and a minimizing distribution gives each vertex mass
$1/(n+1)$. No connectivity or positive-degree hypothesis is required.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.17, p. 53, asks for the value and a left null probability vector. The supplied
solution in Appendix D, p. 350, uses uniform column play, a reply at a minimum coordinate,
minimax and the zero row sums. Here these conclusions use the library's optimality predicates. -/
theorem value_and_equalizer (w : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hw : ∀ i j, 0 ≤ w i j) :
    matrixGameValue (payoff w) = 0 ∧
    (∃ x : StdSimplex ℝ (Fin (n + 1)), IsMaximinStrategy (payoff w) x ∧ x.weights ᵥ* payoff w = 0) ∧
    ∃ y : StdSimplex ℝ (Fin (n + 1)), IsMinimaxStrategy (payoff w) y ∧
      ∀ i, y.weights i = ((n : ℝ) + 1)⁻¹ := by
  have hn := Nat.zero_lt_succ n
  obtain ⟨a, b, ha, hb, _, _⟩ := exists_isRowLPOptimal_isColLPOptimal hn hn (payoff w)
  obtain ⟨x, _, hx⟩ := ha.exists_isMaximinStrategy
  obtain ⟨y, _, hy⟩ := hb.exists_isMinimaxStrategy
  have row := (isMaximinStrategy_iff hn hn _ x).1 hx
  have col := (isMinimaxStrategy_iff hn hn _ y).1 hy
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ y.weights univ_nonempty
  have hlow : 0 ≤ matrixGameValue (payoff w) := by
    apply le_trans _ (col i); rw [drift]
    exact sum_nonneg fun j _ => mul_nonneg (hw i j) (sub_nonneg.mpr (hmin j (mem_univ _)))
  have nn j : 0 ≤ (x.weights ᵥ* payoff w) j := hlow.trans (row j)
  have heq j : (x.weights ᵥ* payoff w) j = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).1 (sums_zero w x.weights) j (mem_univ _)
  have hv := le_antisymm ((row i).trans_eq (heq i)) hlow
  refine ⟨hv, ⟨x, hx, funext heq⟩, ?_⟩
  let u := StdSimplex.ofWeights (fun _ : Vtx n => ((n : ℝ) + 1)⁻¹) (fun _ => by positivity)
    (by simp [ne_of_gt (show 0 < (n : ℝ) + 1 by positivity)])
  have hu (k) : u.weights k = ((n : ℝ) + 1)⁻¹ := StdSimplex.ofWeights_weights ..
  refine ⟨u, (isMinimaxStrategy_iff hn hn _ _).2 (fun k => ?_), hu⟩
  simp [drift, hu, hv]

/-- **Optimal rows are exactly the stationary laws.**
In the zero-sum vertex game on $n+1$ vertices with nonnegative real weights $w$ (zero for absent
arcs), let $A$ be $w$ minus the diagonal of its outgoing totals. A maximizing probability
row $x$ is optimal exactly when $x^T A=0$. Equivalently, it is fixed under right multiplication
by $\exp(tA)$ for every real $t$; for $t\ge0$ these matrices are the continuous-time Markov
transitions with off-diagonal rates $w_{ij}$. This is stationarity, not detailed balance.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.17, p. 53, asks for an equalizing row; the supplied minimax argument is in
Appendix D, p. 350. The all-row characterization and its transition-matrix formulation
are derived here, using the library's stationarity theorem for the latter. -/
theorem optimal_row_iff_stationary (w : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (x : StdSimplex ℝ (Fin (n + 1))) :
    (IsMaximinStrategy (payoff w) x ↔ x.weights ᵥ* payoff w = 0) ∧
    (IsMaximinStrategy (payoff w) x ↔
      ∀ t : ℝ, x.weights ᵥ* ctmcTransition (payoff w) t = x.weights) := by
  have hv := (value_and_equalizer w hw).1
  have h : IsMaximinStrategy (payoff w) x ↔ x.weights ᵥ* payoff w = 0 := by
    rw [isMaximinStrategy_iff (Nat.zero_lt_succ n) (Nat.zero_lt_succ n), hv]
    constructor
    · intro nn; funext j
      exact (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).1 (sums_zero w x.weights) j (mem_univ _)
    · intro eq; simp [eq]
  exact ⟨h, h.trans (vecMul_eq_zero_iff_forall_vecMul_ctmcTransition ..)⟩

/-- **Optimal columns in graph matching pennies.**
Take a finite directed graph on $n+1$ vertices with nonnegative real arc weights $w$ (absent
arcs have weight zero), and let $A$ subtract the outgoing totals from the diagonal of $w$.
A minimizing probability column $y$ is optimal exactly when, at every vertex $i$, the weighted
sum $\sum_j w_{ij}(y_j-y_i)$ is nonpositive. With zero outgoing weight the condition is
vacuous. The row player maximizes the expected payoff in the zero-sum matrix game $A$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.17, p. 53, specifies the payoff. The solution in Appendix D, p. 350, tests a
least-weight vertex against a column law. The criterion for all optimal columns is derived here. -/
theorem optimal_column_iff (w : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (y : StdSimplex ℝ (Fin (n + 1))) : IsMinimaxStrategy (payoff w) y ↔
      ∀ i, ∑ j, w i j * (y.weights j - y.weights i) ≤ 0 := by
  rw [isMinimaxStrategy_iff (Nat.zero_lt_succ n) (Nat.zero_lt_succ n), (value_and_equalizer w hw).1]
  simp only [drift]

private theorem positive_tail {w : Matrix (Vtx n) (Vtx n) ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {u : Vtx n → ℝ} (nn : ∀ i, 0 ≤ u i) (stat : u ᵥ* payoff w = 0) {i j : Vtx n}
    (hi : 0 < u i) (arc : 0 < w i j) : 0 < u j := by
  by_contra! hn
  have hz := le_antisymm hn (nn j)
  have eq := congrFun stat j
  rw [balance, hz, zero_mul, sub_zero] at eq
  have le := single_le_sum (s := Finset.univ) (f := fun k => u k * w k j)
    (fun k _ => mul_nonneg (nn k) (hw k j)) (mem_univ i)
  exact (mul_pos hi arc).not_ge (le.trans_eq eq)

private theorem spread {w : Matrix (Vtx n) (Vtx n) ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {u : Vtx n → ℝ} (nn : ∀ i, 0 ≤ u i) (stat : u ᵥ* payoff w = 0) {i j : Vtx n}
    (hi : 0 < u i) (path : Relation.ReflTransGen (fun a b => 0 < w a b) i j) : 0 < u j := by
  induction path with
  | refl => exact hi
  | tail _ arc ih => exact positive_tail hw nn stat ih arc

private theorem rate {w : Matrix (Vtx n) (Vtx n) ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    IsRateMatrix (payoff w) where
  nonneg_of_ne := fun {i j} h => by simpa [payoff, diagonal_apply_ne _ h] using hw i j
  sum_row i := by simp [payoff, diagonal_apply, sum_sub_distrib]

-- Stationarity balances total flow across each cut. Apply it to a forward-closed set.
private theorem no_entry {w : Matrix (Vtx n) (Vtx n) ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {x : StdSimplex ℝ (Vtx n)} (stat : x.weights ᵥ* payoff w = 0)
    (s : Finset (Vtx n)) (closed : ∀ k ∈ s, ∀ l, 0 < w k l → l ∈ s)
    {a b : Vtx n} (ha : a ∉ s) (hb : b ∈ s) (pos : 0 < x.weights a) : ¬ 0 < w a b := by
  classical
  let mass k := ∑ l ∈ s, payoff w k l
  have out k (hk : k ∉ s) l (hl : l ∈ s) : payoff w k l = w k l := by
    have ne : k ≠ l := fun e => hk (e ▸ hl)
    simp [payoff, diagonal_apply_ne _ ne]
  have nn k : 0 ≤ mass k := by
    by_cases hk : k ∈ s
    · apply le_of_eq; symm
      calc mass k = ∑ l, payoff w k l := by
             apply sum_subset (subset_univ _)
             intro l _ hl
             have ne : k ≠ l := fun e => hl (e ▸ hk)
             have z := (not_lt.mp (fun h => hl (closed k hk l h))).antisymm (hw k l)
             simp [payoff, diagonal_apply_ne _ ne, z]
           _ = 0 := (rate hw).sum_row k
    · exact sum_nonneg fun l hl => (hw k l).trans_eq (out k hk l hl).symm
  have total : ∑ k, x.weights k * mass k = 0 := calc
    _ = ∑ l ∈ s, (x.weights ᵥ* payoff w) l := by
      simp only [mass, mul_sum, vecMul, dotProduct]; rw [sum_comm]
    _ = 0 := by simp [stat]
  intro hab
  have inc := single_le_sum (s := s) (f := fun l => payoff w a l)
    (fun l hl => (hw a l).trans_eq (out a ha l hl).symm) hb
  have hm : 0 < mass a := hab.trans_le ((out a ha b hb).symm.le.trans inc)
  exact (mul_pos pos hm).ne' ((sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg
    (x.weights_nonneg k) (nn k))).1 total a (mem_univ _))

/-- **Optimal rows put mass only in closed communicating classes.**
In the zero-sum vertex game on $n+1$ vertices with nonnegative real weights $w$, the row
maximizes the payoff given by $w$ minus the diagonal of its outgoing totals. Let $x$ be any
optimal probability row, and let $i$ have positive mass in $x$. For every vertex $j$
reachable from $i$ along positive-weight directed arcs, $x_j$ is positive and $j$ has a
positive-arc path back to $i$. Reachability includes the length-zero path. In particular
no positive arc leaves the communicating class of $i$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.17, p. 53, asks for a left null probability row, constructed via minimax in
Appendix D, p. 350. The support and return-path assertion for every optimal row is proved here. -/
theorem optimal_row_support (w : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (x : StdSimplex ℝ (Fin (n + 1))) (hx : IsMaximinStrategy (payoff w) x) {i j : Fin (n + 1)}
    (hi : 0 < x.weights i) (path : Relation.ReflTransGen (fun a b => 0 < w a b) i j) :
    0 < x.weights j ∧ Relation.ReflTransGen (fun a b => 0 < w a b) j i := by
  classical
  have stat := (optimal_row_iff_stationary w hw x).1.mp hx
  induction path with
  | refl => exact ⟨hi, .refl⟩
  | @tail a b _ arc ih =>
    refine ⟨positive_tail hw x.weights_nonneg stat ih.1 arc, Relation.ReflTransGen.trans ?_ ih.2⟩
    by_contra no
    let s := Finset.univ.filter (Relation.ReflTransGen (fun v u => 0 < w v u) b)
    have mem k : k ∈ s ↔ Relation.ReflTransGen (fun v u => 0 < w v u) b k := by simp [s]
    exact no_entry hw stat s (fun k hk l h => (mem l).2 ((mem k).1 hk |>.tail h))
      (fun ha => no ((mem a).1 ha)) ((mem b).2 .refl) ih.1 arc

/-- **Strong connectivity makes both optimal vertex laws unique.**
Let $w$ be a nonnegative real weight matrix on $n+1$ vertices. Assume every vertex reaches
every other along directed edges of strictly positive weight; paths of length zero are allowed.
The players independently randomize over vertices, with row payoff $A$ obtained by subtracting
outgoing totals from the diagonal of $w$. There is a unique optimal maximizing row law and a
unique optimal minimizing column law. Every coordinate of the optimal row is positive and all
coordinates of the optimal column are $1/(n+1)$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.17, p. 53, asks for the value and one equalizer. Its Appendix D solution, p. 350,
uses the uniform column. Uniqueness on both sides and full row support under strong
connectivity are derived here. -/
theorem unique_of_strongly_connected (w : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (conn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) :
    (∃! x, IsMaximinStrategy (payoff w) x) ∧ (∃! y, IsMinimaxStrategy (payoff w) y) ∧
    (∀ x : StdSimplex ℝ (Fin (n + 1)), IsMaximinStrategy (payoff w) x → ∀ i, 0 < x.weights i) ∧
    (∀ y : StdSimplex ℝ (Fin (n + 1)), IsMinimaxStrategy (payoff w) y →
      ∀ i, y.weights i = ((n : ℝ) + 1)⁻¹) := by
  obtain ⟨_, ⟨x, hx, stat⟩, ⟨y, hy, unif⟩⟩ := value_and_equalizer w hw
  have pos (z : StdSimplex ℝ (Vtx n)) (hz : IsMaximinStrategy (payoff w) z) (i : Vtx n) :
      0 < z.weights i := by
    obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := z.weights)
      (by rw [z.total_of_fintype]; exact one_ne_zero)
    exact spread hw z.weights_nonneg ((optimal_row_iff_stationary w hw z).1.mp hz)
      (lt_of_le_of_ne (z.weights_nonneg k) hk.symm) (conn k i)
  have flat (z : StdSimplex ℝ (Vtx n)) (hz : IsMinimaxStrategy (payoff w) z) : z = y := by
    obtain ⟨k, _, least⟩ := Finset.exists_min_image Finset.univ z.weights univ_nonempty
    have constant (j : Vtx n) : z.weights j = z.weights k := by
      induction conn k j with
      | refl => rfl
      | @tail a b _ arc ih =>
        have nn l : 0 ≤ w a l * (z.weights l - z.weights a) :=
          mul_nonneg (hw ..) (sub_nonneg.mpr (ih ▸ least l (mem_univ _)))
        have le := (optimal_column_iff w hw z).1 hz a
        have term := single_le_sum (s := Finset.univ) (fun l _ => nn l) (mem_univ b)
        have diff := le_of_not_gt (fun h => (mul_pos arc (sub_pos.mpr h)).not_ge (term.trans le))
        exact (diff.trans_eq ih).antisymm (least b (mem_univ _))
    have sum := z.total_of_fintype
    simp [constant] at sum
    apply StdSimplex.ext; ext j
    rw [constant, unif]; field_simp; linarith
  refine ⟨⟨x, hx, ?_⟩, ⟨y, hy, flat⟩, pos, fun z hz => flat z hz ▸ unif⟩
  intro z hz
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j => z.weights j / x.weights j)
    univ_nonempty
  let c := z.weights i / x.weights i
  let u := fun j => z.weights j - c * x.weights j
  have nn j : 0 ≤ u j := sub_nonneg.mpr ((le_div_iff₀ (pos x hx j)).1 (hi j (mem_univ _)))
  have ui : u i = 0 := by simp [u, c, div_mul_cancel₀ _ (pos x hx i).ne']
  have us : u ᵥ* payoff w = 0 := by
    change ((z.weights : Vtx n → ℝ) - c • (x.weights : Vtx n → ℝ)) ᵥ* payoff w = 0
    rw [sub_vecMul, smul_vecMul, stat, (optimal_row_iff_stationary w hw z).1.mp hz]; simp
  have eq (j) : z.weights j = c * x.weights j := by
    have h : u j ≤ 0 := le_of_not_gt fun h => (spread hw nn us h (conn j i)).ne' ui
    exact sub_eq_zero.mp (le_antisymm h (nn j))
  have norm := z.total_of_fintype
  simp only [eq, ← mul_sum, x.total_of_fintype, mul_one] at norm
  apply StdSimplex.ext; ext j
  simpa [norm] using eq j

end MathlibExt.GameTheory.GraphMatchingPennies
