/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.TotallyMixedNash
import Mathlib.Tactic.Linarith

/-!
# Block-affine polynomials are realized as expected pure-strategy costs

For finitely many players with finite action sets `A`, take one real variable `X ⟨j, b⟩` per
player–action pair. A polynomial is *affine in each block* when each of its monomials contains at
most one variable of each player `j` (counted with multiplicity). Given, for each player `i` and
action `a`, such a polynomial `g i a` not involving player `i`'s variables, the game whose cost to
`i` at a pure profile `s` is `g i (s i)` evaluated at the vertex of `s` (weight `1` on each
player's action in `s`, `0` elsewhere) has pure-deviation cost polynomials agreeing with the
`g i a` at every vector of real weights whose blocks each sum to `1`.

## Main results

* `eval_costPolynomial_some_eq_of_blockAffine`: the realization, and its consequence: the totally
  mixed Nash equilibria of that game are exactly the positive weight vectors with block sums `1`
  at which each player's polynomials `g i a` all take the same value.

## Implementation notes

The proof is multilinear interpolation. A polynomial `g` affine in each block satisfies
`g(y) = ∑_s g(e_s) ∏_j y_j(s_j)` whenever every block of `y` sums to `1`: for one monomial, each
block contributes either `1` or one of its variables, and the sum over pure profiles is the
product over the players of the per-block sums `∑_b g_j(e_b) y_j(b)`, each of which is `1` or the
variable's weight. The pure-deviation polynomial of `i` and `a` is the interpolation of `g i a` at
the weights with player `i`'s block replaced by the point mass at `a`, where `g i a`, which does
not involve player `i`'s variables, takes the value it takes at the original weights.

## References

* Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research
  28(3) (2003), 424–432; numbering of arXiv:math/0301001 (the version read), §3, Lemma 4 and its
  proof.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MixedNashExistence

open Convexity Finset MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

omit [Fintype ι] [DecidableEq ι] in
-- One block of a monomial of degree at most one in that block: its values at the point masses,
-- weighted by `y`, sum to its value at `y` when the weights `y` sum to `1`.
private theorem sum_prod_pow_single [∀ i, DecidableEq (A i)] (j : ι) (n : A j → ℕ)
    (hn : ∑ b, n b ≤ 1) (y : A j → ℝ) (hy : ∑ b, y b = 1) :
    ∑ b, (∏ b', (if b' = b then (1 : ℝ) else 0) ^ n b') * y b = ∏ b', y b' ^ n b' := by
  rcases Nat.lt_or_ge (∑ b, n b) 1 with h0 | h1
  · have hz : ∀ b, n b = 0 := fun b => by
      have := Finset.single_le_sum (fun b _ => Nat.zero_le (n b)) (mem_univ b)
      omega
    simp [hz, hy]
  · obtain ⟨b₀, -, hb₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ b, n b ≠ 0)
    have hother : ∀ b, b ≠ b₀ → n b = 0 := fun b hb => by
      have := Finset.sum_le_sum_of_subset (f := n) (subset_univ {b, b₀})
      rw [sum_pair hb] at this
      omega
    have hb₀1 : n b₀ = 1 := by
      have := Finset.single_le_sum (fun b _ => Nat.zero_le (n b)) (mem_univ b₀)
      omega
    have hprod : ∀ f : A j → ℝ, ∏ b', f b' ^ n b' = f b₀ := fun f => by
      rw [Finset.prod_eq_single b₀ (fun b _ hb => by rw [hother b hb, pow_zero])
        (fun h => absurd (mem_univ b₀) h), hb₀1, pow_one]
    rw [hprod]
    simp_rw [hprod]
    simp

omit [DecidableEq ι] in
-- A monomial evaluated at a point, as a product over the players of products over their actions.
private theorem eval_monomial_sigma (m : (Σ j, A j) →₀ ℕ) (c : ℝ) (f : (Σ j, A j) → ℝ) :
    eval f (monomial m c) = c * ∏ j, ∏ b, f ⟨j, b⟩ ^ m ⟨j, b⟩ := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]

-- Multilinear interpolation: a polynomial affine in each block takes, at weights whose blocks each
-- sum to `1`, the weighted sum of its values at the vertices.
private theorem eval_eq_sum_vertex [∀ i, DecidableEq (A i)] (g : MvPolynomial (Σ j, A j) ℝ)
    (hg : ∀ m ∈ g.support, ∀ j, ∑ b, m ⟨j, b⟩ ≤ 1) (y : ∀ j, A j → ℝ)
    (hy : ∀ j, ∑ b, y j b = 1) :
    eval (fun v => y v.1 v.2) g =
      ∑ s : (∀ j, A j), eval (fun v => if v.2 = s v.1 then 1 else 0) g * ∏ j, y j (s j) := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => enter [2, s]; rw [g.as_sum]
  simp only [map_sum, sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [eval_monomial_sigma]
  have key : ∀ s : (∀ j, A j),
      g.coeff m * (∏ j, ∏ b, (if b = s j then (1 : ℝ) else 0) ^ m ⟨j, b⟩) * ∏ j, y j (s j) =
        g.coeff m * ∏ j, ((∏ b, (if b = s j then (1 : ℝ) else 0) ^ m ⟨j, b⟩) * y j (s j)) :=
    fun s => by rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp only [key]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun j b => (∏ b', (if b' = b then (1 : ℝ) else 0) ^ m ⟨j, b'⟩) * y j b)]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (sum_prod_pow_single j (fun b => m ⟨j, b⟩) (hg m hm j) (y j) (hy j)).symm

-- The realization at one player and action, for weights whose blocks each sum to `1`.
private theorem eval_costPolynomial_some_eq [∀ i, DecidableEq (A i)]
    (g : ∀ i, A i → MvPolynomial (Σ j, A j) ℝ)
    (haff : ∀ i a, ∀ m ∈ (g i a).support, ∀ j, ∑ b, m ⟨j, b⟩ ≤ 1)
    (hown : ∀ i a, ∀ v ∈ (g i a).vars, v.1 ≠ i) (c : ι → (∀ j, A j) → ℝ)
    (hc : ∀ i s, c i s = eval (fun v => if v.2 = s v.1 then 1 else 0) (g i (s i)))
    (x : ∀ j, A j → ℝ) (hx : ∀ j, ∑ b, x j b = 1) (i : ι) (a : A i) :
    eval (fun v => x v.1 v.2) (costPolynomial c i (some a)) =
      eval (fun v => x v.1 v.2) (g i a) := by
  set x' : ∀ j, A j → ℝ := Function.update x i (fun b => if b = a then 1 else 0) with hx'
  have hx'sum : ∀ j, ∑ b, x' j b = 1 := fun j => by
    by_cases hj : j = i
    · subst hj
      simp [x']
    · simp only [x', Function.update_of_ne hj, hx j]
  -- `g i a` takes the same value at `x'` as at `x`
  have hsame : eval (fun v => x' v.1 v.2) (g i a) = eval (fun v => x v.1 v.2) (g i a) := by
    refine hom_congr_vars (by ext; simp) (fun v hv _ => ?_) rfl
    simp only [eval_X, x', Function.update_of_ne (hown i a v hv)]
  rw [← hsame, eval_eq_sum_vertex (g i a) (haff i a) x' hx'sum,
    eval_costPolynomial_some_eq_sum, sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_prod_erase univ (fun j => x' j (s j)) (mem_univ i)]
  have hprod : ∏ j ∈ univ.erase i, x' j (s j) = ∏ j ∈ univ.erase i, x j (s j) :=
    prod_congr rfl fun j hj => by simp only [x', Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hprod]
  simp only [x', Function.update_self]
  by_cases hs : s i = a
  · simp only [hs, ↓reduceIte, hc]
    ring
  · simp only [hs, ↓reduceIte]
    ring

/-- **Block-affine polynomials are realized as expected pure-strategy costs.** Let finitely many
players have finite nonempty action sets $S_i$, and take a real variable $x_{j,b}$ for each player
$j$ and action $b \in S_j$. For each player $i$ and action $a \in S_i$ let $g_{i,a}$ be a real
polynomial in these variables that is affine in each block $(x_{j,b})_{b \in S_j}$ (each of its
monomials has total degree at most $1$ in the variables of each player $j$) and does not involve
player $i$'s variables. Let a game have the costs $c_i(s) = g_{i, s_i}(e_s)$ at pure profiles $s$,
where $e_s$ is the vertex with $x_{j,b} = 1$ if $b = s_j$ and $0$ otherwise. Then

1. for every vector $x$ of real weights, possibly negative, whose blocks each sum to $1$, the
   expected cost $\sum_{s : s_i = a} c_i(s) \prod_{j \ne i} x_{j, s_j}$ of the pure action $a$ to
   player $i$ (`costPolynomial`) equals $g_{i,a}(x)$;
2. a vector $x$ is the profile of weights of a totally mixed Nash equilibrium of the game
   (`IsTotallyMixedNash`) exactly when $x_{i,a} > 0$ for all $i$ and $a$, $\sum_a x_{i,a} = 1$ for
   every $i$, and $g_{i,a}(x) = g_{i,b}(x)$ for every player $i$ and all actions $a$, $b$ of $i$.

Source's version: Datta's Lemma 4 is stated for payoffs $u_i$ rather than costs. With
$s_{k0}, s_{k1}, \dots$ the pure strategies of player $k$, $\sigma_k(s_{kj})$ their weights and
$\sigma_{-i}$ the mixed profile of the players other than $i$, it prescribes the coefficients of
the differences $u_i(s_{ij}, \sigma_{-i}) - u_i(s_{i0}, \sigma_{-i})$, written in the weights
$\sigma_k(s_{kj})$, $j \ge 1$, after substituting
$\sigma_k(s_{k0}) = 1 - \sum_{j \ge 1} \sigma_k(s_{kj})$, and sets each player's payoff to $0$ at
her first pure strategy; its proof changes between the two bases of monomials. Here each pure
action's expected cost is prescribed, by the values at the vertices, and the proof, by
multilinear interpolation, is derived here.

Source: Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research
28(3) (2003), 424–432; numbering of arXiv:math/0301001 (the version read), §3, Lemma 4 and its
proof. -/
theorem eval_costPolynomial_some_eq_of_blockAffine [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (g : ∀ i, A i → MvPolynomial (Σ j, A j) ℝ)
    (haff : ∀ i a, ∀ m ∈ (g i a).support, ∀ j, ∑ b, m ⟨j, b⟩ ≤ 1)
    (hown : ∀ i a, ∀ v ∈ (g i a).vars, v.1 ≠ i) (c : ι → (∀ j, A j) → ℝ)
    (hc : ∀ i s, c i s = eval (fun v => if v.2 = s v.1 then 1 else 0) (g i (s i))) :
    (∀ x : ∀ j, A j → ℝ, (∀ j, ∑ b, x j b = 1) → ∀ i (a : A i),
      eval (fun v => x v.1 v.2) (costPolynomial c i (some a)) =
        eval (fun v => x v.1 v.2) (g i a)) ∧
    ∀ x : ∀ j, A j → ℝ,
      (∃ σ : ∀ i, StdSimplex ℝ (A i), (∀ i a, (σ i).weights a = x i a) ∧ IsTotallyMixedNash c σ) ↔
        (∀ i a, 0 < x i a) ∧ (∀ i, ∑ a, x i a = 1) ∧
          ∀ i (a b : A i),
            eval (fun v => x v.1 v.2) (g i a) = eval (fun v => x v.1 v.2) (g i b) := by
  refine ⟨fun x hx i a => eval_costPolynomial_some_eq g haff hown c hc x hx i a, fun x => ?_⟩
  rw [exists_isTotallyMixedNash_iff_costPolynomial_eq]
  constructor
  · rintro ⟨hpos, hsum, heq⟩
    refine ⟨hpos, hsum, fun i a b => ?_⟩
    rw [← eval_costPolynomial_some_eq g haff hown c hc x hsum i a,
      ← eval_costPolynomial_some_eq g haff hown c hc x hsum i b]
    exact heq i a b
  · rintro ⟨hpos, hsum, heq⟩
    refine ⟨hpos, hsum, fun i a b => ?_⟩
    rw [eval_costPolynomial_some_eq g haff hown c hc x hsum i a,
      eval_costPolynomial_some_eq g haff hown c hc x hsum i b]
    exact heq i a b

end MathlibExt.GameTheory.MixedNashExistence
