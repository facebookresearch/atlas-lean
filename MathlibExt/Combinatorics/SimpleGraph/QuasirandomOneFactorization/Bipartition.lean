/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Probability.FiniteRandomSubsets
import MathlibExt.Probability.Combinatorics.RandomSubset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Balanced bipartitions with small degree discrepancy

A variant of Lemma 3.2 of S. Shan, *Chromatic index of dense quasirandom graphs*, J. Combin.
Theory Ser. B 157 (2022), 429–450: the vertex set of a graph with an even number $N$ of vertices
splits into two halves $A$ and $B$ such that every vertex has almost as many neighbours in $A$
as in $B$.

Shan bounds the discrepancy by $n^{2/3} - 1$ for $N = 2n$ and also prescribes that given pairs of
vertices be split; here the discrepancy is below $\theta N$ for a fixed $\theta > 0$, which holds
once $\theta^4 N > 128$, and no pairs are prescribed. This is the form used for graphs.

The proof pairs up the vertices and puts one vertex of each pair into $A$, independently and
uniformly at random. For a vertex $v$, the discrepancy $d_A(v) - d_B(v)$ is
$(2 X_1 - |P_1|) - (2 X_2 - |P_2|)$, where $P_1$ ($P_2$) is the set of pairs whose first (second)
vertex only is a neighbour of $v$ and $X_1$ ($X_2$) counts those pairs whose first vertex goes to
$A$. Hoeffding's inequality (`measureReal_abs_card_filter_sub_ge_le`) and a union bound over the
$2N$ counts give a good choice.

## Main results

* `exists_balanced_bipartition`: if $N = |V|$ is even and $\theta^4 N > 128$, there is $A$ with
  $2|A| = N$ and $|d_A(v) - d_{V \setminus A}(v)| < \theta N$ for every vertex $v$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.QuasirandomOneFactorization

open Finset MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.Combinatorics.RandomSubset MathlibExt.Probability.FiniteRandomSubsets
open scoped unitInterval

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Balanced bipartition with small degree discrepancy.** Let $G$ be a simple graph on a finite
vertex set $V$ of even size $N$, and let $\theta > 0$ be a real number with $\theta^4 N > 128$.
Then there is a set $A \subseteq V$ with $2|A| = N$ such that every vertex $v$ satisfies
$\bigl|\,|N(v) \cap A| - |N(v) \setminus A|\,\bigr| < \theta N$, where $N(v)$ is the set of
neighbours of $v$ in $G$.

This is a variant of Shan's Lemma 3.2: Shan bounds the discrepancy by $n^{2/3} - 1$ for $N = 2n$
and also prescribes pairs of vertices to be split.

Source: S. Shan, *Chromatic index of dense quasirandom graphs*, J. Combin. Theory Ser. B 157
(2022), 429–450, Lemma 3.2 (variant).
-/
theorem exists_balanced_bipartition (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (hN : Even (Fintype.card V)) {θ : ℝ} (hθ : 0 < θ)
    (hlarge : 128 < θ ^ 4 * Fintype.card V) :
    ∃ A : Finset V, 2 * A.card = Fintype.card V ∧ ∀ v,
      |((univ.filter fun w => G.Adj v w ∧ w ∈ A).card : ℝ) -
        (univ.filter fun w => G.Adj v w ∧ w ∉ A).card| < θ * Fintype.card V := by
  classical
  obtain ⟨m, hm⟩ := hN
  have hNpos : (0 : ℝ) < Fintype.card V := by
    by_contra h
    push Not at h
    have : θ ^ 4 * (Fintype.card V : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hm0 : 0 < m := by
    have : 0 < Fintype.card V := by exact_mod_cast hNpos
    omega
  have hmR : (m : ℝ) = Fintype.card V / 2 := by
    rw [hm]
    push_cast
    ring
  have hcardpair : Fintype.card (Fin m × Bool) = Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]
    ring
  let e : Fin m × Bool ≃ V := Fintype.equivOfCardEq hcardpair
  let p : Fin m → I := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : ∀ j, (p j : ℝ) = 1 / 2 := fun _ => rfl
  let t : ℝ := θ * Fintype.card V / 4
  have ht : 0 ≤ t := by positivity
  let P : V → Bool → Finset (Fin m) := fun v b =>
    univ.filter fun j => G.Adj v (e (j, b)) ∧ ¬ G.Adj v (e (j, !b))
  let Ev : V × Bool → Set (Fin m → Bool) := fun x =>
    {ω | t ≤ |(((P x.1 x.2).filter fun j => ω (id j) = true).card : ℝ) -
      ∑ j ∈ P x.1 x.2, (p (id j) : ℝ)|}
  have hEv : ∀ x, (randomSubsetLaw p).real (Ev x) ≤ 2 * exp (-2 * t ^ 2 / m) := by
    intro x
    refine measureReal_abs_card_filter_sub_ge_le p (P x.1 x.2) id (Set.injOn_id _) ?_
      (by exact_mod_cast hm0) ht
    have := card_le_univ (P x.1 x.2)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  -- the exponent
  have hx : -2 * t ^ 2 / m = -(θ ^ 2 * Fintype.card V / 4) := by
    rw [hmR]
    field_simp
    ring
  have hexp : exp (-(θ ^ 2 * Fintype.card V / 4)) ≤
      1 / ((θ ^ 2 * Fintype.card V / 4) ^ 2 / 2) := by
    have h1 := Real.pow_div_factorial_le_exp (x := θ ^ 2 * Fintype.card V / 4) (by positivity) 2
    rw [Nat.factorial_two] at h1
    push_cast at h1
    rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (exp_pos _), mul_one]
    exact h1
  have hsum : ∑ x ∈ (univ : Finset (V × Bool)), (randomSubsetLaw p).real (Ev x) < 1 := by
    calc ∑ x ∈ (univ : Finset (V × Bool)), (randomSubsetLaw p).real (Ev x)
        ≤ ∑ _x ∈ (univ : Finset (V × Bool)), 2 * exp (-2 * t ^ 2 / m) :=
          sum_le_sum fun x _ => hEv x
      _ = 4 * Fintype.card V * exp (-(θ ^ 2 * Fintype.card V / 4)) := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, hx]
          push_cast
          ring
      _ ≤ 4 * Fintype.card V * (1 / ((θ ^ 2 * Fintype.card V / 4) ^ 2 / 2)) := by
          gcongr
      _ = 128 / (θ ^ 4 * Fintype.card V) := by
          field_simp
          ring
      _ < 1 := by
          rw [div_lt_one (by positivity)]
          exact hlarge
  obtain ⟨ω, hω⟩ := exists_forall_notMem_of_sum_lt_one (μ := randomSubsetLaw p) univ Ev hsum
  let A : Finset V := univ.image fun j => e (j, ω j)
  have hmemA : ∀ j b, e (j, b) ∈ A ↔ ω j = b := by
    intro j b
    simp only [A, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨j', hj'⟩
      have h := e.injective hj'
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      exact h2
    · rintro rfl
      exact ⟨j, rfl⟩
  have hcardA : A.card = m := by
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro j j' h
    simpa using congrArg Prod.fst (e.injective h)
  refine ⟨A, by rw [hcardA, hm]; ring, fun v => ?_⟩
  -- indicator functions
  let X : Fin m → ℝ := fun j => if G.Adj v (e (j, true)) then 1 else 0
  let Y : Fin m → ℝ := fun j => if G.Adj v (e (j, false)) then 1 else 0
  let W : Fin m → ℝ := fun j => if ω j = true then 1 else 0
  have hdA : ((univ.filter fun w => G.Adj v w ∧ w ∈ A).card : ℝ) =
      ∑ j, (X j * W j + Y j * (1 - W j)) := by
    rw [natCast_card_filter, ← e.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    by_cases h1 : G.Adj v (e (j, true)) <;> by_cases h2 : G.Adj v (e (j, false)) <;>
      cases hωj : ω j <;> simp [X, Y, W, hmemA, h1, h2, hωj]
  have hdB : ((univ.filter fun w => G.Adj v w ∧ w ∉ A).card : ℝ) =
      ∑ j, (X j * (1 - W j) + Y j * W j) := by
    rw [natCast_card_filter, ← e.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    by_cases h1 : G.Adj v (e (j, true)) <;> by_cases h2 : G.Adj v (e (j, false)) <;>
      cases hωj : ω j <;> simp [X, Y, W, hmemA, h1, h2, hωj]
  have hc1 : (((P v true).filter fun j => ω (id j) = true).card : ℝ) =
      ∑ j, X j * (1 - Y j) * W j := by
    simp only [P, id, filter_filter]
    rw [natCast_card_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : G.Adj v (e (j, true)) <;> by_cases h2 : G.Adj v (e (j, false)) <;>
      cases hωj : ω j <;> simp [X, Y, W, h1, h2, hωj]
  have hc2 : (((P v false).filter fun j => ω (id j) = true).card : ℝ) =
      ∑ j, Y j * (1 - X j) * W j := by
    simp only [P, id, filter_filter]
    rw [natCast_card_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : G.Adj v (e (j, true)) <;> by_cases h2 : G.Adj v (e (j, false)) <;>
      cases hωj : ω j <;> simp [X, Y, W, h1, h2, hωj]
  have hP1 : ∑ j ∈ P v true, (p (id j) : ℝ) = (∑ j, X j * (1 - Y j)) / 2 := by
    have hcard : ((P v true).card : ℝ) = ∑ j, X j * (1 - Y j) := by
      simp only [P]
      rw [natCast_card_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h1 : G.Adj v (e (j, true)) <;> by_cases h2 : G.Adj v (e (j, false)) <;>
        simp [X, Y, h1, h2]
    simp only [id, hp, sum_const, nsmul_eq_mul]
    rw [hcard]
    ring
  have hP2 : ∑ j ∈ P v false, (p (id j) : ℝ) = (∑ j, Y j * (1 - X j)) / 2 := by
    have hcard : ((P v false).card : ℝ) = ∑ j, Y j * (1 - X j) := by
      simp only [P]
      rw [natCast_card_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h1 : G.Adj v (e (j, true)) <;> by_cases h2 : G.Adj v (e (j, false)) <;>
        simp [X, Y, h1, h2]
    simp only [id, hp, sum_const, nsmul_eq_mul]
    rw [hcard]
    ring
  have hb1 : |(((P v true).filter fun j => ω (id j) = true).card : ℝ) -
      ∑ j ∈ P v true, (p (id j) : ℝ)| < t := by
    have := hω (v, true) (mem_univ _)
    simp only [Ev, Set.mem_ofPred_eq, not_le] at this
    exact this
  have hb2 : |(((P v false).filter fun j => ω (id j) = true).card : ℝ) -
      ∑ j ∈ P v false, (p (id j) : ℝ)| < t := by
    have := hω (v, false) (mem_univ _)
    simp only [Ev, Set.mem_ofPred_eq, not_le] at this
    exact this
  rw [hc1, hP1] at hb1
  rw [hc2, hP2] at hb2
  rw [hdA, hdB]
  have hid : ∑ j, (X j * W j + Y j * (1 - W j)) - ∑ j, (X j * (1 - W j) + Y j * W j) =
      2 * (∑ j, X j * (1 - Y j) * W j - (∑ j, X j * (1 - Y j)) / 2) -
        2 * (∑ j, Y j * (1 - X j) * W j - (∑ j, Y j * (1 - X j)) / 2) := by
    have h1 : ∑ j, (X j * W j + Y j * (1 - W j)) - ∑ j, (X j * (1 - W j) + Y j * W j) =
        ∑ j, (2 * (X j * (1 - Y j) * W j) - X j * (1 - Y j) -
          (2 * (Y j * (1 - X j) * W j) - Y j * (1 - X j))) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h1, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    ring
  rw [hid]
  calc |2 * (∑ j, X j * (1 - Y j) * W j - (∑ j, X j * (1 - Y j)) / 2) -
        2 * (∑ j, Y j * (1 - X j) * W j - (∑ j, Y j * (1 - X j)) / 2)|
      ≤ |2 * (∑ j, X j * (1 - Y j) * W j - (∑ j, X j * (1 - Y j)) / 2)| +
        |2 * (∑ j, Y j * (1 - X j) * W j - (∑ j, Y j * (1 - X j)) / 2)| := abs_sub _ _
    _ = 2 * |∑ j, X j * (1 - Y j) * W j - (∑ j, X j * (1 - Y j)) / 2| +
        2 * |∑ j, Y j * (1 - X j) * W j - (∑ j, Y j * (1 - X j)) / 2| := by
        rw [abs_mul, abs_mul, abs_two]
    _ < 2 * t + 2 * t := by linarith
    _ = θ * Fintype.card V := by ring

end MathlibExt.Combinatorics.QuasirandomOneFactorization
