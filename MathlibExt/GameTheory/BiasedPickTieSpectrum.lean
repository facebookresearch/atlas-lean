/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Biases at which two random-turn first picks tie -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BiasedPickTieSpectrum

open Finset Polynomial

/-- **Independent-completion polynomial.** On a finite residual board $B$ of size $n$,
each subset $S$ receives its probability weight $p^{|S|}(1-p)^{n-|S|}$. For a real
payoff table $f$ the weighted sum is a polynomial in the bias. The exponent difference is
ordinary subtraction since only subsets of $B$ occur. At probabilities zero and one the
usual convention for a zeroth power is one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 9.2.1 and its extension, pp. 173–174,
identify biased random-turn value with independent completion. This polynomial is defined here. -/
def completion {I : Type*} (B : Finset I) (f : Finset I → ℝ) : ℝ[X] :=
  ∑ S ∈ B.powerset, C (f S) * X ^ S.card * (1 - X) ^ (B.card - S.card)

/-- **Tie bound for two first choices.** Besides two candidate picks let $B$ be the finite
residual board. Tables $f,g$ specify the terminal rewards when just the first or just the
second pick belongs to player one; $h$ is the reward when both do. Subsets of $B$ are
completed independently at bias $p$. After one pick is forced the other belongs to player
one with probability $p$. The two continuation values therefore agree at every interior root
of the difference of the two single-pick completion polynomials, and only there. If the
polynomials differ, every finite set of distinct interior tie biases has size at most $|B|$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 9.2.1 and the biased extension on
pp. 173–174 give independent residual payoffs. The forced-pick tie bound is proved here. -/
theorem tie_bound {I : Type*} (B : Finset I) (f g h : Finset I → ℝ) :
    let P := completion B f - completion B g
    let v := fun (a : Finset I → ℝ) (p : ℝ) =>
      p * (completion B h).eval p + (1 - p) * (completion B a).eval p
    (∀ p : ℝ, v f p - v g p = (1 - p) * P.eval p) ∧ (P ≠ 0 → ∀ T : Finset ℝ,
      (∀ p ∈ T, p ∈ Set.Ioo (0 : ℝ) 1 ∧ v f p=v g p) → T.card ≤ B.card) := by
  classical
  intro P v
  have deg (a : Finset I → ℝ) : (completion B a).natDegree ≤ B.card := by
    apply natDegree_sum_le_of_forall_le; intro S hS; have sub := card_le_card (mem_powerset.mp hS)
    have one : (1 - (X : ℝ[X])).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
    have b := natDegree_pow_le (p := 1 - (X : ℝ[X])) (n := B.card - S.card)
    have small : ((1 - (X : ℝ[X])) ^ (B.card - S.card)).natDegree ≤ B.card - S.card :=
      b.trans (by simpa using Nat.mul_le_mul_left (B.card - S.card) one)
    have l := natDegree_mul_le (p := C (a S)) (q := (X : ℝ[X]) ^ S.card)
    simp only [natDegree_C, natDegree_X_pow, zero_add] at l
    exact natDegree_mul_le.trans (by omega)
  have bound : P.natDegree ≤ B.card := (natDegree_sub_le ..).trans (max_le (deg f) (deg g))
  have id (p : ℝ) : v f p - v g p=(1 - p) * P.eval p := by dsimp [v, P]; rw [eval_sub]; ring
  refine ⟨id, ?_⟩; intro ne T all
  have incl : T ⊆ P.roots.toFinset := by
    intro p hp; obtain ⟨inside, tie⟩ := all p hp
    have z := id p; rw [tie, sub_self, eq_comm, mul_eq_zero] at z
    apply Multiset.mem_toFinset.mpr
    exact ((mem_roots ne).2 (z.resolve_left (sub_ne_zero.mpr inside.2.ne')))
  exact (card_le_card incl).trans (P.roots.toFinset_card_le.trans ((card_roots' P).trans bound))

/-- **Every prescribed interior tie spectrum is attainable.** For each residual item $i$
choose a real number $r_i$. There is a terminal table whose expected payoff under independent
completion is $\prod_i(p-r_i)$. Compared to a zero single-pick table and zero common table,
the corresponding two moves tie at an interior bias precisely when that bias equals one of
the $r_i$. Thus distinct prescribed interior roots attain the bound, including the empty
board with no interior ties. The construction permits signed terminal rewards.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 9.2.1, p. 173, and its extension,
pp. 173–174, give the random-turn expectation. The realization theorem is proved here. -/
theorem realize {I : Type*} (B : Finset I) (r : I → ℝ) :
    ∃ f : Finset I → ℝ, (∀ p, (completion B f).eval p = ∏ i ∈ B, (p - r i)) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, (1 - p) * (completion B f).eval p=0 ↔ ∃ i ∈ B, p=r i := by
  classical
  let f := fun S : Finset I => (∏ i ∈ S, (1 - r i)) * (∏ i ∈ B \ S, (-r i))
  have id (p : ℝ) : (completion B f).eval p = ∏ i ∈ B, (p - r i) := by
    unfold completion; rw [eval_finsetSum]
    have term (i : I) : p - r i = p * (1 - r i) + (1 - p) * (-r i) := by ring
    conv_rhs => arg 2; intro i; rw [term i]
    rw [prod_add]; apply sum_congr rfl; intro S hS
    rw [prod_mul_distrib, prod_mul_distrib]
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C,
      eval_one, prod_const, card_sdiff_of_subset (mem_powerset.mp hS)]; dsimp [f]; ring
  refine ⟨f, id, ?_⟩; intro p inside
  rw [id, mul_eq_zero]; simp [sub_ne_zero.mpr inside.2.ne', Finset.prod_eq_zero_iff, sub_eq_zero]

end MathlibExt.GameTheory.BiasedPickTieSpectrum
