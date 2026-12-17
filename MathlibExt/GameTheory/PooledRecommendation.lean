/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # The price of pooling recommendations in a known game -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PooledRecommendation

open Finset

/-- **Unnormalized value of an action at a signal.** In a finite normal-form game, a known
mediator draws a recommendation $i$ and an opponent action $j$ with joint masses $z_{ij}$.
The contribution from choosing response $a$ after signal $i$ is $\sum_j z_{ij}u(a,j)$,
without dividing by signal mass. Thus a zero-probability signal ties all responses. The
algebraic definition allows any real weights, though probability masses are intended.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.2.3 and Remark 7.2.4, pp. 143–144,
write obedience using such weighted deviations. The local notation is defined here. -/
def localPay {I J A : Type*} [Fintype J] (z : I → J → ℝ) (u : A → J → ℝ) (i : I) (a : A) :=
  ∑ j, z i j * u a j

/-- **Best payoff when fine signals are pooled.** For finite fine and coarse signal sets and
a finite nonempty response set, map each fine signal to a coarse label. Given any real local
payoff contributions, optimal deterministic response policies exist with either observation.
The fine optimum exceeds the coarse one by the sum, over fine signals, of the gain from that
signal's own best response over its pooled response. This gain is nonnegative term by term.
No strategy or payoff uncertainty is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.2.3 and Remark 7.2.4, pp. 143–144,
compare responses conditional on recommendations. The comparison of two observation partitions
and the exact loss formula are proved here. -/
theorem best_policies {I C A : Type*} [Fintype I] [Finite C] [Finite A] [Nonempty A]
    (g : I → C) (p : I → A → ℝ) :
    let V := fun f : I → A => ∑ i, p i (f i)
    ∃ (fine : I → A) (pool : C → A), (∀ i a, p i a ≤ p i (fine i)) ∧
      IsGreatest (Set.range V) (V fine) ∧
      IsGreatest (Set.range fun f : C → A => V (f ∘ g)) (V (pool ∘ g)) ∧
      V (pool ∘ g) ≤ V fine ∧
      V fine - V (pool ∘ g) = ∑ i, (p i (fine i) - p i (pool (g i))) := by
  classical
  let _ := Fintype.ofFinite C
  let _ := Fintype.ofFinite A
  intro V
  have mx (i : I) : ∃ a, ∀ b, p i b ≤ p i a := by
    obtain ⟨a, _, top⟩ := exists_max_image univ (p i) univ_nonempty
    exact ⟨a, fun b => top b (mem_univ b)⟩
  choose fine top using mx
  obtain ⟨pool, _, best⟩ := exists_max_image univ (fun f : C → A => V (f ∘ g)) univ_nonempty
  have upper (f : I → A) : V f ≤ V fine := sum_le_sum fun i _ => top i (f i)
  exact ⟨fine, pool, top,⟨⟨fine, rfl⟩, fun _ ⟨f, h⟩ => h ▸ upper f⟩,
    ⟨⟨pool, rfl⟩, fun _ ⟨f, h⟩ => h ▸ best f (mem_univ f)⟩, upper _,
    by dsimp [V]; rw [sum_sub_distrib]⟩

/-- **Exactly when a coarse response loses nothing.** With finitely many fine signals and known
joint recommendation and opponent-action probabilities, pooling preserves the optimal payoff if and
only if there is a response for each label that is a best response at every fine signal mapped
there. The criterion also applies to any real unnormalized payoff table $p$, including a row of
zeros for an unused signal. Both policies in the statement attain their respective optima.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 7.2.4, pp. 143–144, gives the local
unnormalized inequalities. The common-best-response criterion for pooling is proved here. -/
theorem no_loss_iff {I C A : Type*} [Fintype I] (g : I → C) (p : I → A → ℝ)
    (fine : I → A) (pool : C → A) (top : ∀ i a, p i a ≤ p i (fine i))
    (best : ∀ f : C → A, (∑ i, p i (f (g i))) ≤ ∑ i, p i (pool (g i))) :
    ((∑ i, p i (fine i)) = ∑ i, p i (pool (g i))) ↔
      ∃ f : C → A, ∀ i a, p i a ≤ p i (f (g i)) := by
  constructor
  · intro tie; refine ⟨pool, ?_⟩; intro i a
    have nn (j : I) : 0 ≤ p j (fine j) - p j (pool (g j)) := sub_nonneg.mpr (top j _)
    have z := single_le_sum (s := univ) (fun j _ => nn j) (mem_univ i)
    rw [sum_sub_distrib, tie, sub_self] at z; linarith [top i a]
  · rintro ⟨f, h⟩; apply le_antisymm _ (sum_le_sum fun i _ => top i _)
    exact (sum_le_sum (s := univ) (fun i _ => h i (fine i))).trans (best f)

end MathlibExt.GameTheory.PooledRecommendation
