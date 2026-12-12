/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PerfectInfoTreeRecall
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Expected payoffs in the singleton-information embedding

The general n-player construction and proofs here are derived from the
pinned Lean definitions and lemmas. The chapter headings give background.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.GameTheory
namespace ExtensiveFormGame

universe u v v' w
variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w}

/-- Recursive evaluation of a pure plan, taking expectations at chance
nodes and selecting the planned action at every decision node.

Derived here as a recursive form of the expected payoff over leaves.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
noncomputable def pureValue (σ : ∀ i, PureStrategy A i) (p : ι) :
    ExtensiveFormGame ι I A → ℝ
  | .terminal v => v p
  | .chance law next => ∑ a, (law a).toReal * pureValue σ p (next a)
  | .decision i h next => pureValue σ p (next (σ i h))

/-- Recursive payoff evaluation equals the strategic form's expected
payoff. In particular a chance draw is averaged, not assigned to a player.

Derived here by splitting the leaf sum by its first branch.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
theorem pureValue_eq_strategicPayoff [∀ i h, Fintype (A i h)] [∀ i h, Nonempty (A i h)]
    (t : ExtensiveFormGame ι I A) (σ : ∀ i, PureStrategy A i) (p : ι) :
    pureValue σ p t = t.toStrategicGame.payoff p σ := by
  classical
  induction t with
  | terminal v =>
    exact (toStrategicGame_payoff_of_payoffLaw (payoffLaw_terminal v σ) p).symm
  | chance law next ih =>
    simp only [pureValue, ih]
    change _ = (chance law next).expectedPayoff ((chance law next).pureDistribution σ) p
    change _ = ∑ l : Σ a, (next a).Leaf,
      ((chance law next).pureDistribution σ l).toReal * (next l.1).leafPayoff l.2 p
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    change (law a).toReal * (∑ l : (next a).Leaf,
      ((next a).pureDistribution σ l).toReal * (next a).leafPayoff l p) = _
    erw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hprob : (chance law next).pureDistribution σ ⟨a, l⟩ =
        law a * (next a).pureDistribution σ l := by
      calc
        _ = (chance law next).reach (fun i h => PMF.pure (σ i h)) ⟨a, l⟩ :=
          behaviorDistribution_apply _ _ _
        _ = law a * (next a).reach (fun i h => PMF.pure (σ i h)) l := rfl
        _ = _ := congrArg (law a * ·) (behaviorDistribution_apply _ _ _).symm
    change _ = ((chance law next).pureDistribution σ ⟨a, l⟩).toReal * (next a).leafPayoff l p
    erw [hprob, ENNReal.toReal_mul, mul_assoc]
  | decision i h next ih =>
    simp only [pureValue, ih]
    change _ = (decision i h next).expectedPayoff ((decision i h next).pureDistribution σ) p
    change _ = ∑ l : Σ a, (next a).Leaf,
      ((decision i h next).pureDistribution σ l).toReal * (next l.1).leafPayoff l.2 p
    have hprob (a : A i h) (l : (next a).Leaf) :
        (decision i h next).pureDistribution σ ⟨a, l⟩ =
          PMF.pure (σ i h) a * (next a).pureDistribution σ l := by
      calc
        _ = (decision i h next).reach (fun j c => PMF.pure (σ j c)) ⟨a, l⟩ :=
          behaviorDistribution_apply _ _ _
        _ = PMF.pure (σ i h) a * (next a).reach (fun j c => PMF.pure (σ j c)) l := rfl
        _ = _ := congrArg (PMF.pure (σ i h) a * ·) (behaviorDistribution_apply _ _ _).symm
    rw [Fintype.sum_sigma, Finset.sum_eq_single (σ i h)]
    · apply Finset.sum_congr rfl
      intro l _
      change _ = ((decision i h next).pureDistribution σ ⟨σ i h, l⟩).toReal *
        (next (σ i h)).leafPayoff l p
      erw [hprob]
      simp [PMF.pure_apply]
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro l _
      change ((decision i h next).pureDistribution σ ⟨a, l⟩).toReal *
        (next a).leafPayoff l p = _
      erw [hprob]
      simp [PMF.pure_apply, ha]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

/-- Relabelling information sets pulls the given plan back without changing
the expected payoff.

Derived here using the recursive evaluator, independently of any recall axiom.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
theorem pureValue_relabel {J : ι → Type v'} {B : ∀ i, J i → Type w} (f : ∀ i, I i → J i)
    (t : ExtensiveFormGame ι I (fun i h => B i (f i h))) (σ : ∀ i, PureStrategy B i) (p : ι) :
    pureValue σ p (t.relabel f) = pureValue (fun i h => σ i (f i h)) p t := by
  induction t with
  | terminal => rfl
  | chance law next ih => simp only [relabel, pureValue, ih]
  | decision i h next ih => exact ih _

end ExtensiveFormGame

namespace PerfectInfoChanceGame

open ExtensiveFormGame
universe u
variable {ι : Type u}

/-- The singleton-information embedding preserves the tree payoff at every
pure profile, with its original expectation over chance moves.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
theorem payoff_toOwnedExtensive (t : PerfectInfoChanceGame ι) (σ : ∀ i, t.Strategy i) (p : ι) :
    t.toOwnedExtensive.toStrategicGame.payoff p (fun i => t.ownedStrategyEquiv i (σ i)) =
      t.strategicForm.payoff p σ := by
  simp only [← pureValue_eq_strategicPayoff]
  induction t with
  | leaf v => rfl
  | chance law child ih =>
    change _ = (chance law child).outcome σ p
    rw [outcome_chance]
    change (∑ a, (law a).toReal * pureValue _ p ((child a).toOwnedExtensive.relabel
      (A' := (chance law child).OwnedAct) (fun _ h => ⟨a, h⟩))) = _
    apply Finset.sum_congr rfl
    intro a _
    have hr := pureValue_relabel (B := (chance law child).OwnedAct) (fun _ h => ⟨a, h⟩)
      (child a).toOwnedExtensive (fun i => (chance law child).ownedStrategyEquiv i (σ i)) p
    exact congrArg (fun v => (law a).toReal * v) (hr.trans (ih a (fun i => σ i a)))
  | node j child ih =>
    let a := (σ j).1 rfl
    change pureValue _ p ((child a).toOwnedExtensive.relabel (A' := (node j child).OwnedAct)
      (fun _ h => .inr ⟨a, h⟩)) = (child a).outcome (fun i => (σ i).2 a) p
    have hr := pureValue_relabel (B := (node j child).OwnedAct) (fun _ h => .inr ⟨a, h⟩)
      (child a).toOwnedExtensive (fun i => (node j child).ownedStrategyEquiv i (σ i)) p
    exact hr.trans (ih a (fun i => (σ i).2 a))

end PerfectInfoChanceGame
end MathlibExt.GameTheory
