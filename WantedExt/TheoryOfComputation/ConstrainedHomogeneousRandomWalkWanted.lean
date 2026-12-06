/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Int.Interval
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace ConstrainedHomogeneousRandomWalkWanted

abbrev State (d : ℕ) := Fin d → ℕ

abbrev Increment (d : ℕ) := Fin d → Set.Icc (-1 : ℤ) 1

def faceOf (d : ℕ) (z : State d) : Finset (Fin d) :=
  Finset.univ.filter fun i => 0 < z i

def face (d : ℕ) (Λ : Finset (Fin d)) : Set (State d) :=
  {z | faceOf d z = Λ}

def history (d t : ℕ) (ω : ℕ → State d) : Fin (t + 1) → State d :=
  fun s => ω s

/-- Integer addition keeps forbidden boundary moves outside the state space. -/
def nextStates (d : ℕ) (z : State d) (δ : Increment d) : Set (State d) :=
  {y | ∀ i, (y i : ℤ) = (z i : ℤ) + (δ i : ℤ)}

abbrev WalkPredicate (d : ℕ) :=
  (Finset (Fin d) → Increment d → ℚ) → Measure (ℕ → State d) → Prop

/-- **Constrained homogeneous random walks in the nonnegative orthant**:
the pair of predicates classifying walks and their deterministic refinement,
with their meanings specified by the two equivalences below. The first
predicate holds exactly for rational, nonnegative transition data normalized
on every face, satisfying the boundary rule, and a probability law whose
conditional next-state distribution given the entire finite history uses
that data on the current face. The second holds exactly for such walks whose
probabilities on every face are zero or one. All natural dimensions,
including zero, are allowed; the initial distribution is unrestricted.
Conditional transitions are specified almost everywhere under the history
law, so histories of probability zero impose no additional condition.

Sources: David Gamarnik, "On the Undecidability of Computing Stationary
Distributions and Large Deviation Rates for Constrained Random Walks",
*Mathematics of Operations Research* 32(2) (2007), 257–265,
doi:10.1287/moor.1060.0247, arXiv:math/0204268v1, Section 3;
Bjorn Poonen, "Undecidable problems: a sampler", in *Interpreting Gödel:
Critical Essays* (2014), 211–241, doi:10.1017/CBO9780511756306.015,
arXiv:1204.0299v2, Section 11. -/
def_wanted constrained_homogeneous_random_walk_wanted (d : ℕ) :
  { predicates : WalkPredicate d × WalkPredicate d //
    ∀ (p : Finset (Fin d) → Increment d → ℚ) (law : Measure (ℕ → State d)),
      (predicates.1 p law ↔
        (∀ Λ δ, 0 ≤ p Λ δ) ∧
        (∀ Λ, ∑ δ : Increment d, p Λ δ = 1) ∧
        (∀ Λ δ, (∃ i, i ∉ Λ ∧ (δ i : ℤ) = -1) → p Λ δ = 0) ∧
        (∃ probability_law : IsProbabilityMeasure law,
          letI : IsProbabilityMeasure law := probability_law
          ∀ t : ℕ, ∀ᵐ h ∂law.map (history d t), ∀ δ : Increment d,
            condDistrib (fun ω : ℕ → State d => ω (t + 1)) (history d t) law h
              (nextStates d (h ⟨t, Nat.lt_succ_self t⟩) δ) =
                ENNReal.ofReal (p (faceOf d (h ⟨t, Nat.lt_succ_self t⟩)) δ : ℝ))) ∧
      (predicates.2 p law ↔
        predicates.1 p law ∧ ∀ Λ δ, p Λ δ = 0 ∨ p Λ δ = 1) }

end ConstrainedHomogeneousRandomWalkWanted
