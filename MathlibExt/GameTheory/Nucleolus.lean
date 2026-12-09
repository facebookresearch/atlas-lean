/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValue
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.List.Lex

/-!
# The nucleolus and prenucleolus of a transferable-utility game

Coalition excess is worth minus total payoff. The profile compares the excesses of all
proper nonempty coalitions in decreasing order, retaining ties with multiplicity. The
prenucleolus minimizes this profile over efficient payoffs; the nucleolus also imposes
individual rationality. The definitions make no claim of existence or uniqueness.

## References

- D. Schmeidler, *The Nucleolus of a Characteristic Function Game*, SIAM Journal on Applied
  Mathematics 17 (1969), 1163–1170.
- E. Kohlberg, *On the Nucleolus of a Characteristic Function Game*, SIAM Journal on Applied
  Mathematics 20 (1971), 62–66.
- Z. Dornai and M. Pintér, *TU-games with utilities: the prenucleolus and its characterization
  set*, International Journal of Game Theory, Section 2, pp. 1008–1009,
  [DOI:10.1007/s00182-024-00905-3](https://doi.org/10.1007/s00182-024-00905-3).
  Use the definitions there with all coalitions feasible.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Nucleolus

open ShapleyValue
open scoped BigOperators

variable {Player : Type*}

/-- The excess of a coalition `S` is its worth minus the total payoff to its members. -/
def excess (v : CoopGame Player) (x : Player → ℝ) (S : Finset Player) : ℝ :=
  v.charFun (S : Set Player) - ∑ i ∈ S, x i

/-- The set of efficient payoff vectors: the sum of all payoffs is the grand coalition's worth. -/
def preimputations [Fintype Player] (v : CoopGame Player) : Set (Player → ℝ) :=
  {x | ∑ i, x i = v.charFun Set.univ}

/-- The efficient payoffs that give each player at least the worth of their singleton coalition. -/
def imputations [Fintype Player] (v : CoopGame Player) : Set (Player → ℝ) :=
  {x | x ∈ preimputations v ∧ ∀ i, v.charFun {i} ≤ x i}

/-- Every imputation is efficient. -/
theorem imputations_subset_preimputations [Fintype Player] (v : CoopGame Player) :
    imputations v ⊆ preimputations v := fun _ h => h.1

section FinitePlayers

variable [Fintype Player] [DecidableEq Player]

/-- All coalitions other than the empty and grand coalitions. -/
def properCoalitions : Finset (Finset Player) :=
  ((Finset.univ : Finset Player).powerset).filter fun S => S.Nonempty ∧ S ≠ Finset.univ

/-- A coalition appears in `properCoalitions` exactly when it is proper and nonempty. -/
theorem mem_properCoalitions (S : Finset Player) :
    S ∈ properCoalitions ↔ S.Nonempty ∧ S ≠ Finset.univ := by
  simp [properCoalitions]

/-- The excesses of all proper nonempty coalitions, sorted in nonincreasing order. Each coalition
contributes one entry even when several coalitions have the same excess. -/
noncomputable def excessProfile (v : CoopGame Player) (x : Player → ℝ) : List ℝ :=
  (properCoalitions.val.map (excess v x)).sort (· ≥ ·)

/-- The excess profile lists every excess with its multiplicity. -/
theorem excessProfile_val (v : CoopGame Player) (x : Player → ℝ) :
    (excessProfile v x : Multiset ℝ) = properCoalitions.val.map (excess v x) := by
  simp [excessProfile]

/-- The excess profile is nonincreasing. -/
theorem excessProfile_pairwise (v : CoopGame Player) (x : Player → ℝ) :
    (excessProfile v x).Pairwise (· ≥ ·) := by
  simp [excessProfile]

/-- There is one entry per proper nonempty coalition. -/
theorem length_excessProfile (v : CoopGame Player) (x : Player → ℝ) :
    (excessProfile v x).length = (properCoalitions (Player := Player)).card := by
  simp [excessProfile]

/-- For a finite TU game, the prenucleolus consists of the efficient payoffs whose list of
proper nonempty coalition excesses, sorted in nonincreasing order, is lexicographically no
larger than that of any other efficient payoff. -/
def prenucleolus (v : CoopGame Player) : Set (Player → ℝ) :=
  {x | x ∈ preimputations v ∧ ∀ y ∈ preimputations v,
    excessProfile v x ≤ excessProfile v y}

/-- For a finite TU game, the nucleolus consists of the efficient, individually rational payoffs
whose list of proper nonempty coalition excesses, sorted in nonincreasing order, is
lexicographically no larger than that of any other efficient, individually rational payoff.
Individual rationality requires each payoff to be at least the worth of that player's singleton. -/
def nucleolus (v : CoopGame Player) : Set (Player → ℝ) :=
  {x | x ∈ imputations v ∧ ∀ y ∈ imputations v, excessProfile v x ≤ excessProfile v y}

/-- Each element of the nucleolus is an imputation. -/
theorem nucleolus_subset_imputations (v : CoopGame Player) :
    nucleolus v ⊆ imputations v := fun _ h => h.1

/-- Each element of the prenucleolus is efficient. -/
theorem prenucleolus_subset_preimputations (v : CoopGame Player) :
    prenucleolus v ⊆ preimputations v := fun _ h => h.1

/-- **Strong ε-core.** For a normalized transferable-utility game on a finite player set and
a real number `ε`, the strong `ε`-core is the set of efficient payoff vectors (preimputations)
at which the excess of each proper nonempty coalition is at most `ε`. There is no separate
individual-rationality condition. The slack is uniform and additive, without a coalition-size
factor, and `ε` may be any real number, including a negative one. Normalization is encoded
by `CoopGame.empty`.

Sources: Benedek, Fliege and Nguyen, *Finding and verifying the nucleolus of cooperative
games*, §§1 and 2.1,
[DOI:10.1007/s10107-020-01527-9](https://doi.org/10.1007/s10107-020-01527-9);
Li and Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under Noise*,
Definition 1, [DOI:10.1609/aaai.v29i1.9300](https://doi.org/10.1609/aaai.v29i1.9300). -/
def strongEpsilonCore (v : CoopGame Player) (ε : ℝ) : Set (Player → ℝ) :=
  {x | x ∈ preimputations v ∧ ∀ S ∈ properCoalitions, excess v x S ≤ ε}

end FinitePlayers
end MathlibExt.GameTheory.Nucleolus
