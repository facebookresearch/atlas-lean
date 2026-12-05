/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open scoped BigOperators

namespace WantedExt.Biology.ProteinFamilyPottsWanted

/-- The independent-site probability of a sequence with column frequencies `f`. -/
noncomputable def profileProbability {L q : ℕ} (f : Fin L → Fin q → ℝ)
    (a : Fin L → Fin q) : ℝ :=
  ∏ i, f i (a i)

/-- The profile score, with single-site fields equal to log frequencies. -/
noncomputable def profileScore {L q : ℕ} (f : Fin L → Fin q → ℝ)
    (a : Fin L → Fin q) : ℝ :=
  ∑ i, Real.log (f i (a i))

/-- Symmetric extension of the upper-triangular coupling table; diagonal entries are unused. -/
noncomputable def coupling {L q : ℕ} (J : Fin L → Fin L → Fin q → Fin q → ℝ)
    (i j : Fin L) (x y : Fin q) : ℝ :=
  if i < j then J i j x y else if j < i then J j i y x else 0

/-- The pairwise Potts score, counting each distinct pair of sites once. -/
noncomputable def pottsScore {L q : ℕ} (h : Fin L → Fin q → ℝ)
    (J : Fin L → Fin L → Fin q → Fin q → ℝ) (a : Fin L → Fin q) : ℝ :=
  (∑ i, h i (a i)) +
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), J i j (a i) (a j)

/-- The partition function sums Potts weights over every sequence. -/
noncomputable def partitionFunction {L q : ℕ} (h : Fin L → Fin q → ℝ)
    (J : Fin L → Fin L → Fin q → Fin q → ℝ) : ℝ :=
  ∑ a : Fin L → Fin q, Real.exp (pottsScore h J a)

/-- The normalized exponential probability of a sequence in the Potts model. -/
noncomputable def pottsProbability {L q : ℕ} (h : Fin L → Fin q → ℝ)
    (J : Fin L → Fin L → Fin q → Fin q → ℝ) (a : Fin L → Fin q) : ℝ :=
  Real.exp (pottsScore h J a) / partitionFunction h J

/-- **Protein-family Potts model and context-dependent substitution effects.** For finite
sequences over a nonempty alphabet, positive normalized column frequencies define the profile
model. Its log probability is the sum of log frequencies. Arbitrary real single-site fields
and upper-triangular couplings define a normalized Potts model with positive partition function;
its log probability is its score minus the log partition function. Zero couplings with
log-frequency fields recover the profile probability and score.

Reversing a pair of sites swaps the residue arguments of its coupling. The log-probability
change for a single substitution equals the field change plus the coupling changes over all
other sites. Thus background residues enter through the coupling sum; this does not assert
that every background change alters the effect. The profile effect depends only on the old
and new residue at the substituted site, so it agrees between backgrounds sharing that residue.
Strict positivity of regularized frequencies permits real logarithms; their column sums are
one, and `[NeZero q]` makes the alphabet nonempty. Only distinct-site interactions are counted;
a diagonal interaction can be absorbed into a single-site field. The motivating alphabet has
20 amino acids and a gap, represented by the instance `q = 21`.

Source: M. Figliuzzi, H. Jacquier, A. Schug, O. Tenaillon and M. Weigt,
"Coevolutionary landscape inference and the context-dependence of mutations in beta-lactamase
TEM-1", Molecular Biology and Evolution 33 (2016), 268–280, Eqs. 2–4 and 8–11,
https://doi.org/10.1093/molbev/msv211. -/
public theorem_wanted pottsModel_mutationEffects {L q : ℕ} [NeZero q]
    (f : Fin L → Fin q → ℝ) (hf : ∀ (i : Fin L) (x : Fin q), 0 < f i x)
    (hnorm : ∀ i : Fin L, ∑ x : Fin q, f i x = 1)
    (h : Fin L → Fin q → ℝ) (J : Fin L → Fin L → Fin q → Fin q → ℝ) :
    (∀ a : Fin L → Fin q,
      0 < profileProbability f a ∧
        Real.log (profileProbability f a) = profileScore f a) ∧
    (∑ a : Fin L → Fin q, profileProbability f a) = 1 ∧
    (∀ (i j : Fin L) (x y : Fin q), coupling J j i y x = coupling J i j x y) ∧
    0 < partitionFunction h J ∧
    (∀ a : Fin L → Fin q,
      0 < pottsProbability h J a ∧
        Real.log (pottsProbability h J a) =
          pottsScore h J a - Real.log (partitionFunction h J)) ∧
    (∑ a : Fin L → Fin q, pottsProbability h J a) = 1 ∧
    (∀ a : Fin L → Fin q,
      pottsProbability (fun i x => Real.log (f i x)) (fun _ _ _ _ => 0) a =
        profileProbability f a ∧
      pottsScore (fun i x => Real.log (f i x)) (fun _ _ _ _ => 0) a =
        profileScore f a) ∧
    (∀ (a : Fin L → Fin q) (i : Fin L) (b : Fin q),
      Real.log (pottsProbability h J (Function.update a i b)) -
          Real.log (pottsProbability h J a) =
        h i b - h i (a i) +
          ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
            (coupling J i j b (a j) - coupling J i j (a i) (a j))) ∧
    (∀ (a : Fin L → Fin q) (i : Fin L) (b : Fin q),
      Real.log (profileProbability f (Function.update a i b)) -
          Real.log (profileProbability f a) =
        Real.log (f i b) - Real.log (f i (a i))) ∧
    (∀ (a c : Fin L → Fin q) (i : Fin L) (b : Fin q), a i = c i →
      Real.log (profileProbability f (Function.update a i b)) -
          Real.log (profileProbability f a) =
        Real.log (profileProbability f (Function.update c i b)) -
          Real.log (profileProbability f c))

end WantedExt.Biology.ProteinFamilyPottsWanted
