/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.MachineLearning.PACLearning.VersionSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

/-!
# Dual Helly number of a concept class

O. Bousquet, S. Hanneke, S. Moran and N. Zhivotovskiy,
*Proper Learning, Helly Number, and an Optimal SVM Bound*, COLT 2020,
arXiv:2005.11818, Definitions 2 and 3, Lemma 5 and Examples 1 and 3.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

/-- The version space for a set of labelled examples, including infinite samples. -/
def setVersionSpace {X : Type*} (H : ConceptClass X Bool) (S : Set (X × Bool)) :
    ConceptClass X Bool :=
  {h ∈ H | ∀ p ∈ S, h p.1 = p.2}

/-- The least finite bound on the size of an inconsistent subset of every inconsistent
sample, or `⊤` if there is no such bound (Bousquet et al., Definition 3). -/
noncomputable def dualHellyNumber {X : Type*} (H : ConceptClass X Bool) : ℕ∞ :=
  sInf ((fun k : ℕ => (k : ℕ∞)) '' {k | ∀ S : Set (X × Bool),
    setVersionSpace H S = ∅ → ∃ W ⊆ S,
      W.encard ≤ (k : ℕ∞) ∧ setVersionSpace H W = ∅})

/-- An unrealizable sequence for which flipping any one label makes it realizable
(Bousquet et al., Definition 2). -/
def IsHollowStar {X : Type*} {k : ℕ} (H : ConceptClass X Bool)
    (S : LabeledSample X Bool k) : Prop :=
  ¬ Realizable H S ∧ ∀ i : Fin k,
    Realizable H (Function.update S i ((S i).1, !(S i).2))

/-- The supremum of hollow-star sequence lengths, or `⊤` for unbounded lengths
(Bousquet et al., Definition 2). -/
noncomputable def hollowStarNumber {X : Type*} (H : ConceptClass X Bool) : ℕ∞ :=
  sSup ((fun k : ℕ => (k : ℕ∞)) ''
    {k | ∃ S : LabeledSample X Bool k, IsHollowStar H S})

/-- Every inconsistent sample has a finite inconsistent subset. This is the
combinatorial closedness condition of Bousquet et al., Lemma 5. -/
def IsHellyClosed {X : Type*} (H : ConceptClass X Bool) : Prop :=
  ∀ S : Set (X × Bool), setVersionSpace H S = ∅ →
    ∃ W ⊆ S, W.Finite ∧ setVersionSpace H W = ∅

/-- Affine halfspaces with closed positive side, as in Bousquet et al., Example 1
and its footnote: a boundary point has label `true`. All linear functionals,
including the zero functional, and all real thresholds are allowed. -/
noncomputable def halfspaces (n : ℕ) : ConceptClass (EuclideanSpace ℝ (Fin n)) Bool := by
  classical
  exact {h | ∃ (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (v : ℝ),
    h = fun x => decide (v ≤ L x)}

/-- The hollow star number is at most the dual Helly number. They are equal if the
dual Helly number is finite or if the class is closed: every inconsistent sample,
finite or infinite, has a finite inconsistent subset.

For the singleton class on `ℕ`, the hollow star number is `2` and the dual Helly
number is infinite. Affine halfspaces in `ℝⁿ`, with closed positive side and with
the zero functional allowed, have hollow star number `n + 2`, including `n = 0`.

Source: O. Bousquet, S. Hanneke, S. Moran and N. Zhivotovskiy,
*Proper Learning, Helly Number, and an Optimal SVM Bound*, COLT 2020,
arXiv:2005.11818, Definitions 2 and 3, Lemma 5 and Examples 1 and 3. -/
theorem_wanted hollowStarNumber_le_dualHellyNumber {X : Type*} (H : ConceptClass X Bool) :
    hollowStarNumber H ≤ dualHellyNumber H ∧
      ((dualHellyNumber H < ⊤ ∨ IsHellyClosed H) →
        hollowStarNumber H = dualHellyNumber H) ∧
      (let Hs : ConceptClass ℕ Bool := Set.range (fun t x => decide (x = t))
       hollowStarNumber Hs = 2 ∧ dualHellyNumber Hs = ⊤) ∧
      ∀ n : ℕ, hollowStarNumber (halfspaces n) = n + 2

end Cslib.MachineLearning.PACLearning

end
