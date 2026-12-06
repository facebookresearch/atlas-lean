/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

namespace Cslib.MatrixMultiplicationGameWanted

/-- Adam chooses a legal matrix after a finite history of completed rounds. -/
def AdamStrategy {M N : ℕ} (A : Set (Matrix (Fin M) (Fin N) ℝ))
    (E : Set (Matrix (Fin N) (Fin M) ℝ)) : Type :=
  List (A × E) → A

/-- Eve sees both the completed rounds and Adam's current legal matrix. -/
def EveStrategy {M N : ℕ} (A : Set (Matrix (Fin M) (Fin N) ℝ))
    (E : Set (Matrix (Fin N) (Fin M) ℝ)) : Type :=
  List (A × E) → A → E

/-- An infinite sequence of legal rounds, with Adam's move before Eve's. -/
def Play {M N : ℕ} (A : Set (Matrix (Fin M) (Fin N) ℝ))
    (E : Set (Matrix (Fin N) (Fin M) ℝ)) : Type :=
  ℕ → A × E

/-- A play follows the two strategies at every round, retaining both matrices
in each completed round rather than only their product. -/
def IsInducedPlay {M N : ℕ} {A : Set (Matrix (Fin M) (Fin N) ℝ)}
    {E : Set (Matrix (Fin N) (Fin M) ℝ)}
    (σ : AdamStrategy A E) (τ : EveStrategy A E) (p : Play A E) : Prop :=
  ∀ i, (p i).1 = σ ((List.range i).map p) ∧
    (p i).2 = τ ((List.range i).map p) (p i).1

/-- The ordered product of the first `k` completed rounds. -/
def roundProduct {M N : ℕ} {A : Set (Matrix (Fin M) (Fin N) ℝ)}
    {E : Set (Matrix (Fin N) (Fin M) ℝ)} (p : Play A E) (k : ℕ) :
    Matrix (Fin M) (Fin M) ℝ :=
  ((List.range k).map fun i => (p i).1.val * (p i).2.val).prod

/-- The entrywise matrix ℓ1 norm: the sum of the absolute values of all entries. -/
noncomputable def matrixOneNorm {M : ℕ} (X : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  ∑ i, ∑ j, |X i j|

/-- The limsup of positive-length product roots for the supplied norm.
Extended reals also represent infinite growth for unbounded move sets. -/
noncomputable def payoffUsingNorm {M N : ℕ} {A : Set (Matrix (Fin M) (Fin N) ℝ)}
    {E : Set (Matrix (Fin N) (Fin M) ℝ)}
    (ν : Matrix (Fin M) (Fin M) ℝ → ℝ) (p : Play A E) : EReal :=
  Filter.limsup (fun k : ℕ =>
    (((ν (roundProduct p (k + 1))) ^ ((1 : ℝ) / (k + 1 : ℕ)) : ℝ) : EReal))
    Filter.atTop

/-- A matrix multiplication game assigns each strategy pair its unique induced
play and the payment from Adam to Eve. The payment is the entrywise ℓ1 norm growth
rate, using the sum of the absolute values of all entries, and agrees with the
growth rate for every real seminorm that vanishes only at zero. -/
def MatrixMultiplicationGame {M N : ℕ} (A : Set (Matrix (Fin M) (Fin N) ℝ))
    (E : Set (Matrix (Fin N) (Fin M) ℝ)) : Type :=
  { outcome : AdamStrategy A E → EveStrategy A E → Play A E × EReal //
    ∀ σ τ,
      IsInducedPlay σ τ (outcome σ τ).1 ∧
      (∀ p, IsInducedPlay σ τ p → p = (outcome σ τ).1) ∧
      (outcome σ τ).2 = payoffUsingNorm matrixOneNorm (outcome σ τ).1 ∧
      ∀ ν : Seminorm ℝ (Matrix (Fin M) (Fin M) ℝ),
        (∀ X, ν X = 0 → X = 0) →
        payoffUsingNorm ν (outcome σ τ).1 = (outcome σ τ).2 }

/-- Adam ensures an upper bound using one strategy against every Eve strategy. -/
def AdamEnsures {M N : ℕ} {A : Set (Matrix (Fin M) (Fin N) ℝ)}
    {E : Set (Matrix (Fin N) (Fin M) ℝ)}
    (G : MatrixMultiplicationGame A E) (V : EReal) : Prop :=
  ∃ σ₀, ∀ τ, (G.val σ₀ τ).2 ≤ V

/-- Eve ensures a lower bound using one strategy against every Adam strategy. -/
def EveEnsures {M N : ℕ} {A : Set (Matrix (Fin M) (Fin N) ℝ)}
    {E : Set (Matrix (Fin N) (Fin M) ℝ)}
    (G : MatrixMultiplicationGame A E) (V : EReal) : Prop :=
  ∃ τ₀, ∀ σ, V ≤ (G.val σ τ₀).2

/-- Determinacy with value `V` means that both players ensure their respective bounds. -/
def DeterminedWithValue {M N : ℕ} {A : Set (Matrix (Fin M) (Fin N) ℝ)}
    {E : Set (Matrix (Fin N) (Fin M) ℝ)}
    (G : MatrixMultiplicationGame A E) (V : EReal) : Prop :=
  AdamEnsures G V ∧ EveEnsures G V

/-- **Matrix multiplication games.** For fixed sets of real `M × N` and `N × M`
matrices, construct the game in which Adam moves first in every round and Eve
responds after seeing that move. Strategies use complete histories of legal
matrix pairs. Each strategy pair determines a unique infinite play, and Adam
pays Eve the limsup of the entrywise ℓ1 norm roots of its ordered finite products,
where the norm is the sum of the absolute values of all entries; every other
real norm gives the same growth rate. `AdamEnsures`, `EveEnsures`, and
`DeterminedWithValue` express the ensured bounds and determinacy with a value.

The payoff uses extended reals to include unbounded growth; finite
real values are their usual embeddings. Round `k + 1` avoids a zero root
exponent denominator. No boundedness or determinacy is assumed for arbitrary
matrix sets.

Source: E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn, and V. Kozyakin,
"Entropy Games and Matrix Multiplication Games", STACS 2016, Article 11,
doi:10.4230/LIPIcs.STACS.2016.11; arXiv:1506.04885v3, Section 3 for the game
and payoff and the proofs of Lemmas 3 and 4 for determinacy with a value. -/
public def_wanted matrix_multiplication_game_wanted :
  ∀ (M N : ℕ) (A : Set (Matrix (Fin M) (Fin N) ℝ))
    (E : Set (Matrix (Fin N) (Fin M) ℝ)), MatrixMultiplicationGame A E

end Cslib.MatrixMultiplicationGameWanted
