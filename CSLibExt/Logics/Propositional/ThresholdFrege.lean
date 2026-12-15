/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Notation

/-! # Threshold logic and the TC$^0$-Frege sequent calculus -/

public section

namespace Cslib.Logic.ThresholdFrege

/-- **Threshold formulas.** Atoms are false, true, and variables indexed by natural numbers.
The primitive connectives are negation and thresholds of fan-in at least two. The gate with
index `k` means threshold `k + 1`; `Formula.th` implements the out-of-range abbreviations.

Source: [S. Müller and I. Tzameret, *Short propositional refutations for dense random 3CNF
formulas* (Definition 2.3, arXiv version pp. 10–11)][muller2014short]. -/
inductive Formula : Type where
  | falsum : Formula
  | verum : Formula
  | atom (n : Nat) : Formula
  | neg (a : Formula) : Formula
  | gate (k n : Nat) (inRange : k < n + 2) (args : Fin (n + 2) → Formula) : Formula

/-- The formula $\mathsf{Th}_i$ of a finite list of arguments. Threshold zero is true, an
out-of-range positive threshold is false, and the threshold-one singleton is its argument. -/
def Formula.th : Nat → List Formula → Formula
  | 0, _ => .verum
  | _ + 1, [] => .falsum
  | k + 1, [a] => if k = 0 then a else .falsum
  | k + 1, a :: b :: xs =>
    if h : k < xs.length + 2 then .gate k xs.length h (a :: b :: xs).get else .falsum

/-- Boolean semantics: a threshold holds if at least that many inputs evaluate to true. -/
def Formula.eval (v : Nat → Bool) : Formula → Bool
  | .falsum => false
  | .verum => true
  | .atom n => v n
  | .neg a => !a.eval v
  | .gate k _ _ args => decide (k + 1 ≤ (List.ofFn fun j ↦ (args j).eval v).count true)

/-- The number of true entries in a finite list of formulas. Repetitions count separately. -/
def countTrue (v : Nat → Bool) (xs : List Formula) : Nat :=
  (xs.map (Formula.eval v)).count true

private theorem countTrue_le_length (v : Nat → Bool) (xs : List Formula) :
    countTrue v xs ≤ xs.length := by
  simpa only [countTrue, List.length_map] using
    (show (xs.map (Formula.eval v)).count true ≤ (xs.map (Formula.eval v)).length from
      List.count_le_length)

/-- The evaluation law for thresholds, including zero, singleton and out-of-range thresholds. -/
theorem Formula.eval_th (v : Nat → Bool) (i : Nat) (xs : List Formula) :
    (Formula.th i xs).eval v = decide (i ≤ countTrue v xs) := by
  cases i with
  | zero => simp [Formula.th, Formula.eval]
  | succ k =>
    cases xs with
    | nil => simp [Formula.th, Formula.eval, countTrue]
    | cons a xs =>
      cases xs with
      | nil => cases k <;> cases h : a.eval v <;> simp [Formula.th, Formula.eval, countTrue, h]
      | cons b xs =>
        by_cases h : k < xs.length + 2
        · rw [Formula.th, dite_eq_left h, Formula.eval]
          apply decide_eq_decide.mpr
          rw [List.ofFn_comp', List.ofFn_get, countTrue]
        · have hn : ¬k + 1 ≤ countTrue v (a :: b :: xs) :=
            fun hc ↦ h (Nat.lt_of_succ_le (hc.trans (countTrue_le_length v _)))
          simp [Formula.th, h, Formula.eval, hn]

/-- The maximal nesting depth of connectives in the formula; atoms have depth zero. -/
def Formula.depth : Formula → Nat
  | .falsum | .verum | .atom _ => 0
  | .neg a => a.depth + 1
  | .gate _ _ _ args => (List.ofFn fun j ↦ (args j).depth).foldl max 0 + 1

/-- The maximum depth in a list of formulas, with value zero for the empty list. -/
def maxDepth (xs : List Formula) : Nat := (xs.map Formula.depth).foldl max 0

/-- The number of connective occurrences, not counting atomic formulas. -/
def Formula.size : Formula → Nat
  | .falsum | .verum | .atom _ => 0
  | .neg a => a.size + 1
  | .gate _ _ _ args => (List.ofFn fun j ↦ (args j).size).sum + 1

/-- The sum of the connective counts of a list of formulas. -/
def totalSize (xs : List Formula) : Nat := (xs.map Formula.size).sum

/-- A threshold-logic sequent consists of an antecedent and a succedent. Lists keep formula
occurrences available for the exchange and contraction rules and for the size measure. -/
abbrev Sequent := List Formula × List Formula

/-- The threshold-logic inference rules with their indicated premises. The one-left rule has
one premise per disjunct. The general threshold rules use a positive index and a nonempty tail.

Source: [S. Müller and I. Tzameret, *Short propositional refutations for dense random 3CNF
formulas* (Definition 2.4, arXiv version p. 11)][muller2014short]. -/
inductive Rule : List Sequent → Sequent → Prop where
  | identity (a : Formula) : Rule [] ([a], [a])
  | falseLeft : Rule [] ([.falsum], [])
  | trueRight : Rule [] ([], [.verum])
  | weakenLeft (a : Formula) (Γ Δ : List Formula) : Rule [(Γ, Δ)] (Γ ++ [a], Δ)
  | weakenRight (a : Formula) (Γ Δ : List Formula) : Rule [(Γ, Δ)] (Γ, a :: Δ)
  | exchangeLeft (a b : Formula) (L R Δ : List Formula) :
      Rule [(L ++ a :: b :: R, Δ)] (L ++ b :: a :: R, Δ)
  | exchangeRight (a b : Formula) (Γ L R : List Formula) :
      Rule [(Γ, L ++ a :: b :: R)] (Γ, L ++ b :: a :: R)
  | contractLeft (a : Formula) (Γ Δ : List Formula) :
      Rule [(Γ ++ [a, a], Δ)] (Γ ++ [a], Δ)
  | contractRight (a : Formula) (Γ Δ : List Formula) :
      Rule [(Γ, a :: a :: Δ)] (Γ, a :: Δ)
  | notLeft (a : Formula) (Γ Δ : List Formula) :
      Rule [(Γ, a :: Δ)] (Γ ++ [.neg a], Δ)
  | notRight (a : Formula) (Γ Δ : List Formula) :
      Rule [(Γ ++ [a], Δ)] (Γ, .neg a :: Δ)
  | allLeft (xs Γ Δ : List Formula) (h : 1 < xs.length) :
      Rule [(xs ++ Γ, Δ)] (Formula.th xs.length xs :: Γ, Δ)
  | allRight (xs Γ Δ : List Formula) (h : 1 < xs.length) :
      Rule (xs.map fun a ↦ (Γ, a :: Δ)) (Γ, Formula.th xs.length xs :: Δ)
  | oneLeft (xs Γ Δ : List Formula) (h : 1 < xs.length) :
      Rule (xs.map fun a ↦ (a :: Γ, Δ)) (Formula.th 1 xs :: Γ, Δ)
  | oneRight (xs Γ Δ : List Formula) (h : 1 < xs.length) :
      Rule [(Γ, xs ++ Δ)] (Γ, Formula.th 1 xs :: Δ)
  | thresholdLeft (k : Nat) (a : Formula) (xs Γ Δ : List Formula) (h : xs ≠ []) :
      Rule [(Formula.th (k + 1) xs :: Γ, Δ), (Formula.th k xs :: a :: Γ, Δ)]
        (Formula.th (k + 1) (a :: xs) :: Γ, Δ)
  | thresholdRight (k : Nat) (a : Formula) (xs Γ Δ : List Formula) (h : xs ≠ []) :
      Rule [(Γ, Formula.th (k + 1) xs :: a :: Δ), (Γ, Formula.th k xs :: Δ)]
        (Γ, Formula.th (k + 1) (a :: xs) :: Δ)
  | cut (a : Formula) (Γ Δ : List Formula) : Rule [(Γ, a :: Δ), (Γ ++ [a], Δ)] (Γ, Δ)

/-- A derivation is a finite sequence in which each line follows by a rule from a list of
premises occurring before that line. A rule with no premises supplies an axiom. -/
inductive IsDerivation : List Sequent → Prop where
  | nil : IsDerivation []
  | snoc {earlier premises : List Sequent} {s : Sequent} :
      IsDerivation earlier → (∀ q ∈ premises, q ∈ earlier) → Rule premises s →
      IsDerivation (earlier ++ [s])

/-- **TC$^0$-Frege proof.** A derivation ending in the empty-antecedent sequent with the given
formula alone in the succedent.

Source: [S. Müller and I. Tzameret, *Short propositional refutations for dense random 3CNF
formulas* (Definition 2.4, arXiv version pp. 11–12)][muller2014short]. -/
structure Proof (a : Formula) where
  /-- The lines before the final sequent. -/
  earlier : List Sequent
  /-- All lines obey the threshold-logic rules, including the last line. -/
  valid : IsDerivation (earlier ++ [([], [a])])

/-- The full list of proof lines, including the final sequent. -/
def Proof.lines {a : Formula} (p : Proof a) : List Sequent := p.earlier ++ [([], [a])]

/-- The total number of connectives in all formula occurrences of the proof. -/
def Proof.size {a : Formula} (p : Proof a) : Nat :=
  (p.lines.map fun s ↦ totalSize (s.1 ++ s.2)).sum

/-- The maximum nesting depth among all formulas in the proof. -/
def Proof.depth {a : Formula} (p : Proof a) : Nat :=
  (p.lines.map fun s ↦ maxDepth (s.1 ++ s.2)).foldl max 0

/-- **TC$^0$-Frege proofs of a family.** One constant bounds the depth of a proof of each
family member. This condition does not impose a size bound.

Source: [S. Müller and I. Tzameret, *Short propositional refutations for dense random 3CNF
formulas* (Definition 2.4, arXiv version p. 12)][muller2014short]. -/
def HasBoundedDepthProofs (family : Nat → Formula) : Prop :=
  ∃ d : Nat, ∀ n, ∃ p : Proof (family n), p.depth ≤ d

end Cslib.Logic.ThresholdFrege
