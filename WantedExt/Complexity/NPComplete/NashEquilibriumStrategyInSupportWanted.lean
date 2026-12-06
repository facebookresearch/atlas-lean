/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NASH EQUILIBRIUM WITH A GIVEN STRATEGY IN THE SUPPORT is NP-complete

Source:
V. Conitzer and T. Sandholm, "New complexity results about Nash equilibria", Games and
Economic Behavior 63 (2008), 621-641, doi:10.1016/j.geb.2008.02.015 (technical report version
CMU-CS-02-135, arXiv:cs/0205074, Corollary 6: even in symmetric 2-player games it is NP-hard to
determine whether there is an equilibrium where player 1 sometimes plays `x ∈ Σ₁`);
I. Gilboa and E. Zemel, "Nash and correlated equilibria: some complexity considerations",
Games and Economic Behavior 1 (1989), 80-93, doi:10.1016/0899-8256(89)90006-7;
V. Bilò and M. Mavronicolas, "The complexity of computational problems about Nash equilibria
in symmetric win-lose games", Algorithmica 83 (2021), 447-530, doi:10.1007/s00453-020-00763-6,
arXiv:1907.10468, §2.3 (membership in NP of these decision problems for bimatrix games).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.GameTheory.MixedNashExistence

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NashEquilibriumStrategyInSupport

open Convexity MathlibExt.GameTheory.MixedNashExistence

/-!
# NASH EQUILIBRIUM WITH A GIVEN STRATEGY IN THE SUPPORT is NP-complete

INSTANCE: a two-player normal-form game with rational payoff matrices `R` (player 1) and `C`
(player 2), each player having a nonempty finite set of pure strategies, and a pure strategy
`s` of player 1.
QUESTION: is there a (mixed) Nash equilibrium in which player 1 plays `s` with positive
probability ("sometimes plays `s`")?

Player 1 has the pure strategies `Fin m₁` (rows), player 2 has `Fin m₂` (columns), and the
payoffs of the pure profile `(r, c)` are `R[r][c]` and `C[r][c]`. Mixed strategies, expected
payoffs and Nash equilibria are those of `MathlibExt.GameTheory.MixedNashExistence`
(`Convexity.StdSimplex`, `expectedPayoff`, `IsMixedNash`: no player gains by switching to
another mixed strategy). A rational number `(a - b) / q` is given as `((a, b), q)` with `q > 0`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding` (numbers in binary). Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- A rational number `(a - b) / q`, given as `((a, b), q)`. -/
abbrev RatCode := (ℕ × ℕ) × ℕ

/-- The real value `(a - b) / q` of `((a, b), q)`. -/
noncomputable def ratValue (r : RatCode) : ℝ := ((r.1.1 : ℝ) - r.1.2) / r.2

/-- An instance: the numbers `m₁` and `m₂` of pure strategies, the payoff matrices `R` and `C`
(each a list of rows of `RatCode` entries, `m₁` rows of `m₂` entries in a well-formed
instance), and the number `s`, which is a pure strategy of player 1 (`s < m₁`) in a well-formed
instance. -/
abbrev NashEquilibriumStrategyInSupportInstance :=
  ℕ × ℕ × List (List RatCode) × List (List RatCode) × ℕ

/-- An `m₁ × m₂` matrix of rationals with positive denominators. -/
def IsMatrix (m₁ m₂ : ℕ) (M : List (List RatCode)) : Prop :=
  M.length = m₁ ∧ ∀ row ∈ M, row.length = m₂ ∧ ∀ q ∈ row, 0 < q.2

/-- Well-formedness of an instance: both players have at least one pure strategy, `R` and `C`
are `m₁ × m₂` matrices of rationals, and `s` is a pure strategy of player 1 (`s < m₁`). -/
def WellFormed (i : NashEquilibriumStrategyInSupportInstance) : Prop :=
  0 < i.1 ∧ 0 < i.2.1 ∧ IsMatrix i.1 i.2.1 i.2.2.1 ∧ IsMatrix i.1 i.2.1 i.2.2.2.1 ∧
    i.2.2.2.2 < i.1

/-- The pure strategies of player `p` (`0` is player 1, `1` is player 2). -/
abbrev Strategy (i : NashEquilibriumStrategyInSupportInstance) (p : Fin 2) : Type :=
  Fin (if p = 0 then i.1 else i.2.1)

/-- The payoff of player `p` at the pure profile `a`: the entry of `R` (for player 1) or `C`
(for player 2) in row `a 0` and column `a 1`. -/
noncomputable def utility (i : NashEquilibriumStrategyInSupportInstance) (p : Fin 2)
    (a : ∀ q, Strategy i q) : ℝ :=
  ratValue (((if p = 0 then i.2.2.1 else i.2.2.2.1).getD (a 0) []).getD (a 1) ((0, 0), 1))

/-- Some mixed Nash equilibrium gives the pure strategy `s` of player 1 positive probability. -/
def NashEquilibriumStrategyInSupportFeasible (i : NashEquilibriumStrategyInSupportInstance) :
    Prop :=
  ∃ σ : ∀ p, StdSimplex ℝ (Strategy i p), IsMixedNash (utility i) σ ∧
    ∃ x : Strategy i 0, (x : ℕ) = i.2.2.2.2 ∧ 0 < (σ 0).weights x

open Classical in
/-- NASH EQUILIBRIUM WITH A GIVEN STRATEGY IN THE SUPPORT as a decision problem over bitstrings. -/
noncomputable def nashEquilibriumStrategyInSupportDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := NashEquilibriumStrategyInSupportInstance) x with
  | some i => decide (WellFormed i ∧ NashEquilibriumStrategyInSupportFeasible i)
  | none => false

/-- **NASH EQUILIBRIUM WITH A GIVEN STRATEGY IN THE SUPPORT belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted nashEquilibriumStrategyInSupport_mem_NP :
    nashEquilibriumStrategyInSupportDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to NASH EQUILIBRIUM WITH A GIVEN STRATEGY IN THE SUPPORT.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Conitzer and Sandholm (2008); Gilboa and Zemel (1989); Bilò
and Mavronicolas (2021). -/
public theorem_wanted satDec_polyManyOneRed_nashEquilibriumStrategyInSupport :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nashEquilibriumStrategyInSupportDec

end MetaMathlibExt.Complexity.NPComplete.NashEquilibriumStrategyInSupport
