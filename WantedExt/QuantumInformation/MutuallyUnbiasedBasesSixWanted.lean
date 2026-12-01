/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Number of mutually unbiased bases in 6 dimensions

`AMR-027-0602` (Bandeira 6.2): how many MUBs are there in dimension 6?
The source asks a question whose numerical answer is unknown, so this entry
is partial-scope: it formalizes existence of an exact maximum family size
(the question is well-posed), not the unknown value itself.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.QuantumInformation.MutuallyUnbiasedBasesSixWanted

/-! Source: UnsolvedMath record `AMR-027-0602`, numeric id 2800602
(Bandeira, 42 Open Problems in Data Science (2016), Open Problem 6.2).
Related: `NoCompleteMUBsDimensionSix` conjectures the maximum is
below 7; this entry asks for the exact maximum. -/

open scoped InnerProductSpace

/-- Pairwise mutually unbiased orthonormal bases in dimension 6:
squared modulus of each cross inner product is exactly `1 / 6`. -/
def IsMUBPair
    (b₁ b₂ : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))) : Prop :=
  ∀ i j : Fin 6, ‖⟪b₁ i, b₂ j⟫_ℂ‖ ^ 2 = (1 / 6 : ℝ)

/-- Pairwise mutually unbiased family of `N` bases in dimension 6. -/
def IsMUBFamily
    (N : ℕ) (F : Fin N → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))) :
    Prop :=
  ∀ i j : Fin N, i ≠ j → IsMUBPair (F i) (F j)

/-- `N` is the number of mutually unbiased bases in 6 dimensions: a
pairwise mutually unbiased family of size `N` exists and no such
family of size `N + 1` exists. -/
def IsMaxMUBNumberSix (N : ℕ) : Prop :=
  (∃ F : Fin N → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)),
    IsMUBFamily N F) ∧
    ¬ ∃ F : Fin (N + 1) →
      OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)),
      IsMUBFamily (N + 1) F

/-- MUB number in dimension 6 ([AMR-027-0602]): there is an exact
maximum number of pairwise mutually unbiased bases. Partial scope: the
source asks for the unknown numerical value; this captures only that an
exact maximum exists. Open: stated as a proposition, proved by nothing. -/
def conjecture : Prop :=
  ∃ N, IsMaxMUBNumberSix N

/--
Resolved true: The registered target is implied by a classical peer-reviewed bound (and by the
Lean five-basis bound); only the entry's intended exact value remains open-in-review (N(6)=3 is
an unrefereed computation). This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: W. K. Wootters, B. D. Fields, Optimal
state-determination by mutually unbiased measurements, Ann. Physics 191 (1989) 363-381,
https://doi.org/10.1016/0003-4916(89)90322-9; Published Lean statement and solution interface
for MutuallyUnbiasedBasesSix,
https://raw.githubusercontent.com/openai/math/main/lean/docs/266.md. Moved from
`OpenConjectures/QuantumInformation/MutuallyUnbiasedBasesSix`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.QuantumInformation.MutuallyUnbiasedBasesSixWanted
