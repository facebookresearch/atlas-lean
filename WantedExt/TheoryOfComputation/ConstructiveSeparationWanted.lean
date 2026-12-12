/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Most conjectured polynomial-time separations are automatically constructive

Source:
L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and
Their Consequences", TheoretiCS 3 (2024), DOI 10.46298/theoretics.24.3,
arXiv:2203.14379v5, Theorem 1.2.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.ConstructiveSeparation
public import CSLibExt.Computability.Complexity.CountingOperators
public import CSLibExt.Computability.Complexity.Defs

@[expose] public section

namespace Cslib.ConstructiveSeparationWanted

open Cslib.Complexity.Classes
open Cslib.Complexity.ClassOperators
open Cslib.Complexity.Refuters
open MetaMathlibExt.ComplexityTheory

/-- **Paddable languages.** A decision problem $L$ is paddable when a polynomial-time
algorithm maps $(x, 1^n)$ with $|x| \le n - 1$ to $y \in \{0,1\}^n$ with
$L(x) = L(y)$, where $1^n$ is the unary input `unary n`.

Source: L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations
and Their Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Section 1.1
with footnote 6 on completeness and paddability. -/
def IsPaddable (L : DecisionProblem) : Prop :=
  ∃ pad : List Bool × List Bool → List Bool, IsPolyTime pad ∧
    ∀ (x : List Bool) (n : ℕ), x.length ≤ n - 1 →
      (pad (x, unary n)).length = n ∧ L (pad (x, unary n)) = L x

/-- **Completeness under polynomial-time many-one reductions.** A decision problem $L$ is
complete for a complexity class $\mathcal{D}$ when $L \in \mathcal{D}$ and every decision
problem in $\mathcal{D}$ has a polynomial-time many-one reduction (`PolyManyOneRed`) to $L$.

Source: L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations
and Their Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Section 1.1
with footnote 6 on completeness and paddability. -/
def IsCompleteIn (D : DecisionComplexityClass) (L : DecisionProblem) : Prop :=
  L ∈ D ∧ ∀ A ∈ D, Cslib.Complexity.PolyManyOneRed A L

/-- **Exponential time with an oracle.** For a Boolean oracle $O$ on bitstrings, the class
$\mathrm{EXP}^O$ consists of the decision problems $L$ decided by a polynomial-time
next-query function and a polynomial-time final-decision function with exponentially many
adaptive oracle queries: there are polynomials $p$ and $q$ such that, for every bitstring $x$,
$L(x)$ is true exactly when the `evalOracle` computation with query-length cap $2^{q(|x|)}$
and $2^{p(|x|)}$ queries to $O$ from the empty history returns true. This is the
exponential-query analogue of the repository's polynomial-time oracle class `PWithOracle`. -/
def EXPWithOracle (O : List Bool → Bool) : DecisionComplexityClass :=
  {L | ∃ p q : Polynomial ℕ,
    ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × Bool) → Bool,
    IsPolyTime nextQ ∧ IsPolyTime final ∧
    ∀ (x : List Bool), L x ↔
      evalOracle (2 ^ q.eval x.length) nextQ final O x (2 ^ p.eval x.length) [] = true}

/-- **EXP with an NP oracle.** The class $\mathrm{EXP}^{\mathrm{NP}}$ consists of the decision
problems in $\mathrm{EXP}^O$ for some oracle $O$ in `NP`. -/
def EXPWithNP : DecisionComplexityClass :=
  {L | ∃ O ∈ NP, L ∈ EXPWithOracle O}

/-- **Most conjectured polynomial-time separations are automatically constructive.** Let
$\mathcal{C} \in \{\mathsf{P}, \mathsf{ZPP}, \mathsf{BPP}\}$ and
$\mathcal{D} \in \{\mathsf{NP}, \Sigma_2\mathsf{P}, \dots, \mathsf{PP}, \mathsf{PSPACE},
\mathsf{EXP}, \mathsf{NEXP}, \mathsf{EXP}^{\mathsf{NP}}\}$. Then $\mathcal{D} \not\subseteq
\mathcal{C}$ implies that for every paddable $\mathcal{D}$-complete language $L$ there is a
$\mathcal{C}$-constructive separation of $L \notin \mathcal{C}$. Furthermore,
$\oplus\mathsf{P} \not\subseteq \mathcal{C}$ implies that for every paddable
$\oplus\mathsf{P}$-complete language $L$ there is a $\mathsf{BPP}$-constructive separation of
$L \notin \mathcal{C}$. The polynomial-hierarchy levels are `SigmaK (k + 2)` for $k \ge 0$,
$\oplus\mathsf{P}$ is `ParityP`, and $\mathsf{EXP}^{\mathsf{NP}}$ is `EXPWithNP`.

Source: L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their
Consequences", TheoretiCS 3 (2024), DOI 10.46298/theoretics.24.3, arXiv:2203.14379v5,
Theorem 1.2 (Section 1.1, with footnote 6 on completeness and paddability; proof in
Section 5, Theorems 5.3, 5.7 and 5.8). -/
public theorem_wanted separations_are_constructive :
    (∀ (D C : DecisionComplexityClass) (rc : RefuterClass),
      (D = NP ∨ (∃ k : ℕ, D = SigmaK (k + 2)) ∨ D = PP ∨ D = PSPACE ∨ D = EXP ∨
        D = NEXP ∨ D = EXPWithNP) →
      ((C = P ∧ rc = RefuterClass.P) ∨ (C = ZPP ∧ rc = RefuterClass.ZPP) ∨
        (C = BPP ∧ rc = RefuterClass.BPP)) →
      ¬ D ⊆ C →
      ∀ (L : DecisionProblem), IsPaddable L → IsCompleteIn D L →
        ConstructiveSeparation rc L C) ∧
    (∀ (C : DecisionComplexityClass),
      (C = P ∨ C = ZPP ∨ C = BPP) →
      ¬ ParityP ⊆ C →
      ∀ (L : DecisionProblem), IsPaddable L → IsCompleteIn ParityP L →
        ConstructiveSeparation RefuterClass.BPP L C)

end Cslib.ConstructiveSeparationWanted
