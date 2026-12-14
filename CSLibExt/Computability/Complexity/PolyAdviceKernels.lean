/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Computability.Partrec
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Polynomial kernels and coNP/poly

The complexity notions in which the kernel lower bounds for k-Flow Decomposition are stated: the
classes NP/poly and coNP/poly of decision problems with polynomial advice, and polynomial kernels
of parameterized problems.

Sources: R. M. Karp and R. J. Lipton, *Some connections between nonuniform and uniform complexity
classes*, Proc. 12th ACM Symposium on Theory of Computing (1980), 302–309; K. Kloster et al.,
*A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851
(2017), Section 2.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

open MetaMathlibExt.ComplexityTheory

/-- **NP with polynomial advice.** The class NP/poly consists of the decision problems `L` for
which there are polynomials `p` and `q` with natural-number coefficients, bitstrings
`a₀, a₁, a₂, …` with `|aₙ| ≤ p(n)` for every `n`, and a polynomial-time computable function `R`
from pairs of a pair of bitstrings and a bitstring to booleans, such that for every bitstring `x`,
`L(x)` is true if and only if `R((x, a_{|x|}), w)` is true for some bitstring `w` with
`|w| ≤ q(|x|)`.

Source: R. M. Karp and R. J. Lipton, *Some connections between nonuniform and uniform complexity
classes*, Proc. 12th ACM Symposium on Theory of Computing (1980), 302–309 (advice classes). -/
def NPPoly : DecisionComplexityClass :=
  {L | ∃ p : Polynomial ℕ, ∃ advice : ℕ → List Bool, (∀ n, (advice n).length ≤ p.eval n) ∧
    ∃ q : Polynomial ℕ, ∃ R : (List Bool × List Bool) × List Bool → Bool, IsPolyTime R ∧
      ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ R ((x, advice x.length), w)}

/-- **coNP with polynomial advice.** The class coNP/poly consists of the decision problems whose
complement, the decision problem that accepts exactly the bitstrings they reject, belongs to
NP/poly.

Source: R. M. Karp and R. J. Lipton, *Some connections between nonuniform and uniform complexity
classes*, Proc. 12th ACM Symposium on Theory of Computing (1980), 302–309 (advice classes). -/
def coNPPoly : DecisionComplexityClass :=
  {L | Lᶜ ∈ NPPoly}

/-- **Polynomial kernels.** A parameterized problem `P` has a polynomial kernel when there are a
polynomial `q` with natural-number coefficients and a polynomial-time computable map `K` from pairs
of bitstrings to pairs of a bitstring and a natural number such that, for every bitstring `x` and
every `k ∈ ℕ`, the pair `(x', k') = K(x, 1ᵏ)` satisfies `|x'| ≤ q(k)`, `k' ≤ q(k)` and
`P(x, k) = P(x', k')`. Here `1ᵏ` is the list of `k` entries `true`, so `K` reads the parameter in
unary.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 2, "Parameterized complexity". -/
def HasPolyKernel (P : List Bool → ℕ → Bool) : Prop :=
  ∃ q : Polynomial ℕ, ∃ K : List Bool × List Bool → List Bool × ℕ, IsPolyTime K ∧
    ∀ (x : List Bool) (k : ℕ),
      (K (x, List.replicate k true)).1.length ≤ q.eval k ∧
      (K (x, List.replicate k true)).2 ≤ q.eval k ∧
      P x k = P (K (x, List.replicate k true)).1 (K (x, List.replicate k true)).2

end WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted
