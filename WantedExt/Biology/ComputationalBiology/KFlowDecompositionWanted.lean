/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.FlowDecomposition
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Computability.Partrec

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

/-!
# Fixed-parameter tractability and hardness of k-Flow Decomposition

Kloster, Kuinke, O'Brien, Reidl, Sánchez Villaamil, Sullivan and van der Poel show that
k-Flow Decomposition is fixed-parameter tractable in the number `k` of paths, that it has no
polynomial kernel unless NP ⊆ coNP/poly, and that assigning weights to prescribed paths is
NP-complete. This module states, for the decision problems of
`Domains.Biology.ComputationalBiology.FlowDecomposition` on canonically encoded bitstrings:

* for `k ≥ 2` and an arc network on a finite arc type with a vertex numbering `ord`, at most
  `√k · (0.649 k) ^ k` routings of `k` paths over any top-cut
  (`card_routings_le_sqrt_mul_pow`);
* fixed-parameter tractability of k-Flow Decomposition, in the padded-input form of
  `MetaMathlibExt.Complexity.KeyTheorems.Parameterized.FPT` (`fpt_kfdParam`);
* no polynomial kernel for k-Flow Decomposition, U-k-Flow Decomposition or U-k-Flow Routing unless
  NP ⊆ coNP/poly (`np_subset_coNPPoly_of_hasPolyKernel_kfdParam` and its two companions);
* NP-completeness of k-Flow Weight Assignment, split as in `WantedExt/README.md` into membership
  in NP (`kfwaDec_mem_NP`) and a polynomial-time many-one reduction from SAT
  (`satDec_polyManyOneRed_kfwaDec`).

Polynomial kernels and the class coNP/poly are defined here.

Source: K. Kloster, P. Kuinke, M. P. O'Brien, F. Reidl, F. Sánchez Villaamil, B. D. Sullivan and
A. van der Poel, *A practical fpt algorithm for Flow Decomposition and transcript assembly*,
arXiv:1706.07851 (v3, 2017), Theorem 1, Lemma 4, Theorem 7, Theorem 14, Corollary 15 and
Theorem 16, <https://doi.org/10.48550/arXiv.1706.07851>.
-/

open Domains.Biology.ComputationalBiology.FlowDecomposition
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

open Classical in
/-- **At most √k (0.649 k) ^ k routings over a top-cut.** Let `tail head : E → V` be an arc network
on a finite arc type, `ord : V → ℕ` a vertex numbering, `i ∈ ℕ`, and `k ≥ 2`. Then there are at
most `√k · (0.649 k) ^ k` routings `g : Fin k → E` of `k` paths out of `{v | ord v < i}`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Lemma 4. -/
public theorem_wanted card_routings_le_sqrt_mul_pow {V E : Type*} [Fintype E]
    (tail head : E → V) (ord : V → ℕ) (i k : ℕ) (hk : 2 ≤ k) :
    ((Finset.univ.filter fun g : Fin k → E => IsRouting tail head ord i g).card : ℝ) ≤
      Real.sqrt k * (0.649 * k) ^ k

/-- **k-Flow Decomposition is fixed-parameter tractable.** For the k-Flow Decomposition problem
`kfdParam`, parameterized by the number `k` of paths, there are a computable function
`f : ℕ → ℕ` and a polynomial-time computable function `A` from pairs of bitstrings to booleans such
that `kfdParam x k = A (x, 1^{f(k)})` for every bitstring `x` and every `k ∈ ℕ`, where `1^{f(k)}`
is the list of `f(k)` entries `true`. This is the padded-input form of fixed-parameter
tractability of `MetaMathlibExt.Complexity.KeyTheorems.Parameterized.FPT`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Theorem 1 (an algorithm running in time `2^{O(k²)} (n + λ)`)
and Theorem 7. -/
public theorem_wanted fpt_kfdParam :
    ∃ f : ℕ → ℕ, Computable f ∧ ∃ A : List Bool × List Bool → Bool, IsPolyTime A ∧
      ∀ (x : List Bool) (k : ℕ), kfdParam x k = A (x, List.replicate (f k) true)

/-- **No polynomial kernel for k-Flow Decomposition unless NP ⊆ coNP/poly.** If the k-Flow
Decomposition problem `kfdParam`, parameterized by the number `k` of paths, has a polynomial
kernel, then NP ⊆ coNP/poly.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Theorem 14, by an AND-cross-composition and the source's
Proposition 13, quoting H. L. Bodlaender, B. M. P. Jansen and S. Kratsch,
*Kernelization lower bounds by cross-composition*, SIAM J. Discrete Math. 28 (2014), 277–305. -/
public theorem_wanted np_subset_coNPPoly_of_hasPolyKernel_kfdParam :
    HasPolyKernel kfdParam → Cslib.Complexity.NP ⊆ coNPPoly

/-- **No polynomial kernel for U-k-Flow Decomposition unless NP ⊆ coNP/poly.** If the U-k-Flow
Decomposition problem `weightSetKfdParam`, parameterized by the number `k` of paths, has a
polynomial kernel, then NP ⊆ coNP/poly.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Corollary 15. -/
public theorem_wanted np_subset_coNPPoly_of_hasPolyKernel_weightSetKfdParam :
    HasPolyKernel weightSetKfdParam → Cslib.Complexity.NP ⊆ coNPPoly

/-- **No polynomial kernel for U-k-Flow Routing unless NP ⊆ coNP/poly.** If the U-k-Flow Routing
problem `weightSetKfrParam`, parameterized by the number `k` of prescribed weights, has a
polynomial kernel, then NP ⊆ coNP/poly.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Corollary 15. -/
public theorem_wanted np_subset_coNPPoly_of_hasPolyKernel_weightSetKfrParam :
    HasPolyKernel weightSetKfrParam → Cslib.Complexity.NP ⊆ coNPPoly

/-- **k-Flow Weight Assignment belongs to NP.** A yes-instance of the k-Flow Weight Assignment
problem `kfwaDec` has a polynomially bounded certificate checkable in polynomial time.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Theorem 16. -/
public theorem_wanted kfwaDec_mem_NP : kfwaDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to k-Flow Weight Assignment.** There is a polynomial-time many-one reduction from
SAT (`Cslib.CookLevin.satDec`) to the k-Flow Weight Assignment problem `kfwaDec` that preserves the
answer on every bitstring.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Theorem 16, by a reduction from Exact 3-Hitting Set, which is
NP-hard by T. J. Schaefer, *The complexity of satisfiability problems*, Proc. 10th ACM Symposium on
Theory of Computing (1978), 216–226. -/
public theorem_wanted satDec_polyManyOneRed_kfwaDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec kfwaDec

end WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted
