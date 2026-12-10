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
public import Domains.Biology.ComputationalBiology.KFlowDecompositionCardRoutingsLeSqrtMulPow
public import Domains.Biology.ComputationalBiology.KFlowDecompositionKernels

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

/-!
# Fixed-parameter tractability and hardness of k-Flow Decomposition

Kloster, Kuinke, O'Brien, Reidl, Sánchez Villaamil, Sullivan and van der Poel show that
k-Flow Decomposition is fixed-parameter tractable in the number `k` of paths, that it has no
polynomial kernel unless NP ⊆ coNP/poly, and that assigning weights to prescribed paths is
NP-complete. This module states, for the decision problems of
`Domains.Biology.ComputationalBiology.FlowDecomposition` on canonically encoded bitstrings:

* fixed-parameter tractability of k-Flow Decomposition, in the padded-input form of
  `MetaMathlibExt.Complexity.KeyTheorems.Parameterized.FPT` (`fpt_kfdParam`);
* no polynomial kernel for k-Flow Decomposition, U-k-Flow Decomposition or U-k-Flow Routing unless
  NP ⊆ coNP/poly (`np_subset_coNPPoly_of_hasPolyKernel_kfdParam` and its two companions);
* NP-completeness of k-Flow Weight Assignment, split as in `WantedExt/README.md` into membership
  in NP (`kfwaDec_mem_NP`) and a polynomial-time many-one reduction from SAT
  (`satDec_polyManyOneRed_kfwaDec`).

`card_routings_le_sqrt_mul_pow` is proved in
`Domains.Biology.ComputationalBiology.KFlowDecompositionCardRoutingsLeSqrtMulPow`.

Polynomial kernels and the class coNP/poly are defined in
`Domains.Biology.ComputationalBiology.KFlowDecompositionKernels`.

Source: K. Kloster, P. Kuinke, M. P. O'Brien, F. Reidl, F. Sánchez Villaamil, B. D. Sullivan and
A. van der Poel, *A practical fpt algorithm for Flow Decomposition and transcript assembly*,
arXiv:1706.07851 (v3, 2017), Theorem 1, Lemma 4, Theorem 7, Theorem 14, Corollary 15 and
Theorem 16, <https://doi.org/10.48550/arXiv.1706.07851>.
-/

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MetaMathlibExt.ComplexityTheory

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
