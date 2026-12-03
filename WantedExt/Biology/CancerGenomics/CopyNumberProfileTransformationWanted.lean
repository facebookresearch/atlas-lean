/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CopyNumberProfileTransformation
public import MathlibExt.Computability.Complexity

/-!
# Strong NP-hardness of copy-number profile transformation

Cordonnier and Lafond's Theorem 1 for the model of
`Domains.Biology.CancerGenomics.CopyNumberProfileTransformation`: for every deletion-permissive
unit-cost function `f`, deciding `d_f(u, v) ≤ k` is strongly NP-hard, even when the profiles `u`
and `v` have no null positions.

"Strongly" is taken in the source's sense: hardness holds even when the largest copy number of `u`
and `v` is polynomial in their dimension `n`. The statement fixes a polynomial `p` and restricts
the problem to instances without null positions whose copy numbers lie in `[1, p(n)]`
(`boundedTransformationDec`); NP-hardness is stated directly, as a polynomial-time many-one
reduction to that language from every language of `MetaMathlibExt.ComplexityTheory.NP`.
Taking `f = onlyDeletions`, which is unit-cost and deletion-permissive
(`isUnitCost_onlyDeletions`, `isDeletionPermissive_onlyDeletions`), gives hardness when only
deletions are allowed.

## References

* G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications
  and deletions", *BMC Genomics* 21 (Suppl 2) (2020), 198,
  <https://doi.org/10.1186/s12864-020-6611-3> (open access: PMC7160889), section "Background",
  paragraph "Our results" (the meaning of "strongly"), and section "Strong NP-hardness",
  Theorem 1; the reduction, from 3-PARTITION, is in the article's supplementary material.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.CopyNumberProfileTransformationWanted

open Domains.Biology.CancerGenomics.CopyNumberProfileTransformation

/-- **Strong NP-hardness of copy-number profile transformation** (Cordonnier and Lafond,
Theorem 1). Let $f : \mathbb{N} \times \mathbb{Z} \to \mathbb{N} \cup \{\infty\}$ be a unit-cost
($f(c, \delta) \in \{1, \infty\}$ for all $c, \delta$) and deletion-permissive ($f(c, \delta) = 1$
for all $c$ and all $\delta < 0$) cost function. Then the CNP-transformation problem for $f$
(given copy-number profiles $u, v \in \mathbb{N}^n$ and $k \in \mathbb{N}$, is
$d_f(u, v) \le k$?) is strongly NP-hard, even when $u$ and $v$ have no null positions: there is a
polynomial $p$ with natural-number coefficients such that, for every decision problem $L$ in NP,
some polynomial-time computable map $g$ on bitstrings satisfies $L(x) = B_{f,p}(g(x))$ for every
bitstring $x$, where $B_{f,p}$ (`boundedTransformationDec`) accepts exactly the encodings of the
triples $(u, v, k)$ with $u$ and $v$ of the same dimension $n$, every copy number of $u$ and $v$
in $[1, p(n)]$, and $d_f(u, v) \le k$. Here $d_f(u, v)$ is the least cost of a sequence of events
$(s, t, \delta)$ transforming $u$ into $v$ ($\infty$ when there is none), an event setting
$u_i \mapsto \max(u_i + \delta, 0)$ on the positions $s \le i \le t$ with $u_i > 0$ and costing
$\max_{s \le i \le t} f(u_i, \delta)$. For $f$ the deletions-only cost function this is hardness
when only deletions are allowed.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, Theorem 1 and section
"Background", paragraph "Our results", https://doi.org/10.1186/s12864-020-6611-3 (open access:
PMC7160889). -/
public theorem_wanted boundedTransformationDec_stronglyNPHard (f : CostFunction)
    (hunit : IsUnitCost f) (hdel : IsDeletionPermissive f) :
    ∃ p : Polynomial ℕ, ∀ L ∈ MetaMathlibExt.ComplexityTheory.NP,
      ∃ g : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime g ∧
        ∀ x, L x = boundedTransformationDec f p (g x)

end WantedExt.Biology.CancerGenomics.CopyNumberProfileTransformationWanted
