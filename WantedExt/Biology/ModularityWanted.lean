/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.HoeffdingBounded
public import MathlibExt.Probability.MedianOfMeans
public import Domains.Biology.Omics.SizeFactorNormalization

@[expose] public section

namespace WantedExt.Biology.ModularityWanted

open scoped BigOperators

/-- **Modularity of a partition of a nearest-neighbour cell graph.** For cells indexed by `Fin n`, a
supplied nonnegative symmetric adjacency matrix `A`, cluster labels `c`, and resolution `γ > 0`,
modularity is the real number
$Q = \frac{1}{2m} \sum_{i,j} \left(A_{ij} - \gamma \frac{k_i k_j}{2m}\right) \delta(c_i, c_j)$,
where $k_i = \sum_j A_{ij}$, $2m = \sum_{i,j} A_{ij}$ (`twoM`), and $\delta(c_i, c_j)$ is $1$ for
equal labels and $0$ otherwise. Require $2m > 0$ so both denominators are nonzero. Labels need
decidable equality but need not be surjective. The adjacency matrix is supplied; embedding,
normalization and nearest-neighbour selection are contextual inputs rather than part of this
definition.

Sources: M. D. Luecken and F. J. Theis, "Current best practices in single-cell RNA-seq
analysis: a tutorial", Molecular Systems Biology 15 (2019), e8746, "Clustering",
https://doi.org/10.15252/msb.20188746;
M. E. J. Newman and M. Girvan, "Finding and evaluating community structure in networks",
Physical Review E 69 (2004), 026113;
J. Reichardt and S. Bornholdt, "Statistical mechanics of community detection",
Physical Review E 74 (2006), 016110, Eqs. (2) and (10) (resolution $\gamma$, summed over
$i \neq j$) and Eq. (16) ($\gamma = 1$), authors' copy https://arxiv.org/abs/cond-mat/0603718. -/
public def_wanted modularity (n : ℕ) (A : Fin n → Fin n → ℝ)
    (_hA : ∀ i j, 0 ≤ A i j) (_hSymm : ∀ i j, A i j = A j i)
    (_hTotal : 0 < ∑ i, ∑ j, A i j)
    {Cluster : Type*} [DecidableEq Cluster] (c : Fin n → Cluster)
    (γ : ℝ) (_hγ : 0 < γ) :
    let k : Fin n → ℝ := fun i => ∑ j, A i j
    let twoM : ℝ := ∑ i, ∑ j, A i j
    {Q : ℝ // Q = (1 / twoM) * ∑ i, ∑ j,
      (A i j - γ * (k i * k j / twoM)) * (if c i = c j then 1 else 0)}

end WantedExt.Biology.ModularityWanted
