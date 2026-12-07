/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/ElementaryPositivity.lean` in openai/math,
revision `3344da59991ed94f9ba711217b29c1d760badfa6` (graph and expansion conventions).
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! # Elementary expansion for natural unit interval graph colorings -/

namespace MathlibExt.Combinatorics.ChromaticQuasisymmetricElementaryExpansionWanted

open Classical in
/-- **Elementary expansion for natural unit interval graph colorings.** Let `h` on `Fin n`
be nondecreasing with `i ≤ h i`. The corresponding graph joins `i < j` when `j ≤ h i`.
For each finite color alphabet `Fin r`, sum $q^{a(f)}\prod_i x_{f(i)}$ over proper colorings,
where $a(f)$ counts edges `i < j` on which `f i < f j`. This polynomial over $\mathbb N[q]$
equals the sum of $q^{\operatorname{inv}_G(\sigma)} e_{\theta(\sigma)}$ over the
permutations whose adjacent descents are all edges of the graph. Here
$\operatorname{inv}_G(\sigma)$ counts inversions at all pairs of positions whose vertices
are adjacent, and $e_\lambda$ is the elementary symmetric product for a partition of `n`.
A single partition map `θ` works for all `r`, including zero; no selection rule is prescribed.

The chromatic quasisymmetric function and its elementary-positivity conjecture are from
Shareshian and Wachs, [*Chromatic quasisymmetric functions*][sw], Adv. Math. 295 (2016),
497–551. For the classical Stanley–Stembridge conjecture, which concerns the ungraded
specialization at $q = 1$, see [Hikita][hikita]. The specific permutation expansion here follows
OpenAI, [*Elementary positivity of chromatic quasisymmetric functions*][paper], September 24, 2026,
Theorem 1.1 and equations (1.1)–(1.2), p. 2, and §7.

[sw]: https://doi.org/10.1016/j.aim.2015.12.018
[hikita]: https://arxiv.org/abs/2410.12758v2
[paper]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Elementary-Positivity-of-Chromatic-Quasisymmetric-Functions-September-24-2026/paper.pdf -/
public theorem_wanted chromaticQuasisymmetricElementaryExpansion
    (n : ℕ) (h : Fin n → Fin n) (hmono : Monotone h) (hext : ∀ i, i ≤ h i) :
    let G : SimpleGraph (Fin n) := SimpleGraph.fromRel fun i j => i < j ∧ j ≤ h i
    let graphNondescent := fun σ : Equiv.Perm (Fin n) =>
      ∀ i j : Fin n, i.val + 1 = j.val → σ j < σ i → G.Adj (σ i) (σ j)
    let graphInversions := fun σ : Equiv.Perm (Fin n) =>
      (Finset.univ.filter fun ij : Fin n × Fin n =>
        ij.1 < ij.2 ∧ σ ij.2 < σ ij.1 ∧ G.Adj (σ ij.1) (σ ij.2)).card
    let coloringAscents := fun {r : ℕ} (f : Fin n → Fin r) =>
      (Finset.univ.filter fun ij : Fin n × Fin n =>
        ij.1 < ij.2 ∧ G.Adj ij.1 ij.2 ∧ f ij.1 < f ij.2).card
    ∃ θ : {σ : Equiv.Perm (Fin n) // graphNondescent σ} → Nat.Partition n,
      ∀ r : ℕ,
        (∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin r => ∀ i j, G.Adj i j → f i ≠ f j),
            MvPolynomial.C (σ := Fin r) ((Polynomial.X : Polynomial ℕ) ^ coloringAscents f) *
              ∏ i : Fin n, MvPolynomial.X (f i)) =
          ∑ σ : {σ : Equiv.Perm (Fin n) // graphNondescent σ},
            MvPolynomial.C (σ := Fin r) ((Polynomial.X : Polynomial ℕ) ^ graphInversions σ.val) *
              MvPolynomial.esymmPart (Fin r) (Polynomial ℕ) (θ σ)

end MathlibExt.Combinatorics.ChromaticQuasisymmetricElementaryExpansionWanted
