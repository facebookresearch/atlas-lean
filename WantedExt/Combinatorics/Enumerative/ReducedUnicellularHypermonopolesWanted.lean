/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Reduced unicellular hypermonopoles

Results from Robert Cori and Gábor Hetyei, *On Reduced Unicellular Hypermonopoles*,
Journal of Integer Sequences 28 (2025), Article 25.3.3 (arXiv:2403.19569). This module
re-exports the proved statement `MetaMathlibExt.card_reduced_unicellular_hypermonopoles_finRotate`
from
`MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesCardReducedUnicellularHypermonopolesFinRotate`,
along with its other imports
`MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesGenusBounds`,
`MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesVanishing`,
`MathlibExt.Combinatorics.Enumerative.Stirling` and
`MathlibExt.Combinatorics.Enumerative.UnicellularHypermonopolesFinRotate`. Labels follow the
journal numbering (Lemma 2, Theorem 4, ...); the arXiv version numbers them by section.

A hypermap on `n` points is a pair `(σ, α)` of permutations of `Fin n`; its vertices,
hyperedges and faces are the cycles of `σ`, `α` and `α⁻¹ * σ`, and its genus `g` is given by
Jacques' formula `n + 2 - 2g = z(σ) + z(α) + z(α⁻¹σ)`, where `z` counts cycles including
fixed points (`MetaMathlibExt.cycleQuotientCount`). It is a hypermonopole when `z(σ) = 1`
and unicellular when `z(α⁻¹σ) = 1`; a bud is a fixed point of `α`, and the hypermap is
reduced when it has no bud (Definition 1). The paper's circular permutation
`(1, …, n)` is `finRotate n`, which maps `i` to `i + 1` modulo `n`.

Transitivity of `⟨σ, α⟩` holds whenever `z(σ) = 1` (Remark 7). Zagier's Theorem 4 is
already proved as `MetaMathlibExt.zagier_probability_product_two_cyclic_permutations`.
Theorem 5 (the count of circular `ψ` with `z((1, …, n) ψ) = k`) follows from it by
conjugation.
-/
module

public import MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesGenusBounds
public import MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesVanishing
public import MathlibExt.Combinatorics.Enumerative.Stirling
public import MathlibExt.Combinatorics.Enumerative.UnicellularHypermonopolesFinRotate
public import MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesCardReducedUnicellularHypermonopolesFinRotate
