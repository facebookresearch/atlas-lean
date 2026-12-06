/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.Matching.HousingMarket

@[expose] public section

namespace MathlibExt.GameTheory.Matching

open HousingMarket (threeAgentMarket)

/-- **The two cores of a Shapley–Scarf housing market.** For finitely many, at least one,
agents, each originally owning one distinct house and strictly ranking all houses, the strict
core is contained in the weak core. Allocations are bijections from agents to houses. A nonempty
coalition may permute only its original houses: weak blocking improves every member weakly and
some member strictly, whereas strict blocking improves every member strictly. The strict core
excludes weak blocking, and the weak core excludes strict blocking; the latter is the core of
Shapley and Scarf.

The inclusion can be strict: in `threeAgentMarket`, agents and their original houses are labelled
`0, 1, 2`, with best-first rankings `1, 0, 2`, `0, 2, 1`, and `0, 1, 2`. The allocation
`finRotate 3`, assigning houses `1, 2, 0`, lies in the weak core but not the strict core, and the
coalition `{0, 1}` weakly blocks it by swapping its original houses.

Sources: L. Shapley and H. Scarf, *On Cores and Indivisibility*, Journal of Mathematical Economics
1 (1974), 23–37, §2, p. 25; F. Brandt, V. Conitzer, U. Endriss, J. Lang and A. D. Procaccia (eds.),
*Handbook of Computational Social Choice*, Cambridge University Press (2016), §14.3.1, p. 347.
The three-agent separation is the explicit example accompanying the definitions. -/
public theorem_wanted shapleyScarf_core_comparison (A H : Type*) [Finite A] [Nonempty A]
    (M : HousingMarket A H) :
    M.strictCore ⊆ M.weakCore ∧
      finRotate 3 ∈ threeAgentMarket.weakCore \ threeAgentMarket.strictCore ∧
      threeAgentMarket.WeaklyBlocks (finRotate 3) {0, 1}

end MathlibExt.GameTheory.Matching
