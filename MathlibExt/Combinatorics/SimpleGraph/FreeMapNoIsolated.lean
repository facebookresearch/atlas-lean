/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`CompactnessAndDegeneracy.lean` (openai/ten-proofs, commit
94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI

Copied from `CompactnessConjecture.free_map_of_no_isolated` in `CompactnessAndDegeneracy.lean`
(lines 2649–2682) of https://github.com/openai/ten-proofs at commit
94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6, by way of
`MathlibExt/Combinatorics/ErdosProblem146.lean`. ATLAS makes the lemma public in namespace
`SimpleGraph` and adds its documentation.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Padding a forbidden-subgraph-free host with isolated vertices

When every vertex of the forbidden simple graph has a neighbor, mapping a free host along a
vertex embedding preserves freeness: a forbidden copy could not use any of the added isolated
vertices. The graphs need not be finite.

## References

* OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, companion Lean
  formalization, `CompactnessAndDegeneracy.lean`, `CompactnessConjecture.free_map_of_no_isolated`:
  https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L2649-L2682
* OpenAI’s proof is moved here unchanged from `MathlibExt.Combinatorics.ErdosProblem146`.
-/

namespace SimpleGraph

/-- **Padding a free host with isolated vertices preserves freeness.** If every vertex of the
forbidden simple graph has a neighbor and the host contains no (not necessarily induced) copy of
it, the graph obtained by mapping the host along a vertex embedding also contains no such copy.
The vertex types are arbitrary. See OpenAI's `CompactnessConjecture.free_map_of_no_isolated` in
`CompactnessAndDegeneracy.lean`, lines 2649–2682. -/
public lemma free_map_of_no_isolated
    {U V W : Type*}
    (forbidden : SimpleGraph U)
    (hneighbors : ∀ u : U, ∃ v : U, forbidden.Adj u v)
    {host : SimpleGraph V}
    (embedding : V ↪ W)
    (hfree : forbidden.Free host) :
    forbidden.Free (host.map embedding) := by
  classical
  rintro ⟨copy⟩
  have hpreimage (u : U) :
      ∃ v : V, embedding v = copy u := by
    obtain ⟨w, huw⟩ := hneighbors u
    have hadj := copy.toHom.map_rel huw
    change (host.map embedding).Adj (copy u) (copy w) at hadj
    obtain ⟨v, _, _, hv, _⟩ :=
      (SimpleGraph.map_adj embedding host _ _).mp hadj
    exact ⟨v, hv⟩
  let lift : U → V := fun u => Classical.choose (hpreimage u)
  have hlift (u : U) : embedding (lift u) = copy u :=
    Classical.choose_spec (hpreimage u)
  apply hfree
  refine ⟨⟨⟨lift, ?_⟩, ?_⟩⟩
  · intro u v huv
    have hadj := copy.toHom.map_rel huv
    change (host.map embedding).Adj (copy u) (copy v) at hadj
    rw [← hlift u, ← hlift v] at hadj
    exact SimpleGraph.map_adj_apply.mp hadj
  · intro u v huv
    change lift u = lift v at huv
    apply copy.injective
    change copy u = copy v
    rw [← hlift u, ← hlift v]
    exact congrArg embedding huv

end SimpleGraph
