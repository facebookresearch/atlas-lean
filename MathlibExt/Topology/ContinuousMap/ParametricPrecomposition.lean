/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CompactOpen

/-!
# Precomposition with a locally compact family of maps

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Appendix, Proposition A.14, pp. 530–531, and Chapter 0,
  Exercise 13, p. 19. Page numbers here are printed pages.
-/

public section

open Set Filter Topology Function

namespace ContinuousMap

variable {P D X Y : Type*} [TopologicalSpace P] [TopologicalSpace D]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- **Precomposition varying over a locally compact parameter.**
Let $h:P\times D\to X$ be continuous and suppose $P$ is locally compact (each neighborhood
contains a compact neighborhood). Then $(p,f)\mapsto (d\mapsto f(h(p,d)))$ is continuous
from $P\times C(X, Y)$ to $C(D, Y)$ with the compact-open topologies. No local compactness
assumption is made on either $D$ or $X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, Proposition A.14(a,b), pp. 530–531, for evaluation with
locally compact source and for currying a jointly continuous map. The variable-precomposition
statement is derived here. -/
theorem continuous_precomp_family [LocallyCompactSpace P] (h : C(P × D, X)) :
    Continuous fun q : P × C(X, Y) => q.2.comp (h.curry q.1) := by
  rw [continuous_iff_continuousAt]; rintro ⟨p, f⟩
  apply tendsto_nhds_compactOpen.mpr
  intro K hK U hU hf
  have sub : {p} ×ˢ K ⊆ h ⁻¹' (f ⁻¹' U) := by
    rintro ⟨a, d⟩ ⟨ha, hd⟩; obtain rfl : a = p := ha; exact hf hd
  obtain ⟨V, W, ho, _, hpV, hKW, hprod⟩ := generalized_tube_lemma isCompact_singleton hK
    ((hU.preimage f.continuous).preimage h.continuous) sub
  obtain ⟨L, hL, hLV, hc⟩ := local_compact_nhds (ho.mem_nhds (hpV (mem_singleton p)))
  have hm : MapsTo f (h '' (L ×ˢ K)) U := by
    rintro _ ⟨⟨l, k⟩, ⟨hl, hk⟩, rfl⟩; exact hprod ⟨hLV hl, hKW hk⟩
  refine eventually_of_mem (prod_mem_nhds hL (eventually_mapsTo ((hc.prod hK).image h.continuous)
    hU hm)) ?_
  rintro ⟨s, g⟩ ⟨hs, hg⟩ d hd
  exact hg (mem_image_of_mem h (show (s, d) ∈ L ×ˢ K from ⟨hs, hd⟩))

end ContinuousMap
