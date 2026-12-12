/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.SpatialGraphModels

/-! # Simon's topological chirality of labeled `K₅` and `K₃,₃` -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- Simon: every tame embedding of `K₅` or `K₃,₃` with distinctly labeled vertices is
topologically chiral: no orientation-reversing homeomorphism preserves the image and fixes every
vertex.

Sources: J. Simon, *Topological chirality of certain molecules*, Topology 25 (1986), 229–235,
https://doi.org/10.1016/0040-9383(86)90041-8; E. Flapan, *When Topology Meets Chemistry*,
Cambridge University Press, 2000, https://doi.org/10.1017/cbo9780511626272. -/
public theorem_wanted simon_topological_chirality :
    (∀ f : SpatialGraph (⊤ : SimpleGraph (Fin 5)), ¬ f.IsAchiralLabeled) ∧
    ∀ f : SpatialGraph (completeBipartiteGraph (Fin 3) (Fin 3)), ¬ f.IsAchiralLabeled

end WantedExt.Chemistry.EnumerationTopology
