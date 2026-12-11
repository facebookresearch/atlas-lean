/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.StablePhylogeneticNetworks

open DAGUnfolding StablePhylogenetics

-- Even a fold with parallel arcs has no adjacent reticulations.
example {X : Type*} (t : Shape (Option X)) : (foldCanonical t).Compressed :=
  fun _ => ⟨PEmpty.elim⟩
