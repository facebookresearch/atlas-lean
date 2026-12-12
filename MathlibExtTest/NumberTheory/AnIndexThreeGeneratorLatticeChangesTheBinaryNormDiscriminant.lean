/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AnIndexThreeGeneratorLatticeChangesTheBinaryNormDiscriminant

open MetaMathlibExt Ideal

example :
    let v : Set (Zsqrtd (-5)) := {⟨7, 0⟩, ⟨2, 3⟩}
    (Submodule.span ℤ v).toAddSubgroup.relIndex (span v).toAddSubgroup = 3 :=
  an_index_three_generator_lattice_changes_the_binary_norm_discriminant.2.2.2.1
