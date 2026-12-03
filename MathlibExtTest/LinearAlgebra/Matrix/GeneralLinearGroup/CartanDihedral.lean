/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.CartanDihedral

open Matrix Matrix.GeneralLinearGroup

#check @exists_isCartanSubgroup_le_normalizer_of_dihedral
#check @not_le_of_dihedral
#check @isCyclic_map_units
#check @exists_isCartanSubgroup_le_normalizer_and_not_le_of_dihedral_zmod

-- Over a finite field the image in `PGL₂` of `C_s` is cyclic.
example (F : Type*) [Field F] [Finite F] :
    IsCyclic ((splitCartan F).map (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) F)))) := by
  rw [splitCartan_eq_units]
  exact isCyclic_map_units (isCartanSubalgebra_diagonalSubalgebra F)
