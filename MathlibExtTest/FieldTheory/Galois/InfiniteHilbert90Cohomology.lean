/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Galois.InfiniteHilbert90Cohomology

#check @InfiniteGalois.subsingleton_continuousCohomology_one_unitsTopRep

-- With the discrete topology on `Lˣ`, degree-one continuous cohomology of `Gal(L/K)` with
-- coefficients in `Lˣ` vanishes; every class is zero.
example {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    let _ : TopologicalSpace (Additive Lˣ) := ⊥
    have _ : DiscreteTopology (Additive Lˣ) := ⟨rfl⟩
    ∀ c : (continuousCohomology 1
      (InfiniteGalois.unitsTopRep K L)).toModuleCat, c = 0 := by
  intro _ _ c
  have := InfiniteGalois.subsingleton_continuousCohomology_one_unitsTopRep K L
  exact Subsingleton.elim c 0
