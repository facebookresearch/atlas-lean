/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Monad.AdjunctionBarContraction
public import MathlibExtTest.CategoryTheory.Monad.BarEilenbergMoore

/-!
# A strict retraction of the forgotten option-algebra bar

The free-forgetful option adjunction has the monad unit as its forgotten augmentation
section. The actual augmentation is getD false; its section is Some. The retraction identity
holds, while the reverse composite changes None to Some false. The higher extra degeneracy
inserts the outer Some, preserving the inner None.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Monad.AdjunctionBarContraction
open MathlibExtTest.CategoryTheory.Monad.BarEilenbergMoore

namespace MathlibExtTest.CategoryTheory.Monad.AdjunctionBarContractionClients

example : (extra T.adj alg).s' true = some true := by
  rw [extra_section]; rfl
example : (extra T.adj alg).s' false = some false := by
  rw [extra_section]; rfl

example : (forgotten T.adj alg).hom.app (Opposite.op (SimplexCategory.mk 0))
    (none : Option Bool) = false := by
  rw [forgotten_augmentation]; rfl

example : (forgotten T.adj alg).hom.app (Opposite.op (SimplexCategory.mk 0))
    ((extra T.adj alg).s' true) = true := by
  rw [extra_section, forgotten_augmentation]; rfl

example : (extra T.adj alg).s'
    ((forgotten T.adj alg).hom.app (Opposite.op (SimplexCategory.mk 0))
      (none : Option Bool)) = some false := by
  rw [extra_section, forgotten_augmentation]; rfl

example : (extra T.adj alg).s'
    ((forgotten T.adj alg).hom.app (Opposite.op (SimplexCategory.mk 0))
      (none : Option Bool)) ≠ none := by
  change (some false : Option Bool) ≠ none
  decide

example : (extra T.adj alg).s 0 (none : Option Bool) = some none := rfl

end MathlibExtTest.CategoryTheory.Monad.AdjunctionBarContractionClients
