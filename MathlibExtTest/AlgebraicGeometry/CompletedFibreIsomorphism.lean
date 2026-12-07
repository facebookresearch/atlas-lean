/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CompletedFibreIsomorphism

/-! # Tests for completed-fibre transport -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
open WantedExt.AlgebraicGeometry.MetrizedLineOperations

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))} {L M N : X.left.Modules}

-- The scalar is from the completed field; it need not lift to a regular section.
example (e : L ≅ M) (U : X.left.Opens) (s : Γ(L,U)) (p : Point K X)
    (hp : p.schemePoint ∈ U) (a : CompletedResidue K X p) :
    (lineFibreIso K X L M e).map p (a • evaluateSection K X L s p hp) =
      a • evaluateSection K X M (e.hom.app U s) p hp := by
  rw [map_smul, (lineFibreIso K X L M e).section_normalized]

-- The inverse sends the evaluated image section back to the original section.
example (e : L ≅ M) (U : X.left.Opens) (s : Γ(L,U)) (p : Point K X)
    (hp : p.schemePoint ∈ U) :
    ((lineFibreIso K X L M e).map p).symm (evaluateSection K X M (e.hom.app U s) p hp) =
      evaluateSection K X L s p hp := by
  rw [← (lineFibreIso K X L M e).section_normalized, LinearEquiv.symm_apply_apply]

-- Construct a second normalized family by composing the two equivalences, then use
-- uniqueness to compare the maps on arbitrary vectors, not only evaluated sections.
example (e : L ≅ M) (f : M ≅ N) (p : Point K X) (v : Fibre K X L p) :
    (lineFibreIso K X L N (e ≪≫ f)).map p v =
      (lineFibreIso K X M N f).map p ((lineFibreIso K X L M e).map p v) := by
  let E := lineFibreIso K X L M e
  let F := lineFibreIso K X M N f
  let composite : FibreIso K X L N (e ≪≫ f) :=
    { map := fun q ↦ (E.map q).trans (F.map q)
      section_normalized := fun U s q hq ↦ by
        change F.map q (E.map q _) = _
        rw [E.section_normalized, F.section_normalized]
        rfl }
  exact congrArg (fun D : FibreIso K X L N (e ≪≫ f) ↦ D.map p v)
    (Subsingleton.elim (lineFibreIso K X L N (e ≪≫ f)) composite)
