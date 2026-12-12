/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.CompactCarriers
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Tests of compact carriers and local images -/

open CategoryTheory AlgebraicTopology Set

-- An actual nonzero global class on a noncompact space need not be locally nonzero everywhere.
example :
    let X := TopCat.of ℝ
    let V := ModuleCat.of ℤ ℤ
    ∃ a : ((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 0).obj V).obj X, a ≠ 0 ∧
      ∃ x : X, (singularHomologyPairQuotientMap (ModuleCat ℤ) V
        (TopPair.ofSubset ({x}ᶜ : Set X)) 0).hom a = 0 := by
  intro X V
  let e := asIso (X.singularHomology₀ε V)
  let a := e.inv.hom (1 : ℤ)
  refine ⟨a, e.symm.toLinearEquiv.map_ne_zero_iff.mpr one_ne_zero, ?_⟩
  obtain ⟨K, hK, hz⟩ := exists_compact_localImage_eq_zero V X 0 a
  obtain ⟨r, hr⟩ := (show IsCompact (K : Set ℝ) from hK).bddAbove
  exact ⟨r + 1, hz (r + 1) (fun h => (lt_add_one r).not_ge (hr h))⟩

-- For coefficients in a nontrivial ring, a freely generating local image cannot be zero.
example (R : Type) [CommRing R] [Nontrivial R] (X : TopCat.{0}) (n : ℕ)
    (a : ((singularHomologyFunctor.{0} (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj X)
    (h : ∀ x : X, Function.Bijective (fun r : R => r •
      (singularHomologyPairQuotientMap (ModuleCat R) (ModuleCat.of R R)
        (TopPair.ofSubset ({x}ᶜ : Set X)) n).hom a)) : CompactSpace X := by
  apply compactSpace_of_nonzero_localImage (ModuleCat.of R R) X n a
  intro x hx
  apply (zero_ne_one : (0 : R) ≠ 1)
  apply (h x).injective
  simp [hx]
