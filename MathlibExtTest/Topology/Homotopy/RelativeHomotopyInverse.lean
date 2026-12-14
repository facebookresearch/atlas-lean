/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.RelativeHomotopyInverse
import Mathlib.Topology.Homotopy.Contractible

/-!
# Tests of homotopy inverses relative to a subspace
-/

open Set ContinuousMap
open scoped unitInterval

namespace MathlibExtTest.RelativeHomotopyInverse

universe u

variable {X : Type u} [TopologicalSpace X]

-- In an indiscrete space, even a constant map can be an ordinary homotopy inverse of the
-- identity. Relative to the whole space the replacement must be the identity instead.
private def idWithConstantInverse [IndiscreteTopology X] (b : X) : HomotopyEquiv X X where
  toFun := ContinuousMap.id X
  invFun := const X b
  left_inv := homotopic_of_indiscrete _ _
  right_inv := homotopic_of_indiscrete _ _

example [IndiscreteTopology X] (a b : X) (hab : a ≠ b) :
    let F := idWithConstantInverse b
    ∃ g : C(X, X), g a ≠ F.invFun a ∧
      (g.comp F.toFun).HomotopicRel (ContinuousMap.id X) univ ∧
      (F.toFun.comp g).HomotopicRel (ContinuousMap.id X) univ := by
  let F := idWithConstantInverse b
  have hU : (univ : Set X).HasHomotopyExtensionProperty.{u, u} := by
    intro Y _ f h h₀
    exact ⟨⟨fun p ↦ h (p.1, ⟨p.2, mem_univ _⟩), by fun_prop⟩,
      fun x ↦ h₀ ⟨x, mem_univ _⟩, fun _ _ ↦ rfl⟩
  obtain ⟨g, hg, hgf, hfg⟩ :=
    hU.exists_homotopyInverse_rel hU (Homeomorph.refl _) F (fun _ ↦ rfl)
  have he : g a = a := hg ⟨a, mem_univ _⟩
  exact ⟨g, fun h ↦ hab (he.symm.trans h), hgf, hfg⟩

-- The final stage has image exactly A; every point of A stays fixed for the entire deformation.
example (A : Set X) (hA : A.HasHomotopyExtensionProperty.{u, u}) (F : HomotopyEquiv A X)
    (hf : F.toFun = subtypeVal A) :
    ∃ (r : C(X, A)) (H : (ContinuousMap.id X).Homotopy ((subtypeVal A).comp r)),
      range (fun x ↦ H (1, x)) = A ∧ ∀ t (a : A), H (t, a.val) = a.val := by
  obtain ⟨r, hr, ⟨H⟩⟩ := hA.exists_deformationRetraction F hf
  refine ⟨r, H.toHomotopy, ?_, fun t a ↦ H.eq_fst t a.2⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change H.toHomotopy (1, x) ∈ A
    rw [H.toHomotopy.apply_one]; exact (r x).2
  · intro hy
    exact ⟨y, (H.toHomotopy.apply_one y).trans (congrArg Subtype.val (hr ⟨y, hy⟩))⟩

end MathlibExtTest.RelativeHomotopyInverse
