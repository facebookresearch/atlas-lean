/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.Dowker
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # Boundary tests for Dowker complexes and persistence diagrams -/

open CategoryTheory CategoryTheory.Limits MetaMathlibExt MathlibExt.Topology.TDA

example {U V : Type*} (d : U → V → ℝ) (hd : ∀ u v, 0 ≤ d u v) {r : ℝ} (hr : r < 0) :
    dowkerComplex d r = ⊥ := by
  apply le_bot_iff.mp
  rintro σ ⟨⟨u, hu⟩, v, hv⟩
  exact (hr.not_ge ((hd u v).trans (hv u hu))).elim

example {U V : Type*} (d : U → V → ℝ) (r : ℝ) (u : U) (h : ∀ v, r < d u v) :
    ({u} : Finset U) ∉ dowkerComplex d r := by
  rintro ⟨_, v, hv⟩
  exact (h v).not_ge (hv u (Finset.mem_singleton_self u))

example (b : PersistenceBar) (hb : b.death = ⊤) : lifespan b = Set.Ici b.birth := by
  ext r
  simp [lifespan, hb]

-- The constant functor with values in the zero vector space (functions from the empty type).
example (F : Type) [Field F] (k : ℕ) :
    IsDegreeDiagram ((Functor.const ℝ).obj (ModuleCat.of F (Fin 0 → F))) k ∅ := by
  let b : Fin 0 → PersistenceBar := Fin.elim0
  refine ⟨0, b, (fun i => i.elim0), ?_, (fun i => i.elim0), ⟨?_⟩⟩
  · simp
  · exact {
      hom := 0
      inv := 0
      hom_inv_id := by ext r x; funext i; exact i.elim0
      inv_hom_id := by apply Sigma.hom_ext; intro i; exact i.elim0 }
