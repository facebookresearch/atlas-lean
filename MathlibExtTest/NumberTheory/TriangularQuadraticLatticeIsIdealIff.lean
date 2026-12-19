/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TriangularQuadraticLatticeIsIdealIff

open MetaMathlibExt NumberField
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (e : Module.Basis (Fin 2) ℤ (𝓞 K))
    (h0 : e 0 = 1) (ω : 𝓞 K) (h1 : e 1 = ω) (M : Submodule ℤ (𝓞 K))
    (hM : ∀ z, z ∈ M ↔ ∃ k l : ℤ, z = (3 * k + 0 * l : ℤ) + (2 * l : ℤ) * ω) :
    ¬ ∃ I : Ideal (𝓞 K), ∀ z, z ∈ I ↔ z ∈ M := by
  intro H
  have h := (triangular_quadratic_lattice_is_ideal_iff e h0 ω h1 3 2 0 M hM).mp H
  exact (by decide : ¬ (2 : ℤ) ∣ 3) h.1

example {K : Type*} [Field K] [NumberField K] (e : Module.Basis (Fin 2) ℤ (𝓞 K))
    (h0 : e 0 = 1) (ω : 𝓞 K) (h1 : e 1 = ω) (M : Submodule ℤ (𝓞 K))
    (hM : ∀ z, z ∈ M ↔ ∃ k l : ℤ, z = (1 * k + 0 * l : ℤ) + (0 * l : ℤ) * ω) :
    ¬ ∃ I : Ideal (𝓞 K), ∀ z, z ∈ I ↔ z ∈ M := by
  intro H
  have h := (triangular_quadratic_lattice_is_ideal_iff e h0 ω h1 1 0 0 M hM).mp H
  exact (by decide : ¬ (0 : ℤ) ∣ 1) h.1

example {K : Type*} [Field K] [NumberField K] (e : Module.Basis (Fin 2) ℤ (𝓞 K))
    (h0 : e 0 = 1) (ω : 𝓞 K) (h1 : e 1 = ω) (M : Submodule ℤ (𝓞 K))
    (hM : ∀ z, z ∈ M ↔ ∃ k l : ℤ, z = (0 * k + 0 * l : ℤ) + (0 * l : ℤ) * ω) :
    ∃ I : Ideal (𝓞 K), ∀ z, z ∈ I ↔ z ∈ M :=
  (triangular_quadratic_lattice_is_ideal_iff e h0 ω h1 0 0 0 M hM).mpr
    ⟨dvd_refl 0, 0, by simp, by simp⟩
