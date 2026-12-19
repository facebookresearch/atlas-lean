/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.PiScalarRange
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Finite.Defs

/-!
# Polynomial tensor products detect finite index types

Surjectivity of the native scalar-product tensor comparison descends
along any injective reindexing. The finite-span range criterion proves
this using a native extension of a family on the smaller index type.

For polynomial modules, an embedding of the natural numbers detects
failure on every infinite index type. On finite index types the native
`piScalarRight` isomorphism supplies surjectivity. Thus the comparison
for polynomial modules is surjective exactly for finite index types.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w z

namespace TensorProduct

section Reindexing

variable (R : Type u) [CommSemiring R] (M : Type v) [AddCommMonoid M] [Module R M]
    {ι : Type w} {κ : Type z}

/-- Surjectivity of the native scalar-product comparison descends along injective indices. -/
theorem piScalarRightHom_surjective_of_index_embedding (e : κ ↪ ι)
    (h : Function.Surjective (piScalarRightHom R R M ι)) :
    Function.Surjective (piScalarRightHom R R M κ) := by
  classical
  intro f
  let g : ι → M := Function.extend e f (fun _ => 0)
  obtain ⟨s, hs⟩ := (piScalarRightHom_mem_range_iff R M ι g).1 (h g)
  apply (piScalarRightHom_mem_range_iff R M κ f).2
  refine ⟨s, fun i => ?_⟩
  have hgi : g (e i) = f i := e.injective.extend_apply f (fun _ => 0) i
  simpa only [hgi] using hs (e i)

end Reindexing

section Polynomial

variable (R : Type u) [CommSemiring R] [Nontrivial R] (ι : Type w)

/-- Polynomial tensoring fails to cover scalar-product families on every infinite index type. -/
theorem polynomial_piScalarRightHom_not_surjective_of_infinite [Infinite ι] :
    ¬ Function.Surjective (piScalarRightHom R R (Polynomial R) ι) := by
  intro h
  exact polynomial_piScalarRightHom_not_surjective R
    (piScalarRightHom_surjective_of_index_embedding R (Polynomial R)
      (Infinite.natEmbedding ι) h)

/-- The polynomial scalar-product comparison is onto exactly for finite index types. -/
theorem polynomial_piScalarRightHom_surjective_iff_finite :
    Function.Surjective (piScalarRightHom R R (Polynomial R) ι) ↔ Finite ι := by
  classical
  constructor
  · intro h
    rcases finite_or_infinite ι with hι | hι
    · exact hι
    · letI : Infinite ι := hι
      exact False.elim (polynomial_piScalarRightHom_not_surjective_of_infinite R ι h)
  · intro hι
    letI : Finite ι := hι
    letI : Fintype ι := Fintype.ofFinite ι
    simpa only [piScalarRight_apply] using
      (piScalarRight R R (Polynomial R) ι).surjective

end Polynomial

end TensorProduct
