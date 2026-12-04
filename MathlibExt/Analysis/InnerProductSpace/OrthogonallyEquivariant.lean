/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Orthogonally equivariant vector functions

An orthogonally equivariant function of a family of vectors takes values in their span in a
finite-dimensional real inner product space.

The proof is copied from this repository's formalization of Villar, Hogg, Storey-Fisher, Yao,
and Blum-Smith's paper *Scalars are universal: Equivariant machine learning, structured like
classical physics* (arXiv:2106.06610v4, Lemma 3),
`FormalizedPapers/LinearAlgebra/VillarEtAl2021/EquivariantSpan/Main.lean`.
-/

/-- A vector-valued function of a family of vectors is orthogonally equivariant if applying any
linear isometry equivalence to each input applies the same equivalence to the output. -/
@[expose] public def OrthogonallyEquivariant {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : (ι → E) → E) : Prop :=
  ∀ Q : E ≃ₗᵢ[ℝ] E, Function.Semiconj h (fun v i => Q (v i)) Q

/-- In a finite-dimensional real inner product space, an orthogonally equivariant function takes
values in the span of its inputs. -/
public theorem OrthogonallyEquivariant.mem_span {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : (ι → E) → E} (hh : OrthogonallyEquivariant h) (v : ι → E) :
    h v ∈ Submodule.span ℝ (Set.range v) := by
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  -- Reflection in the span fixes every input, hence it fixes the output.
  have hfix : (fun i => S.reflection (v i)) = v :=
    funext fun i => Submodule.reflection_mem_subspace_eq_self
      (Submodule.subset_span (Set.mem_range_self i))
  have hh' : h (fun i => S.reflection (v i)) = S.reflection (h v) := hh S.reflection v
  rw [hfix] at hh'
  exact (Submodule.reflection_eq_self_iff (h v)).mp hh'.symm
