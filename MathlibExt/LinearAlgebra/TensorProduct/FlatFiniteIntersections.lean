/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Finite intersections under flat scalar extension

The intersection of a finite family of subalgebras is the kernel of the linear map
into the product of their underlying module quotients. Tensoring with a flat algebra
preserves this kernel and commutes with the finite product without any finiteness
assumption on the coefficient algebra.
-/

@[expose] public section

open scoped TensorProduct

namespace Subalgebra

variable {R B A ι : Type*} [CommRing R] [CommRing B] [Algebra R B]
  [Ring A] [Algebra R A] [Module.Flat R B]

/-- Extending scalars along a flat coefficient algebra preserves finite intersections of
subalgebras, as an equality of the ranges of the actual tensor-algebra maps. -/
theorem range_tensorProduct_map_iInf_of_flat [Finite ι] (S : ι → Subalgebra R A) :
    (Algebra.TensorProduct.map (AlgHom.id B B) (⨅ i, S i).val).range =
      ⨅ i, (Algebra.TensorProduct.map (AlgHom.id B B) (S i).val).range := by
  classical
  let _ := Fintype.ofFinite ι
  let quotients (i : ι) := (S i).toSubmodule.mkQ
  let q := LinearMap.pi quotients
  let e := TensorProduct.piRight R R B (fun i ↦ A ⧸ (S i).toSubmodule)
  have hker : q.ker = (⨅ i, S i).toSubmodule := by
    rw [show q = LinearMap.pi quotients from rfl, LinearMap.ker_pi, Algebra.iInf_toSubmodule]
    simp only [quotients, Submodule.ker_mkQ]
  have hcomp :
      e.toLinearMap.comp (q.lTensor B) = LinearMap.pi (fun i ↦ (quotients i).lTensor B) := by
    apply TensorProduct.ext'
    intro b a
    funext i
    rfl
  have hrange := (LinearMap.exact_iff.mp (Module.Flat.lTensor_exact B q.exact_subtype_ker_map)).symm
  rw [hker] at hrange
  have hcomparison : (q.lTensor B).ker = (e.toLinearMap.comp (q.lTensor B)).ker := by
    rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr e.injective, Submodule.comap_bot]
  rw [hcomparison, hcomp, LinearMap.ker_pi] at hrange
  simp only [quotients, lTensor_mkQ] at hrange
  ext z
  rw [Algebra.mem_iInf]
  change z ∈ (((⨅ i, S i).toSubmodule).subtype.lTensor B).range ↔
    ∀ i, z ∈ ((S i).toSubmodule.subtype.lTensor B).range
  rw [hrange, Submodule.mem_iInf]

end Subalgebra
