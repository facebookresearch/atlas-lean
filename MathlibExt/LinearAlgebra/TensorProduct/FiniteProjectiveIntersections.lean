/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteFactor
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Flat.Basic

/-!
# Intersections under finite-projective scalar extension

An intersection is the kernel of the map to the product of the individual quotients.
A finite projective tensor factor preserves this kernel and commutes with that product.
Consequently the image of the tensor of an intersection is the intersection of the
individual tensor images, both for submodules and for subalgebras.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Submodule

variable {R B M ι : Type*} [CommRing R] [AddCommGroup B] [Module R B]
  [AddCommGroup M] [Module R M] [Module.Finite R B] [Module.Projective R B]

/-- Tensoring by a finite projective module sends an arbitrary intersection of submodules
to the intersection of their tensor images in the ambient tensor product. -/
theorem range_lTensor_iInf (S : ι → Submodule R M) :
    (((⨅ i, S i).subtype).lTensor B).range = ⨅ i, ((S i).subtype.lTensor B).range := by
  let q := LinearMap.pi fun i ↦ (S i).mkQ
  let e := TensorProduct.piRightFiniteFactor R (fun i ↦ M ⧸ S i) B
  have hq : q.ker = ⨅ i, S i := by
    rw [show q = LinearMap.pi (fun i ↦ (S i).mkQ) from rfl, LinearMap.ker_pi]
    simp only [Submodule.ker_mkQ]
  have hc : e.toLinearMap.comp (q.lTensor B) = LinearMap.pi (fun i ↦ ((S i).mkQ).lTensor B) := by
    apply TensorProduct.ext'
    intro b x
    funext i
    rfl
  have he : e.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
  calc
    _ = (q.lTensor B).ker := by
      rw [← hq]
      exact (LinearMap.exact_iff.mp (Module.Flat.lTensor_exact B q.exact_subtype_ker_map)).symm
    _ = (e.toLinearMap.comp (q.lTensor B)).ker := by
      rw [LinearMap.ker_comp, he, Submodule.comap_bot]
    _ = _ := by
      rw [hc, LinearMap.ker_pi]
      simp only [lTensor_mkQ]

end Submodule

namespace Subalgebra

variable {R B A ι : Type*} [CommRing R] [CommRing B] [Algebra R B]
  [Ring A] [Algebra R A] [Module.Finite R B] [Module.Projective R B]

/-- In the actual tensor algebra, extension along a finite projective coefficient algebra
preserves arbitrary intersections of subalgebras, as an equality of algebra homomorphism ranges. -/
theorem range_tensorProduct_map_iInf (S : ι → Subalgebra R A) :
    (Algebra.TensorProduct.map (AlgHom.id B B) (⨅ i, S i).val).range =
      ⨅ i, (Algebra.TensorProduct.map (AlgHom.id B B) (S i).val).range := by
  have h := Submodule.range_lTensor_iInf (B := B) (fun i ↦ (S i).toSubmodule)
  rw [← Algebra.iInf_toSubmodule] at h
  ext z
  rw [Algebra.mem_iInf]
  change z ∈ (((⨅ i, S i).toSubmodule).subtype.lTensor B).range ↔
    ∀ i, z ∈ ((S i).toSubmodule.subtype.lTensor B).range
  rw [h, Submodule.mem_iInf]

end Subalgebra
