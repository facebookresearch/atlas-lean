/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Continuous.OfDiscrete
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Rat
import Mathlib.FieldTheory.KrullTopology

/-!
# Discrete topological representations from group actions

The carrier of `TopRep.ofDiscrete` is discrete even when the underlying type has a topology of
its own: `{0}` is open in `TopRep.ofDiscrete ℤ G ℚ` but not in `ℚ`. The sign action of `ℤˣ` on
`ℤ` and multiplication by an integer test the action and the morphisms, and a Galois group
acting on a field gives an open set of elements fixing a point through
`TopRep.ofDiscrete_isOpen_setOf_smul_eq_iff`.
-/

open CategoryTheory

namespace MathlibExtTest.OfDiscrete

section Instances

variable (G : Type) [Monoid G] (V : Type) [AddCommGroup V] [DistribMulAction G V]

example : DiscreteTopology (TopRep.ofDiscrete ℤ G V) := inferInstance

example : IsTopologicalAddGroup (TopRep.ofDiscrete ℤ G V) := inferInstance

example (s : Set (TopRep.ofDiscrete ℤ G V)) : IsOpen s := isOpen_discrete s

example [DistribMulAction G ℚ] : IsOpen ({0} : Set (TopRep.ofDiscrete ℤ G ℚ)) :=
  isOpen_discrete _

example : ¬ IsOpen ({0} : Set ℚ) := not_isOpen_singleton 0

example (k : Type) [Ring k] [TopologicalSpace k] [DiscreteTopology k] [Module k V]
    [SMulCommClass G k V] (g : G) (v : V) : (TopRep.ofDiscrete k G V).ρ g v = g • v := by
  simp

end Instances

section Concrete

example : (TopRep.ofDiscrete ℤ ℤˣ ℤ).ρ (-1) (5 : ℤ) = (-5 : ℤ) := by simp

/-- Multiplication by an integer on a module with a distributive action, as a morphism. -/
def zsmulHom (G : Type) [Monoid G] (V : Type) [AddCommGroup V] [DistribMulAction G V] (m : ℤ) :
    TopRep.ofDiscrete ℤ G V ⟶ TopRep.ofDiscrete ℤ G V :=
  TopRep.ofDiscreteHom (m • LinearMap.id) fun g v => (smul_comm g m v).symm

example (m v : ℤ) : (zsmulHom ℤˣ ℤ m).hom v = m * v := by
  simp [zsmulHom]

example (G : Type) [Monoid G] (V : Type) [AddCommGroup V] [DistribMulAction G V] (m n : ℤ) :
    zsmulHom G V m ≫ zsmulHom G V n = zsmulHom G V (n * m) := by
  ext v
  exact (mul_smul n m v).symm

end Concrete

section Galois

variable (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]

example (σ : L ≃ₐ[K] L) (y : L) : (TopRep.ofDiscrete ℤ (L ≃ₐ[K] L) L).ρ σ y = σ y := by
  simp [AlgEquiv.smul_def]

example (y : L) : IsOpen {σ : L ≃ₐ[K] L | (TopRep.ofDiscrete ℤ (L ≃ₐ[K] L) L).ρ σ y = y} :=
  (TopRep.ofDiscrete_isOpen_setOf_smul_eq_iff ℤ (L ≃ₐ[K] L) L y).2
    (stabilizer_isOpen_of_isIntegral y)

end Galois

end MathlibExtTest.OfDiscrete
