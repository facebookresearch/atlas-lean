/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TheIdealLatticeAndCompositionFlagsOfAPrimeConductorFiber

open NumberField MetaMathlibExt Ideal
open scoped NumberField

example {K : Type} [Field K] [NumberField K]
    (B : Module.Basis (Fin 4) ℤ (𝓞 K)) (h : B 0 = 1) :
    let O := orderOfConductor K 2
    Nat.card (Flag (Ideal (O ⧸ span {(2:O)}))) = 21 := by
  obtain ⟨_,_,_,_,_,_,_,C⟩ :=
    the_ideal_lattice_and_composition_flags_of_a_prime_conductor_fiber.{0,0} 2 3 B h
  exact (C rfl rfl).2
