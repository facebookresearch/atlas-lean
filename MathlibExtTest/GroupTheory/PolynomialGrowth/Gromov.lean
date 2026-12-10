/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupGrowthGenerators
import MathlibExt.GroupTheory.PolynomialGrowth.Gromov
import MathlibExt.GroupTheory.VirtuallyNilpotentGrowth

open MathlibExt.GroupTheory.PolynomialGrowth MathlibExt.GroupTheory.PolynomialGrowthWanted

-- With the converse (Wolf, Bass), polynomial growth characterizes virtually nilpotent groups.
example {G ι : Type*} [Group G] [Finite ι] (P : Group.Generators G ι) :
    P.HasPolynomialGrowth ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H :=
  ⟨virtuallyNilpotent_of_hasPolynomialGrowth P, fun ⟨H, hH, hn⟩ =>
    hasPolynomialGrowth_of_virtuallyNilpotent P H hH hn⟩

-- The infinite cyclic group has a nilpotent subgroup of finite index.
example : ∃ H : Subgroup (Multiplicative ℤ), H.FiniteIndex ∧ Group.IsNilpotent H :=
  virtuallyNilpotent_of_hasPolynomialGrowth _ Group.Generators.hasPolynomialGrowth_intGenerators

-- Constants are Lipschitz harmonic, and so are left translates of Lipschitz harmonic functions.
example {G ι : Type*} [Group G] [Fintype ι] (P : Group.Generators G ι) (f : G → ℝ)
    (hf : f ∈ lipschitzHarmonic P) (g : G) (c : ℝ) :
    (fun x => f (g * x) + c) ∈ lipschitzHarmonic P :=
  (lipschitzHarmonic P).add_mem (comp_mul_left_mem_lipschitzHarmonic hf g)
    (const_mem_lipschitzHarmonic P c)

-- Translation acts on Lipschitz harmonic functions vanishing at the identity by isometries.
example {G ι : Type*} [Group G] [Fintype ι] (P : Group.Generators G ι) (g : G)
    (f : LipSpace P) : ‖translRep P g f‖ = ‖f‖ :=
  (translRep P g).norm_map f
