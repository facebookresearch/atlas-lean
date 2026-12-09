/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.HierarchicalEqualityDeterminization

/-!
# Tests for finite-depth hierarchical equality atoms and multi-register determinization

Unit tests exercising `hierEqStructure`, `homogeneous_hierEqStructure`,
`hasSubsupports_hierEqStructure`, `dclSystem_hierEq`,
`draRecognizable_iff_orbitFinite_nerodeClass_hierEq`, `nra_and_coNra_imp_dra_hierEq_nat`, and
`draRecognizable_iff_nra_and_coNra_hierEq` across depths `d = 0, 1, 2, 3` and arbitrary `d : ℕ`.
-/

namespace Cslib.Automata.Register.HierarchicalEqualityAtomsTests

open Cslib.Nominal Cslib.Language Cslib.Automata.Register

/-- Homogeneity and exact subsupports across depths `d = 0, 1, 2, 3`. -/
example :
    (Homogeneous (hierEqStructure ℕ 0) ∧
      HasSubsupports (RelAut (hierEqStructure ℕ 0)) (HierAtom ℕ 0)) ∧
    (Homogeneous (hierEqStructure ℕ 1) ∧
      HasSubsupports (RelAut (hierEqStructure ℕ 1)) (HierAtom ℕ 1)) ∧
    (Homogeneous (hierEqStructure ℕ 3) ∧
      HasSubsupports (RelAut (hierEqStructure ℕ 3)) (HierAtom ℕ 3)) :=
  ⟨⟨homogeneous_hierEqStructure ℕ 0, hasSubsupports_hierEqStructure ℕ 0⟩,
   ⟨homogeneous_hierEqStructure ℕ 1, hasSubsupports_hierEqStructure ℕ 1⟩,
   ⟨homogeneous_hierEqStructure ℕ 3, hasSubsupports_hierEqStructure ℕ 3⟩⟩

/-- Theorem 3 (`draRecognizable_iff_orbitFinite_nerodeClass_hierEq`) at depth `d = 0` and `d = 3`.
-/
example {L₀ : Language (Bool × HierAtom ℕ 0)}
    (hL₀ : IsEquivariantLang (RelAut (hierEqStructure ℕ 0)) L₀)
    {L₃ : Language (Bool × HierAtom ℕ 3)}
    (hL₃ : IsEquivariantLang (RelAut (hierEqStructure ℕ 3)) L₃) :
    (IsDRARecognizable (hierEqStructure ℕ 0) L₀ ↔
      OrbitFinite (RelAut (hierEqStructure ℕ 0)) (HierAtom ℕ 0)
        (Set.univ : Set (DataNerodeClass L₀ hL₀))) ∧
    (IsDRARecognizable (hierEqStructure ℕ 3) L₃ ↔
      OrbitFinite (RelAut (hierEqStructure ℕ 3)) (HierAtom ℕ 3)
        (Set.univ : Set (DataNerodeClass L₃ hL₃))) :=
  ⟨draRecognizable_iff_orbitFinite_nerodeClass_hierEq hL₀,
   draRecognizable_iff_orbitFinite_nerodeClass_hierEq hL₃⟩

/-- At depth `d = 2` (`(ℕ³, =₁, =₂, =)`), complementary multi-register NRAs determinize. -/
example (L : Language (Bool × HierAtom ℕ 2))
    (hL : IsNRARecognizable (hierEqStructure ℕ 2) L)
    (hLc : IsNRARecognizable (hierEqStructure ℕ 2) Lᶜ) :
    IsDRARecognizable (hierEqStructure ℕ 2) L ∧
      IsDRARecognizable (hierEqStructure ℕ 2) Lᶜ :=
  nra_and_coNra_imp_dra_hierEq_nat 2 hL hLc

/-- At arbitrary finite depth `d`, `DRA = NRA ∩ co-NRA` holds as a two-way equivalence. -/
example (d : ℕ) (L : Language (Unit × HierAtom ℕ d)) :
    IsDRARecognizable (hierEqStructure ℕ d) L ↔
      IsNRARecognizable (hierEqStructure ℕ d) L ∧
        IsNRARecognizable (hierEqStructure ℕ d) Lᶜ :=
  draRecognizable_iff_nra_and_coNra_hierEq

/-- At depth `d = 2`, the closure of the leaf `(1, (2, 3))` in `HierImag ℕ 2` has size 3 (the top
class of `1`, the class of `(1, 2)`, and the leaf). -/
example :
    ((dclSystem_hierEq ℕ 2).dcl (hierLeaf (d := 2) ((1 : ℕ), ((2 : ℕ), (3 : ℕ))))).card = 3 := by
  dsimp only [dclSystem_hierEq, hierLeaf]
  decide

end Cslib.Automata.Register.HierarchicalEqualityAtomsTests
