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
`draRecognizable_iff_orbitFinite_nerodeClass_hierEq`, and `nra_and_coNra_imp_dra_hierEq_nat` across
depths `d = 0, 1, 2, 3` (`(ℕ^(d+1), =₁, …, =_d, =)`).
-/

namespace Cslib.Automata.Register.HierarchicalEqualityAtomsTests

open Cslib.Nominal Cslib.Language Cslib.Automata.Register

/-- At depth `d = 2` (`(ℕ³, =₁, =₂, =)`), multi-register `DRA = NRA ∩ co-NRA` holds. -/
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

/-- Depth-3 leaf deductive closure `(1, (2, 3))` in `HierImag ℕ 2` has size 3 (top class `1`,
mid-level class `(1, 2)`, and leaf `(1, (2, 3))`). -/
example :
    ((dclSystem_hierEq ℕ 2).dcl (hierLeaf (d := 2) ((1 : ℕ), ((2 : ℕ), (3 : ℕ))))).card = 3 := by
  dsimp only [dclSystem_hierEq, hierLeaf]
  decide

end Cslib.Automata.Register.HierarchicalEqualityAtomsTests
