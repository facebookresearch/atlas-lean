/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Lattice.GapSVPAndSIVP

/-!
# Tests for the GapSVP and SIVP specifications

The three membership characterizations hold by definition, and the GapSVP promise is the union
of the yes and no inputs.
-/

namespace CSLibExtTest.Crypto.Lattice.GapSVPAndSIVP

open Cslib.Crypto.Lattice

example (b : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))) (d : ℝ) :
    (b, d) ∈ (gapSVPAndSIVP (fun _ => 1) (fun _ => le_rfl) 1 Nat.one_pos).1.gapSVPYes ↔
      ZLattice.firstMinimum (Submodule.span ℤ (Set.range b)) ≤ d :=
  Iff.rfl

example (b : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))) (d : ℝ) :
    (b, d) ∈ (gapSVPAndSIVP (fun _ => 1) (fun _ => le_rfl) 1 Nat.one_pos).1.gapSVPPromise ↔
      ZLattice.firstMinimum (Submodule.span ℤ (Set.range b)) ≤ d ∨
        1 * d < ZLattice.firstMinimum (Submodule.span ℤ (Set.range b)) :=
  Iff.rfl

end CSLibExtTest.Crypto.Lattice.GapSVPAndSIVP
