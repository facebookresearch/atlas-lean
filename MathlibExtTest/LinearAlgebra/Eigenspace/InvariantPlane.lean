/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.Eigenspace.InvariantPlane

open Module Polynomial

namespace MathlibExtTest.LinearAlgebra.Eigenspace.InvariantPlane

-- The real case does not require any real eigenvalue.
example {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : End ℝ V) (hd : 2 ≤ finrank ℝ V) :
    ∃ U : Submodule ℝ V, U ≤ U.comap T ∧ finrank ℝ U = 2 :=
  T.exists_invariant_plane_of_irreducible_natDegree_le_two (fun _ hp ↦ hp.natDegree_le_two) hd

-- Over the complex numbers every irreducible factor has degree one.
example {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : End ℂ V) (hd : 2 ≤ finrank ℂ V) :
    ∃ U : Submodule ℂ V, U ≤ U.comap T ∧ finrank ℂ U = 2 := by
  apply T.exists_invariant_plane_of_irreducible_natDegree_le_two _ hd
  intro p hp
  rw [(IsAlgClosed.splits p).natDegree_eq_one_of_irreducible hp]
  decide

end MathlibExtTest.LinearAlgebra.Eigenspace.InvariantPlane
