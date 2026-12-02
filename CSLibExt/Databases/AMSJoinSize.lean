/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.BagRelationalAlgebra

/-! # Join sizes and shared-sign sketches -/

@[expose] public section

namespace Cslib.Databases.BagRelation

/-- **Size under bag semantics.** The number of rows of a finite bag relation counting
multiplicities, rather than the number of distinct tuples. -/
noncomputable def totalMultiplicity {A D : Type*} {S : Finset A} (r : BagRelation D S) : ℕ :=
  r.sum fun _ m => m

end Cslib.Databases.BagRelation
