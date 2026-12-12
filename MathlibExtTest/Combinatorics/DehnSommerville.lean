/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.DehnSommerville

/-!
# Tests for the Dehn–Sommerville equations

Usage of `dehn_sommerville` on simplicial spheres of fixed and arbitrary dimension, and of the
Euler relations of their vertex schemes.
-/

@[expose] public section

namespace MathlibExtTest.DehnSommerville

open MathlibExt.Combinatorics.SimplicialSphereShared
open MathlibExt.Combinatorics.DehnSommervilleWanted.Combinatorics.DehnSommerville

/-- For a simplicial `2`-sphere, `h₁ = h₂`. -/
example (X : FiniteSimplicialSphere 3) : hVector X 1 = hVector X 2 :=
  dehn_sommerville X (by norm_num)

/-- For every simplicial `(d - 1)`-sphere, `h₀ = h_d`. -/
example {d : ℕ} (X : FiniteSimplicialSphere d) : hVector X 0 = hVector X d := by
  simpa using dehn_sommerville X (Nat.zero_le d)

/-- The vertex scheme of a simplicial `m`-sphere is Eulerian of rank `m + 2`. -/
example {m : ℕ} (X : FiniteSimplicialSphere (m + 1)) :
    MathlibExt.Combinatorics.EulerianComplex.IsEulerian
      (MathlibExt.Combinatorics.VertexScheme.vertexScheme X.K) (m + 1) :=
  MathlibExt.Combinatorics.DehnSommerville.isEulerian_vertexScheme X

end MathlibExtTest.DehnSommerville
