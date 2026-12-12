/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Grünbaum–Motzkin existence theorem for fullerenes

Every fullerene has exactly twelve pentagonal faces, and a fullerene with exactly `h` hexagonal
faces exists if and only if `h ≠ 1`; equivalently a fullerene with `n` vertices exists exactly
for `n = 20` and even `n ≥ 24`.

Fullerenes are the `FullereneGraph` structures of `BenzenoidFullereneModels`: planar, cubic,
`3`-connected graphs with their faces, all pentagons or hexagons.

Source: B. Grünbaum and T. S. Motzkin, *The Number of Hexagons and the Simplicity of Geodesics
on Certain Polyhedra*, Canadian Journal of Mathematics 15 (1963), 744–751,
https://doi.org/10.4153/cjm-1963-071-3.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- Grünbaum–Motzkin, part 1: every fullerene has `f₅ = 12` pentagonal faces,
`n = 20 + 2 h` vertices and `30 + 3 h` edges, where `h = f₆`.

Source: B. Grünbaum and T. S. Motzkin, Canadian Journal of Mathematics 15 (1963), 744–751,
https://doi.org/10.4153/cjm-1963-071-3. -/
public theorem_wanted grunbaumMotzkin_counts {V : Type*} (F : FullereneGraph V) :
    F.pentagonCount = 12 ∧ Nat.card V = 20 + 2 * F.hexagonCount ∧
      Nat.card F.graph.edgeSet = 30 + 3 * F.hexagonCount

/-- Grünbaum–Motzkin, part 2: for an integer `h ≥ 0` there is a fullerene with exactly `h`
hexagonal faces if and only if `h ≠ 1` (`h = 0` is the dodecahedron).

Source: B. Grünbaum and T. S. Motzkin, Canadian Journal of Mathematics 15 (1963), 744–751,
https://doi.org/10.4153/cjm-1963-071-3. -/
public theorem_wanted grunbaumMotzkin_existence (h : ℕ) :
    (∃ (V : Type) (F : FullereneGraph V), F.hexagonCount = h) ↔ h ≠ 1

/-- Grünbaum–Motzkin, vertex counts: a fullerene with `n` vertices exists exactly when `n = 20`
or `n` is even with `n ≥ 24`.

Source: B. Grünbaum and T. S. Motzkin, Canadian Journal of Mathematics 15 (1963), 744–751,
https://doi.org/10.4153/cjm-1963-071-3. -/
public theorem_wanted grunbaumMotzkin_vertexCount (n : ℕ) :
    (∃ (V : Type) (_ : FullereneGraph V), Nat.card V = n) ↔ n = 20 ∨ (Even n ∧ 24 ≤ n)

end WantedExt.Chemistry.BenzenoidsFullerenes
