/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Dynamics.PoincareBendixson

@[expose] public section

namespace WantedExt.Dynamics.StrictlyCompetitivePlanarWanted

open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics

/-- **Strictly competitive planar systems.** Consider the planar system `ẋ = f(x, y)`,
`ẏ = g(x, y)` for a `C¹` vector field `F = (f, g)` on an open set `M ⊆ ℝ²` (the plane
`Plane`). `F` is *strictly competitive* on `M` when the rate of each coordinate has a
strictly negative partial derivative with respect to the other coordinate at every point
of `M`: `∂f/∂y < 0` and `∂g/∂x < 0` on `M`. In coordinates, writing `G` for `F` viewed as
a map `(Fin 2 → ℝ) → (Fin 2 → ℝ)`, this is `jacobianMatrix G p 0 1 < 0` and
`jacobianMatrix G p 1 0 < 0` for every `p ∈ M`. This is the predicate `P` on vector
fields and sets characterized by: `P F M` holds if and only if `M` is open, `F` is `C¹`
on `M`, and both off-diagonal Jacobian entries of the coordinate map `G` are strictly
negative at every point of `M`.

Sources: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS
Graduate Studies in Mathematics 140, author's preliminary version, §7.1, p. 213, (7.16)
and (7.18); §6.2, p. 188, standing hypotheses following (6.7),
https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=224. -/
public def_wanted strictlyCompetitive :
    {P : (Plane → Plane) → Set Plane → Prop //
      ∀ F M, P F M ↔
        (IsOpen M ∧ ContDiffOn ℝ 1 F M ∧
          ∀ p ∈ M, let G : (Fin 2 → ℝ) → Fin 2 → ℝ :=
            fun x => ↑(F (WithLp.toLp 2 x));
            MetaMathlibExt.jacobianMatrix G (↑p) 0 1 < 0 ∧
              MetaMathlibExt.jacobianMatrix G (↑p) 1 0 < 0)}

end WantedExt.Dynamics.StrictlyCompetitivePlanarWanted
