/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace MathlibExt.Combinatorics.StrongWeakLocalHyperbolicWanted

def testPoint (d : ℕ) (z : Fin d → ℂ) (t : ℝ) (v' u : EuclideanSpace ℝ (Fin d)) :
    Fin d → ℂ :=
  fun j => z j + ↑t * ↑(v' j) + Complex.I * ↑(u j)

def passesStrongTest (d : ℕ) (q : (Fin d → ℂ) → ℂ) (U : Set (Fin d → ℂ))
    (z : Fin d → ℂ) (v : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ (t : ℝ) (v' u : EuclideanSpace ℝ (Fin d)),
      0 < t → t < ε → ‖v' - v‖ ≤ ε → ‖u‖ ≤ ε →
        testPoint d z t v' u ∈ U ∧ q (testPoint d z t v' u) ≠ 0

def passesWeakTest (d : ℕ) (q : (Fin d → ℂ) → ℂ) (U : Set (Fin d → ℂ))
    (z : Fin d → ℂ) (v : EuclideanSpace ℝ (Fin d)) (M ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin d)),
      0 < t → t < ε → ‖u‖ ≤ ε → ‖u‖ ≤ M * t →
        testPoint d z t v u ∈ U ∧ q (testPoint d z t v u) ≠ 0

/-- **Strong and weak local hyperbolicity.** Let `q` be holomorphic on the open
neighbourhood `U` of its zero `z` in `ℂ^d`, with `1 ≤ d`, and let `v ∈ ℝ^d` be a
unit vector. A radius `ε > 0` passes the strong test when every point
`z + t * v' + Complex.I * u` with `0 < t < ε`, `‖v' - v‖ ≤ ε` and `‖u‖ ≤ ε`
lies in `U` and satisfies `q (z + t * v' + Complex.I * u) ≠ 0`. `P.1` holds when
some radius passes the strong test. `P.2.2` is the supremum of the passing radii,
`0` when there are none (`Real.sSup_empty`). `P.2.1` holds when, holding `v' = v`,
for every `M > 0` some radius `ε > 0` passes with the additional restriction
`‖u‖ ≤ M * t`. All norms are Euclidean norms.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer, _Analytic
Combinatorics in Several Variables_, expanded second edition (Cambridge
University Press, 2024), §11.2.3, Definition 11.23, printed p. 368.
[Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf). -/
public def_wanted strongWeakLocalHyperbolic (d : ℕ) (hd : 1 ≤ d)
    (q : (Fin d → ℂ) → ℂ) (U : Set (Fin d → ℂ)) (z : Fin d → ℂ)
    (v : EuclideanSpace ℝ (Fin d))
    (hU : IsOpen U) (hzU : z ∈ U) (hzero : q z = 0)
    (hq : DifferentiableOn ℂ q U) (hv : ‖v‖ = 1) :
    { P : Prop × Prop × ℝ //
      (P.1 ↔ ∃ ε : ℝ, passesStrongTest d q U z v ε) ∧
      (P.2.1 ↔ ∀ M : ℝ, 0 < M → ∃ ε : ℝ, passesWeakTest d q U z v M ε) ∧
      P.2.2 = sSup { ε : ℝ | passesStrongTest d q U z v ε } }

end MathlibExt.Combinatorics.StrongWeakLocalHyperbolicWanted
