/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Conformal diagram of Minkowski space -/

open Set Real
open scoped ContDiff

namespace WantedExt.Physics

/-- In signature `(-,+,+,+)`, Minkowski space in polar coordinates with `r > 0` is conformal
to the Einstein static diamond `0 < R < π`, `|T| + R < π`. The prescribed map uses
`p = arctan (t + r)`, `q = arctan (t - r)`, `T = p + q` and `R = p - q`.
Its diffeomorphism property is stated as a bijection between open sets with the displayed
two-sided inverse and smoothness of both maps.

The round metric on the unit sphere in `EuclideanSpace ℝ (Fin 3)` is the ambient inner product
on vectors perpendicular to the sphere point `w`. The bilinear forms `η` and `ĝ` retain this
angular term. For `H (x, w) = (F x, w)`, the pullback of `ĝ` is `Ω² η`: the derivative of `F`
acts on the time and radial components, and the angular components are unchanged.

The factor `Ω = 2 * cos p * cos q` extends as `Ωbar (T, R) = cos T + cos R`. Its zero locus
in the closed diamond is the union of the two open null-infinity segments and the three
points representing future and past timelike infinity and spatial infinity. The three vertices
are points of the two-dimensional diagram. Infinity is this zero locus, not the whole
topological boundary of the diamond: the edge `R = 0`, `|T| < π` also lies in the closure
but represents the excluded polar axis (`r = 0`) and is not part of infinity. On the open
null-infinity segments, the differential of `Ωbar` is nonzero.

Sources: R. Penrose, "Asymptotic properties of fields and space-times", Physical Review Letters
10 (1963), 66–68, https://doi.org/10.1103/PhysRevLett.10.66;
S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University
Press (1973), Chapter 5, https://doi.org/10.1017/CBO9780511524646;
D. Tong, *General Relativity* (2019), Section 4.4.2,
https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf: (4.36)–(4.37) and Figure 25 give the compactified
null coordinates, the rescaled Minkowski metric and its diagram; (4.39) gives the round
three-sphere metric. These equations do not state the nonvanishing of the differential of
`Ωbar` on the open null edges. -/
public theorem_wanted minkowski_conformalDiagram :
    let S : Set (ℝ × ℝ) := {x | 0 < x.2}
    let D : Set (ℝ × ℝ) := {y | 0 < y.2 ∧ y.2 < π ∧ |y.1| + y.2 < π}
    let F : (ℝ × ℝ) → ℝ × ℝ := fun x =>
      (arctan (x.1 + x.2) + arctan (x.1 - x.2),
        arctan (x.1 + x.2) - arctan (x.1 - x.2))
    let G : (ℝ × ℝ) → ℝ × ℝ := fun y =>
      ((tan ((y.1 + y.2) / 2) + tan ((y.1 - y.2) / 2)) / 2,
        (tan ((y.1 + y.2) / 2) - tan ((y.1 - y.2) / 2)) / 2)
    let Ω : (ℝ × ℝ) → ℝ := fun x =>
      2 * cos (arctan (x.1 + x.2)) * cos (arctan (x.1 - x.2))
    let Ωbar : (ℝ × ℝ) → ℝ := fun y => cos y.1 + cos y.2
    let η : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) →
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x u v a b => -u.1 * v.1 + u.2 * v.2 + x.2 ^ 2 * inner ℝ a b
    let ĝ : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) →
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun y u v a b => -u.1 * v.1 + u.2 * v.2 + sin y.2 ^ 2 * inner ℝ a b
    let Iplus : Set (ℝ × ℝ) := {y | y.1 + y.2 = π ∧ 0 < y.2 ∧ y.2 < π}
    let Iminus : Set (ℝ × ℝ) := {y | y.2 - y.1 = π ∧ 0 < y.2 ∧ y.2 < π}
    (IsOpen S ∧ IsOpen D ∧ BijOn F S D ∧ InvOn G F S D ∧
      ContDiffOn ℝ ∞ F S ∧ ContDiffOn ℝ ∞ G D) ∧
    (∀ x ∈ S, 0 < Ω x ∧ Ωbar (F x) = Ω x) ∧
    (∀ y ∈ D, 0 < Ωbar y) ∧
    (∀ x ∈ S, ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ u v : ℝ × ℝ, ∀ a b : EuclideanSpace ℝ (Fin 3),
        inner ℝ w a = 0 → inner ℝ w b = 0 →
        η x u v a b = (Ω x ^ 2)⁻¹ *
          ĝ (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) a b) ∧
    Continuous Ωbar ∧
    closure D = {y | 0 ≤ y.2 ∧ |y.1| + y.2 ≤ π} ∧
    (∀ y ∈ closure D, Ωbar y = 0 ↔ |y.1| + y.2 = π) ∧
    (∀ y, y.2 = 0 → |y.1| < π → y ∈ closure D ∧ Ωbar y ≠ 0) ∧
    {y ∈ closure D | Ωbar y = 0} =
      Iplus ∪ Iminus ∪ {((π, 0) : ℝ × ℝ), (-π, 0), (0, π)} ∧
    (∀ y ∈ Iplus ∪ Iminus, fderiv ℝ Ωbar y ≠ 0)

end WantedExt.Physics
