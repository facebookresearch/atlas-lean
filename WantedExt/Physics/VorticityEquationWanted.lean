/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.CrossProduct

namespace WantedExt.Physics

/-- Curl in the standard oriented coordinates of Euclidean three-space. -/
public noncomputable def euclideanCurl
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i =>
    fderiv ℝ f x (EuclideanSpace.single (i + 1) 1) (i + 2) -
      fderiv ℝ f x (EuclideanSpace.single (i + 2) 1) (i + 1)

/-- Divergence in the standard coordinates of Euclidean three-space. -/
public noncomputable def euclideanDivergence
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ f x (EuclideanSpace.single i 1) i

/-- On open spatial and time domains `U` and `J`, a jointly `C²` inviscid incompressible fluid
with constant density `ρ > 0`, pressure `p`, and conservative body-force potential `φ`, satisfying
Euler's momentum equation, has vorticity `Ω = curl v` satisfying
`∂ₜΩ + curl (Ω × v) = 0`, equivalently `∂ₜΩ + (v · ∇)Ω = (Ω · ∇)v`, and `div Ω = 0`.
If `Ω` vanishes throughout `U × J` and `U` is simply connected, each time slice has a `C²`
spatial potential `Φ` with `v = gradient Φ` and zero spatial Laplacian. The potential may depend
on time. Derivatives are ordinary ambient derivatives evaluated on the open domains.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books (2010), Section 40-2, Eqs. (40.6)–(40.9), Section 40-5,
Section 41-2, Eq. (41.17), and Section 41-3, Eq. (41.23); free online edition, California
Institute of Technology, https://www.feynmanlectures.caltech.edu/II_40.html and
https://www.feynmanlectures.caltech.edu/II_41.html. -/
public theorem_wanted vorticity_equation
    (U : Set (EuclideanSpace ℝ (Fin 3))) (J : Set ℝ)
    (hU : IsOpen U) (hJ : IsOpen J) (ρ : ℝ) (hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (hv : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => v z.1 z.2) (U ×ˢ J))
    (hp : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => p z.1 z.2) (U ×ˢ J))
    (hφ : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => φ z.1 z.2) (U ×ˢ J))
    (hEuler : ∀ x ∈ U, ∀ t ∈ J,
      fderiv ℝ (v x) t 1 + fderiv ℝ (fun y => v y t) x (v x t) =
        -(ρ⁻¹) • gradient (fun y => p y t) x - gradient (fun y => φ y t) x)
    (hIncompressible : ∀ x ∈ U, ∀ t ∈ J, euclideanDivergence (fun y => v y t) x = 0) :
    let Ω : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun x t => euclideanCurl (fun y => v y t) x
    (∀ x ∈ U, ∀ t ∈ J,
      (fderiv ℝ (Ω x) t 1 + euclideanCurl
        (fun y => WithLp.toLp 2 (crossProduct (Ω y t) (v y t))) x = 0) ∧
      (fderiv ℝ (Ω x) t 1 + fderiv ℝ (fun y => Ω y t) x (v x t) =
        fderiv ℝ (fun y => v y t) x (Ω x t)) ∧
      euclideanDivergence (fun y => Ω y t) x = 0) ∧
    ((∀ x ∈ U, ∀ t ∈ J, Ω x t = 0) → IsSimplyConnected U →
      ∀ t ∈ J, ∃ Φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffOn ℝ 2 Φ U ∧
        ∀ x ∈ U, v x t = gradient Φ x ∧ Laplacian.laplacian Φ x = 0)

end WantedExt.Physics
