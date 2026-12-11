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
public import Mathlib.Data.EReal.Basic
public import MathlibExt.Analysis.ODE.LocalLyapunovCriteria

namespace WantedExt.Physics

open Filter
open scoped ContDiff

/-- **Control Lyapunov functions for control-affine systems.**
For `x' = f x + g x u` with unrestricted real controls, `f` and `g` are smooth and `f 0 = 0`.
These conditions hold on the whole state space for the global CLF and small control property,
and on the open domain `D` containing `0` for the exponentially stabilizing CLF.
The three predicates are recorded together with their defining equivalences.

States and controls use Euclidean norms. The matrix `g x` is represented by a continuous linear
map, and `a` and `b` are the Lie derivatives `L_f V` and `L_g V`. Global CLFs are smooth,
nonnegative, positive definite and radially unbounded. Their decrease condition is recorded both
as `L_g V = 0 → L_f V < 0` off the origin and as a strictly negative control infimum. The small
control property requires arbitrarily small controls uniformly near the origin. ES-CLFs require
only `C¹` regularity of `V` on an open domain containing the origin, positive constants and the
quadratic and decay bounds there. Ambient representatives may be arbitrary outside that domain.
Infima are taken in the extended reals to include the value `-∞` for unbounded control directions.

Source: E. D. Sontag, *A 'Universal' Construction of Artstein's Theorem on Nonlinear
Stabilization*, Systems & Control Letters 13 (1989), 117–123, §§1–2: global CLFs and the
small control property. doi:10.1016/0167-6911(89)90028-5.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer, 1998, §5.9, (5.52)–(5.54): the two decrease tests and the small control
property. doi:10.1007/978-1-4612-0577-7.

Source: A. D. Ames, X. Xu, J. W. Grizzle and P. Tabuada, *Control Barrier Function Based
Quadratic Programs for Safety Critical Systems*, IEEE TAC 62 (2017), 3861–3876, §IV-A
(arXiv:1609.06408v2, Definition 6, (30)–(31)). Here the controlled coordinate is the whole
state, the input set is all of Euclidean control space, and the three positive constants are
given. doi:10.1109/TAC.2016.2638961. -/
public def_wanted controlLyapunovFunction_definitions (n m : ℕ) :
    let X := EuclideanSpace ℝ (Fin n)
    let U := EuclideanSpace ℝ (Fin m)
    let P := (X → X) → (X → U →L[ℝ] X) → (X → ℝ) → Prop
    let Q := Set X → (X → X) → (X → U →L[ℝ] X) → ℝ → ℝ → ℝ → (X → ℝ) → Prop
    let a := fun (f : X → X) (V : X → ℝ) (x : X) => fderiv ℝ V x (f x)
    let b := fun (g : X → U →L[ℝ] X) (V : X → ℝ) (x : X) =>
      (fderiv ℝ V x).comp (g x)
    let globalSystem := fun (f : X → X) (g : X → U →L[ℝ] X) =>
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ f 0 = 0
    let positiveProper := fun (V : X → ℝ) =>
      ContDiff ℝ ∞ V ∧ (∀ x, 0 ≤ V x) ∧ V 0 = 0 ∧
      (∀ x, x ≠ 0 → 0 < V x) ∧
      Tendsto V (comap (fun x : X => ‖x‖) atTop) atTop
    { predicates : P × P × Q //
      let IsCLF := predicates.1
      let HasSCP := predicates.2.1
      let IsESCLF := predicates.2.2
      (∀ f g V, IsCLF f g V ↔
        globalSystem f g ∧ positiveProper V ∧
          ∀ x : X, x ≠ 0 → b g V x = 0 → a f V x < 0) ∧
      (∀ f g V, IsCLF f g V ↔
        globalSystem f g ∧ positiveProper V ∧
          ∀ x : X, x ≠ 0 →
            (⨅ u : U, ((a f V x + b g V x u : ℝ) : EReal)) < 0) ∧
      (∀ f g V, HasSCP f g V ↔
        IsCLF f g V ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x : X, 0 < ‖x‖ → ‖x‖ < δ →
            ∃ u : U, ‖u‖ < ε ∧ a f V x + b g V x u < 0) ∧
      (∀ D f g c₁ c₂ c₃ V, IsESCLF D f g c₁ c₂ c₃ V ↔
        IsOpen D ∧ (0 : X) ∈ D ∧ ContDiffOn ℝ ∞ f D ∧ ContDiffOn ℝ ∞ g D ∧
          f 0 = 0 ∧ ContDiffOn ℝ 1 V D ∧ (∀ x ∈ D, 0 ≤ V x) ∧
          0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
          ∀ x ∈ D, c₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ 2 ∧
            (⨅ u : U, ((a f V x + b g V x u : ℝ) : EReal)) ≤
              ((-c₃ * V x : ℝ) : EReal)) }

end WantedExt.Physics
