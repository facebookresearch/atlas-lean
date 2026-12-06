/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.ImplicitRungeKutta

@[expose] public section

namespace MathlibExt.Analysis.ODE.ImplicitRungeKutta

/-- **Runge–Kutta method with a general Butcher tableau.** The real matrix, weights,
and independent nodes of `T` specify the stage-state equations and the update associated
with each solution in a real normed space. Explicit, implicit, diagonally implicit and
fully implicit methods are classified by triangularity. Forward substitution gives the
unique explicit stage solution for every real step size. Row-sum nodes identify the
original and autonomized stage solutions; consistency then identifies their updates.
The autonomous clock increment is the step size times the sum of the weights, so a
correct clock increment at a nonzero step is equivalent to consistency.

No continuity, completeness, positive step size, consistency or row-sum condition is
imposed on a general tableau or field. No existence assertion is made for implicit
stages. Stages are indexed by the finite type `Fin s`. The field is curried; its stage
derivatives are `f (t₀ + T.c i * h) (g i)`, giving the equivalent derivative formulation
of the source's definition on Euclidean space.

Source: D. Kressner, *Advanced Numerical Analysis*, EPFL lecture notes, spring 2015,
Chapter 3 (12 March 2015), §3.2, Definition 3.7, equations (3.10)–(3.11), and the
consistency and autonomization discussion after Theorem 3.8; §3.5, pp. 42–43, for
diagonally implicit methods.
https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf -/
theorem_wanted rungeKuttaMethod_spec {s : ℕ} (T : ButcherTableau s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (t₀ : ℝ) (y₀ : E) (h : ℝ) :
    (∀ g : Fin s → E, T.IsStageSolution f t₀ y₀ h g ↔
      ∀ i, g i = y₀ + h • ∑ j, T.a i j • f (t₀ + T.c j * h) (g j)) ∧
    (∀ g : Fin s → E,
      T.step f t₀ y₀ h g = y₀ + h • ∑ i, T.b i • f (t₀ + T.c i * h) (g i)) ∧
    (T.IsExplicit ↔ ∀ i j : Fin s, i ≤ j → T.a i j = 0) ∧
    (T.IsImplicit ↔ ¬ T.IsExplicit) ∧
    (T.IsDiagonallyImplicit ↔ T.IsImplicit ∧ T.a.IsLowerTriangular) ∧
    (T.IsFullyImplicit ↔ ¬ T.a.IsLowerTriangular) ∧
    (T.IsConsistent ↔ ∑ i, T.b i = 1) ∧
    (T.HasRowSumNodes ↔ ∀ i, T.c i = ∑ j, T.a i j) ∧
    (T.IsExplicit →
      T.IsStageSolution f t₀ y₀ h (T.explicitStages f t₀ y₀ h) ∧
      ∃! g : Fin s → E, T.IsStageSolution f t₀ y₀ h g) ∧
    (T.HasRowSumNodes → ∀ G : Fin s → ℝ × E,
      T.IsStageSolution (fun _ => autonomize f) t₀ (t₀, y₀) h G ↔
        (∀ i, (G i).1 = t₀ + T.c i * h) ∧
          T.IsStageSolution f t₀ y₀ h (fun i => (G i).2)) ∧
    (T.HasRowSumNodes → T.IsConsistent → ∀ G : Fin s → ℝ × E,
      T.IsStageSolution (fun _ => autonomize f) t₀ (t₀, y₀) h G →
        T.step (fun _ => autonomize f) t₀ (t₀, y₀) h G =
          (t₀ + h, T.step f t₀ y₀ h (fun i => (G i).2))) ∧
    (∀ G : Fin s → ℝ × E,
      (T.step (fun _ => autonomize f) t₀ (t₀, y₀) h G).1 = t₀ + (∑ i, T.b i) * h) ∧
    (h ≠ 0 → ∀ G : Fin s → ℝ × E,
      (T.step (fun _ => autonomize f) t₀ (t₀, y₀) h G).1 = t₀ + h ↔ T.IsConsistent)

end MathlibExt.Analysis.ODE.ImplicitRungeKutta
