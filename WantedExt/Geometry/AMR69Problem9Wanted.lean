/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Local isometric embedding of smooth surface metrics in Euclidean three-space
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Geometry.AMR69Problem9Wanted

/-- The smooth local isometric embedding question for surfaces in Euclidean three-space, as a
statement: for every open `U ∋ 0` in the plane and every `C^∞` field `g` of symmetric positive
definite `2 × 2` matrices on `U`, some open `V` with `0 ∈ V ⊆ U` carries an injective `C^∞` map `f`
into `EuclideanSpace ℝ (Fin 3)` with injective derivative at each point of `V` and
`⟪Df v, Df w⟫ = ∑ i j, v i * g x i j * w j`. -/
def conjecture : Prop :=
  ∀ (U : Set (EuclideanSpace ℝ (Fin 2))), IsOpen U → (0 : EuclideanSpace ℝ (Fin 2)) ∈ U →
    ∀ (g : EuclideanSpace ℝ (Fin 2) → Fin 2 → Fin 2 → ℝ),
      ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g U →
      (∀ x ∈ U, (∀ i j : Fin 2, g x i j = g x j i) ∧
        ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
          0 < ∑ i : Fin 2, ∑ j : Fin 2, v.ofLp i * g x i j * v.ofLp j) →
        ∃ (V : Set (EuclideanSpace ℝ (Fin 2))), IsOpen V ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ V ∧
          V ⊆ U ∧
          ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
            ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f V ∧
            Set.InjOn f V ∧
            (∀ x ∈ V, Function.Injective (fderiv ℝ f x)) ∧
            (∀ x ∈ V, ∀ v w : EuclideanSpace ℝ (Fin 2),
              @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (fderiv ℝ f x v) (fderiv ℝ f x w) =
                ∑ i : Fin 2, ∑ j : Fin 2, v.ofLp i * g x i j * w.ofLp j)

/--
The negation of `conjecture`, as a statement: not for every open `U ∋ 0` in the plane and every
`C^∞` field `g` of symmetric positive definite `2 × 2` matrices on `U` is there an open `V` with
`0 ∈ V ⊆ U` and a map `f` into `EuclideanSpace ℝ (Fin 3)`, `C^∞` and injective on `V`, with
injective derivative at each point `x` of `V` and
`⟪fderiv ℝ f x v, fderiv ℝ f x w⟫ = ∑ i j, v i * g x i j * w j` there.

Nadirashvili and Yuan (2008, §1) write: "More importantly, still remains the basic question of the
existence in R³ of local C∞, or even C² isometric embedding of arbitrary C∞ Riemannian metrics."
OpenAI's preprint "A Smooth Metric with No Local Isometric Immersion into Three-Space" (OpenAI Math
Release, 24 September 2026; unrefereed) claims in its abstract a smooth positive-definite Riemannian
metric on (−1, 1)² such that "no neighborhood of the origin admits a smooth isometric immersion into
Euclidean three-space".

Nadirashvili and Yuan state in their abstract: "We construct a C^{2,1} metric of non-negative Gauss
curvature with no C² local isometric embedding in R³."

Source: N. Nadirashvili and Y. Yuan, Improving Pogorelov's isometric embedding counterexample, Calc.
Var. Partial Differential Equations 32(3) (2008), 319–323, §1 and abstract,
https://doi.org/10.1007/s00526-007-0140-7.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Geometry.AMR69Problem9Wanted
