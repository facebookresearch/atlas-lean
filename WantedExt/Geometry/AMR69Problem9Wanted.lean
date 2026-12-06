/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# AMR 69, Problem 9
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Geometry.AMR69Problem9Wanted

/-! Source record `UM-07000009-Q001`. -/
/-- Every smooth Riemannian metric near the origin of the plane has a local isometric embedding into
Euclidean three-space: for every open `U ∋ 0` and every `C^∞` field `g` of symmetric positive
definite `2 × 2` matrices on `U`, some open `V` with `0 ∈ V ⊆ U` carries an injective `C^∞` map
`f` into `EuclideanSpace ℝ (Fin 3)` with injective derivative at each point of `V` and `⟪Df v,
Df w⟫ = ∑ i j, v i * g x i j * w j`. -/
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

-- Carried source audit `UM-07000009-Q001` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): The Lean-checked statement (independently replayed on two kernels) is a
strengthening of the negation of the registered target; statement match checked line by line.
This records external mathematics; no external Lean proof was replayed or imported by this
migration. Source: OpenAI, "A Smooth Metric with No Local Isometric Immersion into Three-Space"
(preprint, 24 Sep 2026; OpenAI math family 334),
https://github.com/openai/math/blob/main/preprints/A-Smooth-Metric-with-No-Local-Isometric-Immersion-into-Three-Space-September-24-2026/paper.pdf;
Published Lean statement and solution interface for AMR69Problem9,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/IsometricImmersion.lean;
cert-machine (independent Comparator replay, run 38019899278),
https://github.com/carlostoledo1891/cert-machine/blob/3e3937cd5e4a4cacd451447c4ed8033eb0340521/corpus/openai-math/kernel-runs/38019899278/IsometricImmersion.json;
Prior literature for context: Pogorelov / Nadirashvili-Yuan C^{2,1} and C^{2,alpha}
non-embeddable metrics, https://sites.math.washington.edu/~yuan/papers/2008CVPDE.pdf. Moved from
`OpenConjectures/Geometry/AMR69Problem9`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Geometry.AMR69Problem9Wanted
