/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Local isometric embedding of smooth surface metrics in Euclidean three-space

Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `AMR-069-0009`),
CC BY 4.0.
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

Nadirashvili and Yuan (2008, §1, p. 320) write: "More importantly, still remains the basic question
of the existence in R³ of local C∞, or even C² isometric embedding of arbitrary C∞ Riemannian
metrics." OpenAI's preprint "A Smooth Metric with No Local Isometric Immersion into Three-Space"
(OpenAI Math Release, 24 September 2026; unrefereed),
https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/A-Smooth-Metric-with-No-Local-Isometric-Immersion-into-Three-Space-September-24-2026/paper.pdf,
claims in its abstract a smooth positive-definite Riemannian metric on (−1, 1)² such that "no
neighborhood of the origin admits a smooth isometric immersion into Euclidean three-space".

Nadirashvili and Yuan state in their abstract: "We construct a C^{2,1} metric of non-negative Gauss
curvature with no C² local isometric embedding in R³."

Nadirashvili and Yuan (2008, §1, pp. 319–320) also list the earlier results: Pogorelov's "C^{2,1}
Riemannian metric in [8] with no local C² isometric embedding in R³ and sign changing Gauss
curvature"; "As Jacobowitz observed [4, p.249], one can improve Pogorelov's C^{2,1} metric to
C^{3,α} with no C^{2,β} local isometric embedding for 1 > β > 2α"; "Lin [5] showed that there exists
a C^{k−8} isometric embedding of (B_{r_k}, g) in R³ for the C^k metric g with k ≥ 12 and K_g ≥ 0";
"For any sufficiently smooth metric with Gauss curvature changing sign cleanly, a sufficiently
smooth local isometric embedding in R³ was obtained in Lin [6]"; "For any smooth metric with Gauss
curvature changing sign cleanly, a smooth local isometric embedding in R³ was derived by Nakamura
and Maeda [7]"; and "For smooth metrics of non-positive Gauss curvatures with certain
non-degeneracy, Han, Hong, and Lin [3] derived a local smooth isometric embedding in R³." Their
references (pp. 322–323) are: [8] A. V. Pogorelov, Dokl. Akad. Nauk SSSR 198(1) (1971), 42–43
(Soviet Math. Dokl. 12 (1971), 729–730); [4] H. Jacobowitz, Indiana Univ. Math. J. 21(3) (1971),
249–254, https://doi.org/10.1512/iumj.1971.21.21019; [5] C.-S. Lin, J. Differential Geom. 21(2)
(1985), 213–230, https://doi.org/10.4310/jdg/1214439563; [6] C.-S. Lin, Comm. Pure Appl. Math. 39(6)
(1986), 867–887, https://doi.org/10.1002/cpa.3160390607; [7] G. Nakamura and Y. Maeda, Trans. Amer.
Math. Soc. 313(1) (1989), 1–51, https://doi.org/10.2307/2001064; [3] Q. Han, J.-X. Hong and C.-S.
Lin, J. Differential Geom. 63(3) (2003), 475–520, https://doi.org/10.4310/jdg/1090426772.

Source: N. Nadirashvili and Y. Yuan, Improving Pogorelov's isometric embedding counterexample, Calc.
Var. Partial Differential Equations 32(3) (2008), 319–323, abstract, §1 (pp. 319–320) and references
(pp. 322–323), https://doi.org/10.1007/s00526-007-0140-7.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Geometry.AMR69Problem9Wanted
