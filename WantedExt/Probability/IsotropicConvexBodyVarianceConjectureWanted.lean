/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Source record `OWR-15215-005`
# The variance conjecture for convex bodies (general and isotropic forms)

Mini-Workshop: Perspectives in High-Dimensional Probability and Convexity (2018), Oberwolfach
Reports, DOI 10.4171/owr/2017/10, pp. 499--526.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Probability.IsotropicConvexBodyVarianceConjectureWanted

open MeasureTheory

/-- `ℝⁿ`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `K` is an isotropic convex body: compact, convex, with nonempty interior, volume `1`,
barycentre `0` and `∫_K xᵢ xⱼ = L² δᵢⱼ` for some `L`. -/
def IsIsotropicConvexBody {n : ℕ} (K : Set (Rn n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ volume K = 1 ∧
    (∀ i, ∫ x in K, x i = 0) ∧ ∃ L : ℝ, ∀ i j, ∫ x in K, x i * x j = if i = j then L ^ 2 else 0

/-- `K` is a convex body: compact, convex, with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (Rn n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- The expectation `E f(X) = vol(K)⁻¹ ∫_K f` for `X` uniformly distributed on `K`. -/
noncomputable def uniformMean {n : ℕ} (K : Set (Rn n)) (f : Rn n → ℝ) : ℝ :=
  (volume K).toReal⁻¹ * ∫ x in K, f x

/-- The variance conjecture as stated in the source: there is an absolute constant `C` such that
for every convex body `K ⊂ ℝⁿ` and `X` uniformly distributed on `K`,
`Var |X|² ≤ C sup_{θ ∈ S^{n-1}} E⟨X, θ⟩² E|X|²`. -/
def conjecture : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (K : Set (Rn n)), IsConvexBody K →
    uniformMean K (fun x => ‖x‖ ^ 4) - uniformMean K (fun x => ‖x‖ ^ 2) ^ 2 ≤
      C * (⨆ θ : {θ : Rn n // ‖θ‖ = 1}, uniformMean K fun x => inner ℝ x θ.1 ^ 2) *
        uniformMean K fun x => ‖x‖ ^ 2

/-- The isotropic case (the record's statement): for `X` uniform on an isotropic convex body
`K ⊂ ℝⁿ` (volume `1`, so expectations are plain integrals over `K`),
`Var |X|² ≤ C sup_{θ ∈ S^{n-1}} E⟨X, θ⟩² E|X|²` with one absolute constant `C`. -/
def conjectureIsotropic : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (K : Set (Rn n)), IsIsotropicConvexBody K →
    (∫ x in K, ‖x‖ ^ 4) - (∫ x in K, ‖x‖ ^ 2) ^ 2 ≤
      C * (⨆ θ : {θ : Rn n // ‖θ‖ = 1}, ∫ x in K, inner ℝ x θ.1 ^ 2) * ∫ x in K, ‖x‖ ^ 2

-- Carried source audit `OWR-15215-005` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Both targets follow from KLS (uniform measures on convex bodies are log-concave).
Derived consequence for both targets. This records external mathematics; no external Lean proof
was replayed or imported by this migration. This target is claimed to hold (unrefereed): Target conjecture is claimed to hold. Both
targets follow from KLS (uniform measures on convex bodies are log-concave). Derived consequence
for both targets. Source: Pierre Bizeul, Boaz Klartag and Joseph Lehec, Presenting a proof of
the Kannan-Lovasz-Simonovits conjecture (2026), https://arxiv.org/abs/2610.05474. Moved from
`OpenConjectures/Probability/IsotropicConvexBodyVarianceConjecture`.
-/
public theorem_wanted conjecture_holds : conjecture

/--
Claimed to hold (unrefereed): Both targets follow from KLS (uniform measures on convex bodies are log-concave).
Derived consequence for both targets. This records external mathematics; no external Lean proof
was replayed or imported by this migration. This target is claimed to hold (unrefereed): Target conjectureIsotropic is claimed to hold.
Both targets follow from KLS (uniform measures on convex bodies are log-concave). Derived
consequence for both targets. Source: Pierre Bizeul, Boaz Klartag and Joseph Lehec, Presenting a
proof of the Kannan-Lovasz-Simonovits conjecture (2026), https://arxiv.org/abs/2610.05474. Moved
from `OpenConjectures/Probability/IsotropicConvexBodyVarianceConjecture`.
-/
public theorem_wanted conjectureIsotropic_holds : conjectureIsotropic

end MathlibExt.Probability.IsotropicConvexBodyVarianceConjectureWanted
