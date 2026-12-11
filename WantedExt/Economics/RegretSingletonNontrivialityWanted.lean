/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace WantedExt.Economics.RegretSingletonNontrivialityWanted

open MeasureTheory

def lotterySimplex (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1}

def tangentSphere (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {u | ∑ z, u z = 0 ∧ ∑ z, u z ^ 2 = 1}

noncomputable def regretValue (Z : Type*) [Fintype Z]
    (μ : Measure ↥(tangentSphere Z)) (K : ℝ) (A : Set (Z → ℝ)) : ℝ :=
  sSup ((fun p => ∫ u, ((∑ z, (u : Z → ℝ) z * p z)
    - K * (sSup ((fun q => ∑ z, (u : Z → ℝ) z * q z) '' A)
      - ∑ z, (u : Z → ℝ) z * p z)) ∂μ) '' A)

noncomputable def commitmentUtility (Z : Type*) [Fintype Z]
    (μ : Measure ↥(tangentSphere Z)) : Z → ℝ :=
  fun z => ∫ u, (u : Z → ℝ) z ∂μ

noncomputable def commitmentUtilityNorm (Z : Type*) [Fintype Z]
    (μ : Measure ↥(tangentSphere Z)) : ℝ :=
  Real.sqrt (∑ z, commitmentUtility Z μ z ^ 2)

def IsRegretRepresentation (Z : Type*) [Fintype Z]
    (μ : Measure ↥(tangentSphere Z)) (K : ℝ)
    (Pref : Set (Z → ℝ) → Set (Z → ℝ) → Prop) : Prop :=
  0 ≤ K ∧ ∀ A B, A.Nonempty → IsClosed A → A ⊆ lotterySimplex Z →
    B.Nonempty → IsClosed B → B ⊆ lotterySimplex Z →
    (Pref A B ↔ regretValue Z μ K A ≥ regretValue Z μ K B)

def SingletonNontrivial (Z : Type*) [Fintype Z]
    (Pref : Set (Z → ℝ) → Set (Z → ℝ) → Prop) : Prop :=
  ∃ p ∈ lotterySimplex Z, ∃ q ∈ lotterySimplex Z,
    Pref {p} {q} ∧ ¬Pref {q} {p}

/-- **Singleton nontriviality iff the commitment utility is nonzero.** Let `Z` be a
finite set of prizes, `lotterySimplex Z` the simplex `Δ(Z)`, `tangentSphere Z` the
set `U = {u : ∑ u = 0 ∧ ∑ u ^ 2 = 1}`, `regretValue Z μ K A` the regret value
`V(A) = max_{p ∈ A} ∫_U [u(p) - K (max_{q ∈ A} u(q) - u(p))] μ(du)` (maxima
formalized as `sSup`), `commitmentUtility Z μ` the commitment utility
`v(z) = ∫_U u(z) μ(du)`, and `commitmentUtilityNorm Z μ` its Euclidean norm `‖v‖`
(`Real.sqrt` of the sum of squares). A pair `(μ, K)` is a regret representation of
`Pref` (`IsRegretRepresentation`) if `μ` is a probability measure on `U` (on the
subtype `σ`-algebra), `K ≥ 0` and `V` represents `Pref` on nonempty
closed menus in `Δ(Z)` (`Pref A B ↔ V A ≥ V B`); `Pref` satisfies singleton
nontriviality (`SingletonNontrivial`) if `{p} ≻ {q}` for some `p, q ∈ Δ(Z)` (`≻`
formalized as `Pref {p} {q} ∧ ¬Pref {q} {p}`). Then `‖v‖ ≠ 0` iff `Pref` satisfies
singleton nontriviality, and in that case `v / ‖v‖ ∈ U`.

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
_Econometrica_ 76(2) (2008), 263–305,
https://doi.org/10.1111/j.1468-0262.2008.00834.x, Section 3.2, Lemma 4,
equation (8), and Appendix C.2 (pp. 296–297). -/
theorem_wanted singletonNontriviality_iff_commitmentUtility_ne_zero
    (Z : Type*) [Fintype Z]
    (μ : Measure ↥(tangentSphere Z)) [IsProbabilityMeasure μ]
    (K : ℝ)
    (Pref : Set (Z → ℝ) → Set (Z → ℝ) → Prop)
    (hrep : IsRegretRepresentation Z μ K Pref) :
    (commitmentUtilityNorm Z μ ≠ 0 ↔ SingletonNontrivial Z Pref) ∧
    (commitmentUtilityNorm Z μ ≠ 0 →
      (fun z => commitmentUtility Z μ z / commitmentUtilityNorm Z μ)
        ∈ tangentSphere Z)

end WantedExt.Economics.RegretSingletonNontrivialityWanted
