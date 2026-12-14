/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace MathlibExt.Economics.MenuSupportFunctionsWanted

def lotterySimplex (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1}

noncomputable def uniformLottery (Z : Type*) [Fintype Z] : Z → ℝ :=
  fun _ => 1 / (Fintype.card Z : ℝ)

def tangentSphere (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {u | ∑ z, u z = 0 ∧ ∑ z, u z ^ 2 = 1}

noncomputable def supportFunction (Z : Type*) [Fintype Z] (A : Set (Z → ℝ)) :
    (Z → ℝ) → ℝ :=
  fun u => sSup ((fun p => ∑ z, u z * p z) '' A)

def menuMixture (Z : Type*) (A B : Set (Z → ℝ)) (lam : ℝ) : Set (Z → ℝ) :=
  {p | ∃ a ∈ A, ∃ b ∈ B, p = fun z => lam * a z + (1 - lam) * b z}

/-- **Support functions of menus.** Let `Z` be a finite set with `|Z| ≥ 2`,
`lotterySimplex Z` the probability simplex `Δ(Z)`, `tangentSphere Z` the set
`U = {u : ∑ u = 0 ∧ ∑ u ^ 2 = 1}`, `supportFunction Z A u = max_{p ∈ A} u · p`
(formalized as the `sSup` of the values on `A`; attainment is stated),
`menuMixture Z A B lam` the Minkowski mixture `λA + (1-λ)B`, and
`uniformLottery Z` the uniform lottery `p*`. For nonempty closed menus
`A, B ⊆ Δ(Z)`, `lam ∈ [0, 1]` and `u ∈ U`: the maximum over each menu is
attained and the support function is continuous on `U`; the mixture linearizes
the support function when both menus are convex; the union takes the pointwise
maximum; singletons evaluate the dot product (hence `σ_{p*} = 0`); and the
`ε`-ball around `p*` in `Δ(Z)` (Euclidean norm, as `Real.sqrt` of the sum of
squares) has constant support value `ε` for `0 ≤ ε ≤ 1 / |Z|`.

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
_Econometrica_ 76(2) (2008), 263–305,
https://doi.org/10.1111/j.1468-0262.2008.00834.x, Appendix A, Lemma 6 (p. 289).
Part 1 is Lemma 6, part 2 (cited by Sarver to Rockafellar (1970) and Schneider
(1993, Theorem 1.7.5)); part 2 is used by Sarver in Appendix C.4. (not read; unverified) -/
theorem_wanted menuSupportFunctions_mixture_union_singleton_ball
    (Z : Type*) [Fintype Z]
    (hcard : 2 ≤ Fintype.card Z)
    (A B : Set (Z → ℝ))
    (hA_nonempty : A.Nonempty)
    (hA_closed : IsClosed A)
    (hA_sub : A ⊆ lotterySimplex Z)
    (hB_nonempty : B.Nonempty)
    (hB_closed : IsClosed B)
    (hB_sub : B ⊆ lotterySimplex Z)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 1)
    (u : Z → ℝ) (hu : u ∈ tangentSphere Z) :
    (∃ a ∈ A, supportFunction Z A u = ∑ z, u z * a z) ∧
    (∃ b ∈ B, supportFunction Z B u = ∑ z, u z * b z) ∧
    ContinuousOn (supportFunction Z A) (tangentSphere Z) ∧
    ContinuousOn (supportFunction Z B) (tangentSphere Z) ∧
    (Convex ℝ A → Convex ℝ B →
      supportFunction Z (menuMixture Z A B lam) u =
        lam * supportFunction Z A u + (1 - lam) * supportFunction Z B u) ∧
    (supportFunction Z (A ∪ B) u =
      max (supportFunction Z A u) (supportFunction Z B u)) ∧
    (∀ p ∈ lotterySimplex Z, supportFunction Z {p} u = ∑ z, u z * p z) ∧
    (supportFunction Z {uniformLottery Z} u = 0) ∧
    (∀ eps : ℝ, 0 ≤ eps → eps ≤ 1 / (Fintype.card Z : ℝ) →
      supportFunction Z {p ∈ lotterySimplex Z |
        Real.sqrt (∑ z, (p z - uniformLottery Z z) ^ 2) ≤ eps} u = eps)

end MathlibExt.Economics.MenuSupportFunctionsWanted
