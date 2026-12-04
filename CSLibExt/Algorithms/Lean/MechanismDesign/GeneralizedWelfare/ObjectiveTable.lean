/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare

@[expose] public section

/-!
# The generalized-welfare mechanism read directly from the objective table

Conitzer and Sandholm (2003) give the objective as a table `g : Θ → O → α` (Definition 1);
Definition 2 asks only that *some* `v` with `g θ o = u θ o + v o` exist, and the proof of
Theorem 3 pays the agent `v (o θ)`. This file runs the construction on the supplied tables
`u` and `g` alone:

* the outcome at `θ` is the least-indexed maximizer of the row `g θ ·` (`gChosen`);
* the payment is recovered from the same row, `g θ (o θ) - u θ (o θ)` (`gMechanism`), which is
  `v (o θ)` for every decomposition `v` (`gMechanism_eq_mechanism`);
* the decision checks the promise and compares the threshold with the weighted objective
  `∑ θ, γ θ * g θ (o θ)`, `γ = J.prior` (`gDecide`), equal to `samdDecideG` on every input
  (`gDecide_eq_samdDecideG`).

Pointwise optimality, and weighted optimality for `γ ≥ 0`, need no promise (`g_le_gChosen`,
`expectedValue_le_gChosen`; an expectation if `γ` sums to 1); `gMechanism_isNonmanipulable` does.

## References

- V. Conitzer and T. Sandholm, *Automated mechanism design: complexity results stemming from
  the single-agent setting*, ICEC 2003, §§2–3 (Definitions 1–5) and §6 (Theorem 3).
-/

namespace CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare

variable {α : Type} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {n m : ℕ}

/-- The outcome chosen at type `θ`: the least-indexed maximizer of the objective row. -/
def gChosen (J : GInstance α n m) (θ : Fin n) : Fin (m + 1) :=
  firstArgmax (J.g θ)

/-- The mechanism read from the tables: row maximizer, payment `g - u` at the chosen entry. -/
def gMechanism (J : GInstance α n m) : DetMech α n m :=
  ⟨gChosen J, fun θ => J.g θ (gChosen J θ) - J.u θ (gChosen J θ)⟩

omit [CommRing α] [IsStrictOrderedRing α] in
/-- Pointwise optimality for the supplied objective, with or without the promise. -/
theorem g_le_gChosen (J : GInstance α n m) (θ : Fin n) (o : Fin (m + 1)) :
    J.g θ o ≤ J.g θ (gChosen J θ) :=
  le_firstArgmax _ o

/-- Weighted optimality for the supplied objective: for nonnegative type weights, no outcome rule
beats the row maximizers, with or without the promise (an expectation if the weights sum to 1). -/
theorem expectedValue_le_gChosen (J : GInstance α n m) (hp : ∀ θ, 0 ≤ J.prior θ)
    (o : Fin n → Fin (m + 1)) :
    expectedValue J.prior J.g o ≤ expectedValue J.prior J.g (gChosen J) :=
  Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (g_le_gChosen J θ (o θ)) (hp θ)

omit [LinearOrder α] [IsStrictOrderedRing α] in
private theorem objective_toInstance_apply (J : GInstance α n m) (θ₀ : Fin n)
    (h : IsGeneralizedWelfare J.u J.g) (θ : Fin n) :
    objective (J.toInstance θ₀) θ = J.g θ := by
  rw [GInstance.objective_toInstance J θ₀ h]

omit [IsStrictOrderedRing α] in
/-- Under the promise, the table-read mechanism is the mechanism of Theorem 3 for the
recovered decomposition, from any reference type. -/
theorem gMechanism_eq_mechanism (J : GInstance α n m) (θ₀ : Fin n)
    (h : IsGeneralizedWelfare J.u J.g) : gMechanism J = mechanism (J.toInstance θ₀) := by
  have hc : chosen (J.toInstance θ₀) = gChosen J := by
    funext θ
    simp only [chosen, gChosen, objective_toInstance_apply J θ₀ h θ]
  simp only [gMechanism, mechanism, hc, DetMech.mk.injEq, true_and]
  funext θ
  rw [eq_add_recoverV J.u J.g θ₀ h θ (gChosen J θ)]
  simp [GInstance.toInstance]

/-- **Theorem 3 from the tables.** Under the promise, the table-read mechanism is
nonmanipulable. -/
theorem gMechanism_isNonmanipulable (J : GInstance α n m) (h : IsGeneralizedWelfare J.u J.g)
    (θ₀ : Fin n) : IsNonmanipulable J.u (gMechanism J) := by
  rw [gMechanism_eq_mechanism J θ₀ h]
  exact mechanism_isNonmanipulable (J.toInstance θ₀)

/-- Decision from the tables: check the promise against `θ₀`, then compare the threshold with
the weighted objective of the row maximizers (an expectation for probability weights). -/
def gDecide (J : GInstance α n m) (θ₀ : Fin n) : Bool :=
  checkGeneralizedWelfare J.u J.g θ₀ &&
    decide (J.threshold ≤ expectedValue J.prior J.g (gChosen J))

omit [IsStrictOrderedRing α] in
/-- The table-read decision agrees with `samdDecideG` on every input. -/
theorem gDecide_eq_samdDecideG (J : GInstance α n m) (θ₀ : Fin n) :
    gDecide J θ₀ = samdDecideG J θ₀ := by
  unfold gDecide samdDecideG
  cases hc : checkGeneralizedWelfare J.u J.g θ₀
  · rfl
  · have h := (checkGeneralizedWelfare_iff _ _ _).mp hc
    have hc' : chosen (J.toInstance θ₀) = gChosen J := by
      funext θ
      simp only [chosen, gChosen, objective_toInstance_apply J θ₀ h θ]
    simp only [Bool.true_and, samdDecide, hc', GInstance.objective_toInstance J θ₀ h]
    rfl

/-- For nonnegative weights: `true` iff `g` decomposes and the weighted threshold is reached. -/
theorem gDecide_eq_true_iff (J : GInstance α n m) (θ₀ : Fin n) (hp : ∀ θ, 0 ≤ J.prior θ) :
    gDecide J θ₀ = true ↔ IsGeneralizedWelfare J.u J.g ∧ J.SAMDYes := by
  rw [gDecide_eq_samdDecideG]
  exact samdDecideG_eq_true_iff J θ₀ hp

end CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
