/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Uniform perturbations of assignment values -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AssignmentMargin

open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Value of a bijective assignment.** For a finite set indexing both buyers and items,
assignment $σ$ supplies item $σ(i)$ to buyer $i$. The total value sums the selected entries
of a real valuation table; entries need not be positive for the perturbation calculation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 17.1, p. 310, asks about the support of
maximum-weight assignments. The value notation for the stability analysis is defined here. -/
def value (V : I → I → ℝ) (σ : Equiv.Perm I) := ∑ i, V i (σ i)

private def radiusLoss (r : ℝ) (σ τ : Equiv.Perm I) : ℝ :=
  ∑ i, if σ i = τ i then 0 else 2 * r

private def worst (r : ℝ) (τ : Equiv.Perm I) (i j : I) := if j = τ i then r else -r

/-- **Sharp pairwise change in value difference.** For two bijections $σ,τ$ of a finite index
set and radius $r≥0$, perturb each real table entry independently by at most $r$ in absolute
value. The largest resulting increase in the advantage of $τ$ over $σ$ is $2r$ times their
number of differing rows. The displayed extremum is attained, even if some rows coincide.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 17.1, p. 310, asks about optimal edges
for a fixed valuation matrix. The worst entrywise perturbation and its sharpness are proved here. -/
theorem rival_gain (V : I → I → ℝ) (σ τ : Equiv.Perm I) (r : ℝ) (hr : 0 ≤ r) :
    IsGreatest {a : ℝ | ∃ E : I → I → ℝ, (∀ i j, |E i j| ≤ r) ∧
      a = value (fun i j => V i j + E i j) τ - value (fun i j => V i j + E i j) σ}
      (value V τ - value V σ + 2 * r * ((univ.filter fun i => σ i ≠ τ i).card : ℝ)) := by
  let m := (univ.filter fun i => σ i ≠ τ i).card
  have loss : radiusLoss r σ τ = 2 * r * (m : ℝ) := by
    change (∑ i, if σ i = τ i then 0 else 2 * r) = _
    calc
      _ = ∑ i ∈ univ.filter (fun i => σ i ≠ τ i), 2 * r := by
        rw [sum_filter]; apply sum_congr rfl; intro i _; split_ifs <;> simp_all
      _ = _ := by simp [m, mul_comm]
  have idn (E : I → I → ℝ) :
      value (fun i j => V i j + E i j) τ - value (fun i j => V i j + E i j) σ =
        value V τ - value V σ + ∑ i, (E i (τ i) - E i (σ i)) := by
    unfold value; rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib]; ring
  change IsGreatest _ (value V τ - value V σ + 2 * r * (m : ℝ)); rw [← loss]; constructor
  · refine ⟨worst r τ, ?_, ?_⟩
    · intro i j; simp [worst, abs_of_nonneg hr, apply_ite abs]
    · rw [idn]; congr 1; apply sum_congr rfl; intro i _
      by_cases eq : σ i = τ i <;> simp [worst, eq]; ring
  · rintro _ ⟨E, h, rfl⟩; rw [idn]; apply add_le_add_right; apply sum_le_sum; intro i _
    by_cases eq : σ i = τ i
    · simp [eq]
    · simp only [eq,↓reduceIte]; have a := (abs_le.mp (h i (τ i))).2
      have b := (abs_le.mp (h i (σ i))).1; linarith

/-- **Robust optimality, with or without ties.** Given a finite square valuation matrix,
a bijective assignment $σ$ and radius $r≥0$, $σ$ is optimal after every entrywise perturbation
of size at most $r$ exactly when its advantage over each rival covers $2r$ per changed row.
It stays uniquely optimal exactly when this comparison is strict for every different rival.
For an empty or singleton index set the uniqueness comparisons are vacuous.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 17.1, p. 310, concerns a fixed optimal
face. Both the weak and strict uniform robustness criteria at radius $r$ are proved here. -/
theorem robust_iff (V : I → I → ℝ) (σ : Equiv.Perm I) (r : ℝ) (hr : 0 ≤ r) :
    let d := fun τ : Equiv.Perm I => ((univ.filter fun i => σ i ≠ τ i).card : ℝ)
    let W := fun (E : I → I → ℝ) i j => V i j + E i j
    ((∀ E, (∀ i j, |E i j| ≤ r) → ∀ τ, value (W E) τ ≤ value (W E) σ) ↔
      ∀ τ, 2 * r * d τ ≤ value V σ - value V τ) ∧
    ((∀ E, (∀ i j, |E i j| ≤ r) → ∀ τ ≠ σ, value (W E) τ < value (W E) σ) ↔
      ∀ τ ≠ σ, 2 * r * d τ < value V σ - value V τ) := by
  intro d W
  have upper (E : I → I → ℝ) (h : ∀ i j, |E i j| ≤ r) (τ : Equiv.Perm I) :
      value (W E) τ - value (W E) σ ≤ value V τ - value V σ + 2 * r * d τ :=
    (rival_gain V σ τ r hr).2 ⟨E, h, rfl⟩
  constructor <;> constructor
  · intro h τ; obtain ⟨E, hE, z⟩ := (rival_gain V σ τ r hr).1
    change value V τ - value V σ + 2 * r * d τ = value (W E) τ - value (W E) σ at z
    linarith [h E hE τ]
  · intro h E hE τ; linarith [upper E hE τ, h τ]
  · intro h τ ht; obtain ⟨E, hE, z⟩ := (rival_gain V σ τ r hr).1
    change value V τ - value V σ + 2 * r * d τ = value (W E) τ - value (W E) σ at z
    linarith [h E hE τ ht]
  · intro h E hE τ ht; linarith [upper E hE τ, h τ ht]

end MathlibExt.GameTheory.AssignmentMargin
