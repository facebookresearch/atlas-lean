/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Matrix-norm containment along a discrete-time epidemic trajectory

The induced ℓq matrix norm controls geometric decay of the reference infected trajectory
and signed infected-only perturbations. Nonnegative populations, positive present populations,
nonnegative rates, commuting and distancing fractions in `[0,1]`, and the daily removal bound
establish entrywise domination of the perturbation transition matrix.

Source: M. Coraggio, S. Xie, F. De Lellis, G. Russo and M. di Bernardo,
"Intermittent non-pharmaceutical strategies to mitigate the COVID-19 epidemic in a
network model of Italy via constrained optimization", arXiv:2103.16502 (2021),
Mathematical Preliminaries, Lemma 1; Section II, equations (1b), (2), (3);
Section III, equations (5)–(8) and Proposition 1,
https://doi.org/10.48550/arXiv.2103.16502.
Published in 2021 60th IEEE Conference on Decision and Control (CDC), 3538–3543,
https://doi.org/10.1109/cdc45484.2021.9683420.
-/

@[expose] public section

namespace WantedExt.Biology.MatrixNormContainmentWanted

open scoped BigOperators ENNReal Matrix
open WithLp (toLp)

/-- The matrix norm induced by the real finite-dimensional ℓq vector norm, including
`q = ∞`, obtained from the operator norm of matrix multiplication on `PiLp`. -/
noncomputable def inducedLpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix ι ι ℝ) : ℝ :=
  ‖(Matrix.toLpLin q q A).toContinuousLinearMap‖

private theorem norm_toLp_mono {ι : Type*} [Fintype ι]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (u v : ι → ℝ)
    (h : ∀ i, ‖u i‖ ≤ ‖v i‖) : ‖toLp q u‖ ≤ ‖toLp q v‖ := by
  rcases q.dichotomy with rfl | hq
  · simp only [PiLp.norm_eq_ciSup]
    exact ciSup_mono (Set.finite_range _).bddAbove h
  · have hqpos : 0 < q.toReal := zero_lt_one.trans_le hq
    rw [PiLp.norm_eq_sum hqpos, PiLp.norm_eq_sum hqpos]
    apply Real.rpow_le_rpow
    · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
    · exact Finset.sum_le_sum fun i _ =>
        Real.rpow_le_rpow (norm_nonneg _) (h i) hqpos.le
    · positivity

private theorem norm_toLp_abs {ι : Type*} [Fintype ι]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (v : ι → ℝ) :
    ‖toLp q (fun i => |v i|)‖ = ‖toLp q v‖ := by
  apply le_antisymm
  · exact norm_toLp_mono q _ _ (by intro i; simp)
  · exact norm_toLp_mono q _ _ (by intro i; simp)

private theorem norm_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    ‖toLp q (A *ᵥ v)‖ ≤ inducedLpNorm q A * ‖toLp q v‖ := by
  exact ((Matrix.toLpLin q q A).toContinuousLinearMap).le_opNorm (toLp q v)

private theorem norm_mulVec_le_of_entrywise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (A B : Matrix ι ι ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hBA : ∀ i j, B i j ≤ A i j) (v : ι → ℝ) :
    ‖toLp q (B *ᵥ v)‖ ≤ inducedLpNorm q A * ‖toLp q v‖ := by
  have hA : ∀ i j, 0 ≤ A i j := fun i j => (hB i j).trans (hBA i j)
  have hdom : ∀ i, ‖(B *ᵥ v) i‖ ≤ ‖(A *ᵥ (fun j => |v j|)) i‖ := by
    intro i
    have hn : 0 ≤ (A *ᵥ (fun j => |v j|)) i :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (abs_nonneg _)
    calc
      ‖(B *ᵥ v) i‖ ≤ ∑ j, ‖B i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j, A i j * |v j| := by
        apply Finset.sum_le_sum
        intro j _
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hB i j)]
        exact mul_le_mul_of_nonneg_right (hBA i j) (abs_nonneg _)
      _ = ‖(A *ᵥ (fun j => |v j|)) i‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hn]
        rfl
  calc
    ‖toLp q (B *ᵥ v)‖ ≤ ‖toLp q (A *ᵥ (fun j => |v j|))‖ :=
      norm_toLp_mono q _ _ hdom
    _ ≤ inducedLpNorm q A * ‖toLp q (fun j => |v j|)‖ := norm_mulVec_le q A _
    _ = inducedLpNorm q A * ‖toLp q v‖ := by rw [norm_toLp_abs]

private theorem geometric_bound (t₀ : ℕ) (c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℝ)
    (hstep : ∀ t, t₀ ≤ t → f (t + 1) ≤ c * f t) (t : ℕ) (ht : t₀ ≤ t) :
    f t ≤ c ^ (t - t₀) * f t₀ := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [Nat.succ_sub ht, pow_succ]
    calc
      f (t + 1) ≤ c * f t := hstep t ht
      _ ≤ c * (c ^ (t - t₀) * f t₀) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (t - t₀) * c * f t₀ := by ring

/-- **Matrix-norm condition for epidemic containment along a trajectory.** In the infected
subsystem of the discrete-time network SIQHDR model, suppose the transition matrices
`A(t) = 1 + Ψ(t)` have induced ℓq norm at most a constant `c < 1` for every `t ≥ t₀`.
Then both the reference infected trajectory and every signed infected-only perturbation
decay with bound `c^(t - t₀)` in the same vector norm.

Only the free-to-move compartments `S`, `I`, `R` enter these matrices. The nonnegative
populations and rates, commuting and distancing fractions in `[0,1]`, and daily removal
bound are the model assumptions used in Proposition 1. Positive present populations
`hN` specify the regime in which the source's population ratios are defined.
The explicit correction `Γ` is equation (8): its infected share is at most one, giving
the entrywise comparison `0 ≤ A + Γ ≤ A` needed for Lemma 1. No independent norm bound
on `A + Γ`, or sign restriction on the perturbation, is assumed.

Source: M. Coraggio, S. Xie, F. De Lellis, G. Russo and M. di Bernardo,
"Intermittent non-pharmaceutical strategies to mitigate the COVID-19 epidemic in a
network model of Italy via constrained optimization", arXiv:2103.16502 (2021),
Mathematical Preliminaries, Lemma 1; Section II, equations (1b), (2), (3);
Section III, equations (5)–(8) and Proposition 1,
https://doi.org/10.48550/arXiv.2103.16502.
Published in 2021 60th IEEE Conference on Decision and Control (CDC), 3538–3543,
https://doi.org/10.1109/cdc45484.2021.9683420. -/
public theorem containment_of_inducedLpNorm_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (t₀ : ℕ) (c β γ : ℝ)
    (S I R δI : ℕ → ι → ℝ) (α : ℕ → ι → ℝ) (ψ : ι → ℝ)
    (ρ : ℕ → ι → ℝ) (φ : ℕ → Matrix ι ι ℝ)
    (hc : c < 1) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hψ : ∀ i, 0 ≤ ψ i)
    (hpop : ∀ t, t₀ ≤ t → ∀ i, 0 ≤ S t i ∧ 0 ≤ I t i ∧ 0 ≤ R t i)
    (hα : ∀ t, t₀ ≤ t → ∀ i, 0 ≤ α t i)
    (hremoval : ∀ t, t₀ ≤ t → ∀ i, γ + α t i + ψ i ≤ 1)
    (hρ : ∀ t, t₀ ≤ t → ∀ i, ρ t i ∈ Set.Icc (0 : ℝ) 1)
    (hφ : ∀ t, t₀ ≤ t → ∀ i j, φ t i j ∈ Set.Icc (0 : ℝ) 1) :
    let N : ℕ → ι → ℝ := fun t k =>
      ∑ r, φ t r k * (S t r + I t r + R t r)
    let Ψ : ℕ → Matrix ι ι ℝ := fun t i j =>
      β * S t i * (∑ k, ρ t k * φ t i k * φ t j k / N t k) -
        (α t i + ψ i + γ) * (if i = j then 1 else 0)
    let A : ℕ → Matrix ι ι ℝ := fun t => 1 + Ψ t
    let Γ : ℕ → Matrix ι ι ℝ := fun t i j =>
      -(β * S t i) * ∑ k,
        (ρ t k * φ t i k * φ t j k / N t k) *
          (∑ r, φ t r k * I t r / N t k)
    ∀ (hN : ∀ t, t₀ ≤ t → ∀ k, 0 < N t k)
      (hI : ∀ t, t₀ ≤ t → I (t + 1) = A t *ᵥ I t)
      (hδI : ∀ t, t₀ ≤ t → δI (t + 1) = (A t + Γ t) *ᵥ δI t)
      (hcontract : ∀ t, t₀ ≤ t → inducedLpNorm q (A t) ≤ c),
      ∀ t, t₀ ≤ t →
        ‖toLp q (I t)‖ ≤ c ^ (t - t₀) * ‖toLp q (I t₀)‖ ∧
        ‖toLp q (δI t)‖ ≤ c ^ (t - t₀) * ‖toLp q (δI t₀)‖
    := by
  intro N Ψ A Γ hN hI hδI hcontract
  have hc0 : c ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(norm_nonneg _).trans (hcontract t₀ le_rfl), hc⟩
  have hshare : ∀ t, t₀ ≤ t → ∀ k,
      0 ≤ (∑ r, φ t r k * I t r / N t k) ∧
        (∑ r, φ t r k * I t r / N t k) ≤ 1 := by
    intro t ht k
    rw [← Finset.sum_div]
    constructor
    · exact div_nonneg
        (Finset.sum_nonneg fun r _ => mul_nonneg (hφ t ht r k).1 (hpop t ht r).2.1)
        (hN t ht k).le
    · apply (div_le_one (hN t ht k)).2
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_left _ (hφ t ht r k).1
      linarith [(hpop t ht r).1, (hpop t ht r).2.2]
  have hentry : ∀ t, t₀ ≤ t → ∀ i j,
      0 ≤ (A t + Γ t) i j ∧ (A t + Γ t) i j ≤ A t i j := by
    intro t ht i j
    let a : ι → ℝ := fun k => ρ t k * φ t i k * φ t j k / N t k
    let p : ι → ℝ := fun k => ∑ r, φ t r k * I t r / N t k
    have ha : ∀ k, 0 ≤ a k := fun k =>
      div_nonneg (mul_nonneg (mul_nonneg (hρ t ht k).1 (hφ t ht i k).1)
        (hφ t ht j k).1) (hN t ht k).le
    have hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1 := hshare t ht
    have hs0 : 0 ≤ ∑ k, a k * p k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (hp k).1
    have hsle : (∑ k, a k * p k) ≤ ∑ k, a k := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_of_le_one_right (ha k) (hp k).2
    have hb : 0 ≤ β * S t i := mul_nonneg hβ (hpop t ht i).1
    have hcor0 := mul_nonneg hb hs0
    have hcorle := mul_le_mul_of_nonneg_left hsle hb
    change
      0 ≤ (1 : Matrix ι ι ℝ) i j +
        (β * S t i * (∑ k, a k) - (α t i + ψ i + γ) * (if i = j then 1 else 0)) +
        (-(β * S t i) * ∑ k, a k * p k) ∧
      (1 : Matrix ι ι ℝ) i j +
        (β * S t i * (∑ k, a k) - (α t i + ψ i + γ) * (if i = j then 1 else 0)) +
        (-(β * S t i) * ∑ k, a k * p k) ≤
      (1 : Matrix ι ι ℝ) i j +
        (β * S t i * (∑ k, a k) - (α t i + ψ i + γ) * (if i = j then 1 else 0))
    have hsurvival : 1 - (α t i + ψ i + γ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hremoval t ht i, hα t ht i, hψ i, hγ]
    by_cases hij : i = j
    · subst j
      simp only [Matrix.one_apply, ite_true, mul_one]
      constructor <;> nlinarith [hsurvival.1]
    · simp only [Matrix.one_apply, hij, ite_false, mul_zero]
      constructor <;> nlinarith
  have hstepI : ∀ t, t₀ ≤ t → ‖toLp q (I (t + 1))‖ ≤ c * ‖toLp q (I t)‖ := by
    intro t ht
    rw [hI t ht]
    exact (norm_mulVec_le q (A t) (I t)).trans
      (mul_le_mul_of_nonneg_right (hcontract t ht) (norm_nonneg _))
  have hstepδI : ∀ t, t₀ ≤ t → ‖toLp q (δI (t + 1))‖ ≤ c * ‖toLp q (δI t)‖ := by
    intro t ht
    rw [hδI t ht]
    exact (norm_mulVec_le_of_entrywise q (A t) (A t + Γ t)
      (fun i j => (hentry t ht i j).1) (fun i j => (hentry t ht i j).2) (δI t)).trans
      (mul_le_mul_of_nonneg_right (hcontract t ht) (norm_nonneg _))
  intro t ht
  exact ⟨geometric_bound t₀ c hc0.1 (fun t => ‖toLp q (I t)‖) hstepI t ht,
    geometric_bound t₀ c hc0.1 (fun t => ‖toLp q (δI t)‖) hstepδI t ht⟩

end WantedExt.Biology.MatrixNormContainmentWanted
