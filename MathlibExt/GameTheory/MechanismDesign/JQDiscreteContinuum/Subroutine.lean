/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetBounds
public import MathlibExt.GameTheory.MechanismDesign.JQPotentialDiminish

/-! # One iteration of SUBROUTINE: transported slack, feasibility and accounting (JQ §5.3–5.4)

Algorithm 2 (SUBROUTINE) of Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763v1) moves potential `∆`
from the discrete component `{F_i}` to the continuum `Cont(γ)`: Algorithm 3 (DIMINISH) lowers buyer
`i`'s potential `Ψ(p, F_i) = ln(1 + p (1 - F_i(p))/F_i(p))` by `∆_i` at every price `p ∈ (0, ū]`
(lines 4 and 8), with `∑ ∆_i = ∆`, and line 7 sets `R(γ̄) = R(γ) + ∆`. This file proves:

* **The distribution step at a price** (Lemma 16.3, `sum_pricingPotential_diminish`): if every
  new value is the closed form `p F_i / (p e^{-∆_i} + (p - 1) F_i (1 - e^{-∆_i}))` of the
  potential update and `∆_i ≤ Ψ(p, F_i)`, the new total potential equals the old total minus
`∑ ∆_i`.
  The offsets need not be nonnegative here: a negative sum raises the potential, unlike a step
  of Algorithm 3.
  This is a statement about CDF values at one price; it does not construct the new laws, and
  their regularity (Lemma 18) and constraint (C1) (Lemma 19) are not treated here.
* **Transported slack and feasibility** (Main Lemma 2.2 and §5.4.2): the slack
  `R(γ) + Ψ(p) ≤ R(p) - δ*` on `(1, u]` passes to `R(γ̄) + Ψ̄(p) ≤ R(p) - δ*` on `(1, ū]`, and
  constraint (C2) `R(max p γ̄) + Ψ̄(p) ≤ R(p)` holds for every `p > 1`, given `ū ≤ u`, `ū ≤ γ̄`
  (Lemma 16.1) and `Ψ̄ = 0` above `ū`. `diminish_slack` and `diminish_feasible` take the potentials
  as abstract functions with `Ψ̄ = Ψ - ∆` on `(0, ū]`; `diminish_slack_of_values` and
  `diminish_feasible_of_values` derive that identity from the distribution step.
* **Lemma 17 as accounting over given sequences**: if every iteration keeps `R(γ) + Ψ` fixed and
  the final potential is `0`, then `R(γ̂) = R(γ*) + Ψ*` (`R_output_eq`); if every iteration either
  lowers a nonnegative potential by `∆* > 0` or retires a buyer, the number of iterations is at
  most `Ψ*/∆* + n` (`iterations_le`). The sequences are hypotheses: these are inequalities over
  the given potentials and counts, not a proof that the algorithm's iterates satisfy them, that
  the choices of lines 3–5 are well defined, or that SUBROUTINE terminates.
-/

@[expose] public section

open Real Set

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant

/-! ### The distribution step at one price -/

/-- **Lemma 16.3 at one price.** Let `p > 0`, let each buyer `i ∈ s` have CDF value
`F_i(p) ∈ (0, 1]` and a real offset `∆_i ≤ Ψ(p, F_i)`, and let the new value be the closed form of
DIMINISH, `F̄_i(p) = p F_i(p) / (p e^{-∆_i} + (p - 1) F_i(p) (1 - e^{-∆_i}))`. Then
`∑ Ψ(p, F̄_i) = ∑ Ψ(p, F_i) - ∑ ∆_i`. In particular a negative sum raises the total.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Algorithm 3 (lines 4 and 8), Lemma 16.3
and Appendix F. The paper assigns nonnegative decrements to its buyers on `(0, ū]`. The present
identity evaluates arbitrary functions at one positive price; it does not construct a law. -/
theorem sum_pricingPotential_diminish {ι : Type*} (s : Finset ι) {F F' : ι → ℝ → ℝ}
    {Δ : ι → ℝ} {p : ℝ} (hp : 0 < p) (hF0 : ∀ i ∈ s, 0 < F i p) (hF1 : ∀ i ∈ s, F i p ≤ 1)
    (hΔ : ∀ i ∈ s, Δ i ≤ pricingPotential (F i) p)
    (hF' : ∀ i ∈ s, F' i p =
      p * F i p / (p * Real.exp (-Δ i) + (p - 1) * F i p * (1 - Real.exp (-Δ i)))) :
    ∑ i ∈ s, pricingPotential (F' i) p = ∑ i ∈ s, pricingPotential (F i) p - ∑ i ∈ s, Δ i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    pricingPotential_sub_of_le hp (hF0 i hi) (hF1 i hi) (hΔ i hi) (hF' i hi)

/-- A CDF value `1` has potential `0`. -/
private theorem pricingPotential_of_eq_one {F : ℝ → ℝ} {p : ℝ} (h : F p = 1) :
    pricingPotential F p = 0 := by
  simp [pricingPotential, h]

/-! ### Transported slack and feasibility -/

/-- **Main Lemma 2.2, abstract potentials.** If the new potential is `Ψ̄ = Ψ - ∆` on `(0, ū]` with
`ū ≤ u` and line 7 raises the continuum's budget by the same `∆`, the slack of constraint (C2)
on `(1, u]` passes to `(1, ū]`. No sign for the budget offset or the slack is assumed.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.4.2, Main Lemma 2, part 2.
Here the potential shift is a premise, unlike the construction in the paper. -/
theorem diminish_slack {Ψ Ψ' : ℝ → ℝ} {γ γ' u u' δ D : ℝ} (hRγ : R γ' = R γ + D)
    (hΨ : ∀ p ∈ Ioc 0 u', Ψ' p = Ψ p - D) (hu : u' ≤ u)
    (hslack : ∀ p ∈ Ioc 1 u, R γ + Ψ p ≤ R p - δ) :
    ∀ p ∈ Ioc 1 u', R γ' + Ψ' p ≤ R p - δ := by
  intro p hp
  rw [hRγ, hΨ p ⟨lt_trans zero_lt_one hp.1, hp.2⟩]
  have := hslack p ⟨hp.1, hp.2.trans hu⟩
  linarith

/-- **Feasibility of the new instance (§5.4.2), abstract potentials.** Under the hypotheses of
`diminish_slack`, with `δ ≥ 0`, the new support top `ū ≤ γ̄` and `Ψ̄ = 0` above `ū`,
constraint (C2) `R(max p γ̄) + Ψ̄(p) ≤ R(p)` holds at every finite real price `p > 1`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.4.2, Main Lemma 2. Only (C2)
is concluded, not regularity, (C1), or feasibility of an entire instance of (P1). -/
theorem diminish_feasible {Ψ Ψ' : ℝ → ℝ} {γ γ' u u' δ D : ℝ} (hRγ : R γ' = R γ + D)
    (hΨ : ∀ p ∈ Ioc 0 u', Ψ' p = Ψ p - D) (hu : u' ≤ u) (hδ : 0 ≤ δ)
    (hslack : ∀ p ∈ Ioc 1 u, R γ + Ψ p ≤ R p - δ) (hγ' : u' ≤ γ')
    (hΨtop : ∀ p, u' < p → Ψ' p = 0) {p : ℝ} (hp : 1 < p) :
    R (max p γ') + Ψ' p ≤ R p := by
  rcases le_or_gt p u' with h | h
  · rw [max_eq_right (h.trans hγ')]
    have := diminish_slack hRγ hΨ hu hslack p ⟨hp, h⟩
    linarith
  · rw [hΨtop p h, add_zero]
    exact strictAntiOn_R.antitoneOn hp (hp.trans_le (le_max_left _ _)) (le_max_left _ _)

/-- **Main Lemma 2.2 from the distribution step.** Buyers `i ∈ s` have CDF values `F_i(p) ∈ (0, 1]`
on `(0, ū]` and decrements `∆_i ≤ Ψ(p, F_i)` there with `∑ ∆_i = ∆`; the new values are the
closed form of DIMINISH; `R(γ̄) = R(γ) + ∆` and `ū ≤ u`. Then the slack of (C2) for the total
potential passes from `(1, u]` to `(1, ū]`. The equality for the total is derived from the
individual update values, not assumed.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.4.2, Main Lemma 2, part 2,
using Lemma 16.3. The finite sums here allow signed offsets and assume only the local
value conditions, not that the functions define a regular distribution. -/
theorem diminish_slack_of_values {ι : Type*} (s : Finset ι) {F F' : ι → ℝ → ℝ} {Δ : ι → ℝ}
    {γ γ' u u' δ D : ℝ} (hRγ : R γ' = R γ + D) (hΔsum : ∑ i ∈ s, Δ i = D) (hu : u' ≤ u)
    (hF0 : ∀ p ∈ Ioc 0 u', ∀ i ∈ s, 0 < F i p) (hF1 : ∀ p ∈ Ioc 0 u', ∀ i ∈ s, F i p ≤ 1)
    (hΔ : ∀ p ∈ Ioc 0 u', ∀ i ∈ s, Δ i ≤ pricingPotential (F i) p)
    (hF' : ∀ p ∈ Ioc 0 u', ∀ i ∈ s, F' i p =
      p * F i p / (p * Real.exp (-Δ i) + (p - 1) * F i p * (1 - Real.exp (-Δ i))))
    (hslack : ∀ p ∈ Ioc 1 u, R γ + ∑ i ∈ s, pricingPotential (F i) p ≤ R p - δ) :
    ∀ p ∈ Ioc 1 u', R γ' + ∑ i ∈ s, pricingPotential (F' i) p ≤ R p - δ :=
  diminish_slack hRγ (fun p hp => by
    rw [sum_pricingPotential_diminish s hp.1 (hF0 p hp) (hF1 p hp) (hΔ p hp) (hF' p hp), hΔsum])
    hu hslack

/-- **Feasibility (§5.4.2) from the distribution step.** Under the hypotheses of
`diminish_slack_of_values`, with `δ ≥ 0`, `ū ≤ γ̄` and every new CDF equal to `1` above `ū`,
constraint (C2) holds for the total new potential at every finite real price `p > 1`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.4.2, Main Lemma 2. This is the
(C2) comparison under the given local values and above-top condition. It neither constructs
the next buyer laws nor proves (C1). -/
theorem diminish_feasible_of_values {ι : Type*} (s : Finset ι) {F F' : ι → ℝ → ℝ} {Δ : ι → ℝ}
    {γ γ' u u' δ D : ℝ} (hRγ : R γ' = R γ + D) (hΔsum : ∑ i ∈ s, Δ i = D) (hu : u' ≤ u)
    (hδ : 0 ≤ δ) (hF0 : ∀ p ∈ Ioc 0 u', ∀ i ∈ s, 0 < F i p)
    (hF1 : ∀ p ∈ Ioc 0 u', ∀ i ∈ s, F i p ≤ 1)
    (hΔ : ∀ p ∈ Ioc 0 u', ∀ i ∈ s, Δ i ≤ pricingPotential (F i) p)
    (hF' : ∀ p ∈ Ioc 0 u', ∀ i ∈ s, F' i p =
      p * F i p / (p * Real.exp (-Δ i) + (p - 1) * F i p * (1 - Real.exp (-Δ i))))
    (hslack : ∀ p ∈ Ioc 1 u, R γ + ∑ i ∈ s, pricingPotential (F i) p ≤ R p - δ)
    (hγ' : u' ≤ γ') (htop : ∀ p, u' < p → ∀ i ∈ s, F' i p = 1) {p : ℝ} (hp : 1 < p) :
    R (max p γ') + ∑ i ∈ s, pricingPotential (F' i) p ≤ R p :=
  diminish_feasible (Ψ := fun p => ∑ i ∈ s, pricingPotential (F i) p) hRγ (fun p hp => by
    rw [sum_pricingPotential_diminish s hp.1 (hF0 p hp) (hF1 p hp) (hΔ p hp) (hF' p hp), hΔsum])
    hu hδ hslack hγ' (fun p hp => Finset.sum_eq_zero fun i hi =>
      pricingPotential_of_eq_one (htop p hp i hi)) hp

/-! ### Lemma 17 over given sequences -/

/-- **Lemma 17, accounting.** If every iteration keeps `R(γ) + Ψ` fixed and the final potential
is `0`, then `R(γ_N) = R(γ_0) + Ψ_0`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.3, Lemma 17. The paper also
obtains its terminal continuous instance. Here the `N` steps and vanishing final potential
are premises. -/
theorem R_output_eq {γ Ψ : ℕ → ℝ} {N : ℕ}
    (hstep : ∀ k < N, R (γ (k + 1)) + Ψ (k + 1) = R (γ k) + Ψ k) (hN : Ψ N = 0) :
    R (γ N) = R (γ 0) + Ψ 0 := by
  have key : ∀ k ≤ N, R (γ k) + Ψ k = R (γ 0) + Ψ 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep k (by omega), ih (by omega)]
  have := key N le_rfl
  rw [hN, add_zero] at this
  exact this

/-- **Lemma 17, iteration count.** If each iteration keeps the potential `f` and the number `c` of
buyers with positive potential from increasing, and either lowers the potential by `∆ > 0` or
retires a buyer, and the potential after `N` iterations is nonnegative, then
`N ≤ f 0 / ∆ + c 0`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.3, Lemma 17. This proves the
count bound for a given prefix satisfying the progress hypotheses. It is not an existence
or termination theorem for the full update algorithm. -/
theorem iterations_le {f : ℕ → ℝ} {c : ℕ → ℕ} {D : ℝ} {N : ℕ} (hD : 0 < D)
    (hf0 : 0 ≤ f N) (hmono : ∀ k < N, f (k + 1) ≤ f k ∧ c (k + 1) ≤ c k)
    (hprog : ∀ k < N, f (k + 1) ≤ f k - D ∨ c (k + 1) < c k) :
    (N : ℝ) ≤ f 0 / D + c 0 := by
  have key : ∀ k ≤ N, f k / D + (c k : ℝ) + k ≤ f 0 / D + c 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ih := ih (by omega)
      obtain ⟨hf, hc⟩ := hmono k (by omega)
      have hcR : (c (k + 1) : ℝ) ≤ c k := by exact_mod_cast hc
      push_cast
      rcases hprog k (by omega) with h | h
      · have : f (k + 1) / D ≤ f k / D - 1 := by
          rw [div_le_iff₀ hD, sub_mul, div_mul_cancel₀ _ hD.ne', one_mul]
          linarith
        linarith
      · have hc1 : (c (k + 1) : ℝ) + 1 ≤ c k := by exact_mod_cast h
        have : f (k + 1) / D ≤ f k / D := div_le_div_of_nonneg_right hf hD.le
        linarith
  have := key N le_rfl
  have h1 : 0 ≤ f N / D := div_nonneg hf0 hD.le
  have h2 : (0 : ℝ) ≤ c N := Nat.cast_nonneg _
  linarith

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
