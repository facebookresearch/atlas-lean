/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.LogisticSIRThresholdBelyakov
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equilibria of the vaccinated logistic SIR model

These are the equilibrium, double-zero and saddle-node parts of the logistic SIR diagram.
The polynomial field and its absorbing extension have different zero sets: the origin
is stationary for the latter even when vaccination is positive.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Epidemiology.LogisticSIRDoubleZeroBifurcationWanted

open LogisticSIRThresholdBelyakovWanted

/-- Parameters of the logistic susceptible model without vaccination. -/
abbrev Params := LogisticSIRThresholdBelyakovWanted.Params
/-- Susceptible and infected population sizes, in that order. -/
abbrev State := ℝ × ℝ

/-- States with both populations nonnegative. -/
def quadrant : Set State := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

/-- Removal rate at reproduction parameter `r`. -/
def removal (q : Params) (r : ℝ) : ℝ := q.A * q.β / r

/-- The vaccinated equations before imposing absorption on the boundary. -/
def polynomialField (q : Params) (m r p : ℝ) (z : State) : State :=
  (z.1 * (q.A - z.1) - q.β * z.2 * z.1 - p * m,
    q.β * z.2 * z.1 - removal q r * z.2)

/-- On the boundary `S = 0`, only the infected population decays. -/
def extendedField (q : Params) (m r p : ℝ) (z : State) : State :=
  if z.1 = 0 then (0, -(removal q r) * z.2) else polynomialField q m r p z

/-- Vaccination level at the fold of the disease-free branches. -/
def pSN (q : Params) (m : ℝ) : ℝ := q.A ^ 2 / (4 * m)

/-- Vaccination level at which the endemic branch meets the disease-free axis. -/
def pT (q : Params) (m r : ℝ) : ℝ := q.A ^ 2 / m * (r - 1) / r ^ 2

/-- Lower disease-free branch for `p ≤ pSN q m`. -/
def E₀ (q : Params) (m p : ℝ) : State :=
  ((q.A - Real.sqrt (q.A ^ 2 - 4 * p * m)) / 2, 0)

/-- Upper disease-free branch for `p ≤ pSN q m`. -/
def E₁ (q : Params) (m p : ℝ) : State :=
  ((q.A + Real.sqrt (q.A ^ 2 - 4 * p * m)) / 2, 0)

/-- Formal endemic branch, including its continuation outside the quadrant. -/
def E₂ (q : Params) (m r p : ℝ) : State :=
  (removal q r / q.β,
    (-p * m * q.β ^ 2 + q.A * removal q r * q.β - removal q r ^ 2) /
      (q.β ^ 2 * removal q r))

/-- Jacobian of the polynomial field at `z`. -/
def linearization (q : Params) (r : ℝ) (z : State) : Matrix (Fin 2) (Fin 2) ℝ :=
  q.jacobian z + !![0, 0; 0, q.sigma + q.g - removal q r]

/-- Jacobian evaluated on the formal endemic branch. -/
def J (q : Params) (m r p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  linearization q r (E₂ q m r p)

private theorem axis (q : Params) {m : ℝ} (hm : 0 < m) (r p S : ℝ) :
    polynomialField q m r p (S, 0) = 0 ↔
      p ≤ pSN q m ∧ ((S, (0 : ℝ)) = E₀ q m p ∨ (S, (0 : ℝ)) = E₁ q m p) := by
  have hdisc : p ≤ pSN q m ↔ 0 ≤ q.A ^ 2 - 4 * p * m := by
    rw [pSN, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  simp only [polynomialField, Prod.mk_eq_zero, mul_zero, zero_mul, sub_zero, and_true,
    hdisc, E₀, E₁, Prod.mk.injEq]
  constructor
  · intro h
    have hs : (2 * S - q.A) ^ 2 = q.A ^ 2 - 4 * p * m := by linarith
    have hd := hs ▸ sq_nonneg (2 * S - q.A)
    refine ⟨hd, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (Real.sq_sqrt hd).symm) with h | h
    · right; linarith
    · left; linarith
  · rintro ⟨hd, h | h⟩ <;> rw [h] <;> linarith [Real.sq_sqrt hd]

private theorem endemic (q : Params) {m : ℝ} (hm : 0 < m) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    E₂ q m r p = (q.A / r, m * (pT q m r - p) / removal q r) := by
  have ha := q.A_pos
  have hb := q.β_pos
  apply Prod.ext <;> dsimp [E₂, removal, pT] <;> field_simp
  ring

/-- For positive birth and reproduction parameters and nonnegative vaccination, all
polynomial zeros lie on the three displayed branches. The endemic state is strictly
positive exactly above reproduction number one and below `pT`. In the nonnegative
quadrant the extension retains the positive-susceptible zeros and adds the origin. -/
theorem vaccination_equilibria (q : Params) {m r p : ℝ} (hm : 0 < m) (hr : 0 < r) (hp : 0 ≤ p) :
    (∀ z : State, polynomialField q m r p z = 0 ↔
      z = E₂ q m r p ∨ (p ≤ pSN q m ∧ (z = E₀ q m p ∨ z = E₁ q m p))) ∧
    ((0 < (E₂ q m r p).1 ∧ 0 < (E₂ q m r p).2) ↔ 1 < r ∧ p < pT q m r) ∧
    (∀ z ∈ quadrant, extendedField q m r p z = 0 ↔
      z = (0, 0) ∨ (0 < z.1 ∧ polynomialField q m r p z = 0)) := by
  have ha := q.A_pos
  have hb := q.β_pos
  have hc : 0 < removal q r := div_pos (mul_pos ha hb) hr
  have he : polynomialField q m r p (E₂ q m r p) = 0 := by
    apply Prod.ext <;> dsimp [polynomialField, E₂] <;> field_simp <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨S, I⟩
    by_cases hi : I = 0
    · subst I
      exact ⟨fun h => Or.inr ((axis q hm r p S).mp h), by
        rintro (h | h)
        · rw [h]; exact he
        · exact (axis q hm r p S).mpr h⟩
    · constructor
      · intro hz
        obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.mp hz
        change S * (q.A - S) - q.β * I * S - p * m = 0 at h₁
        change q.β * I * S - removal q r * I = 0 at h₂
        have hs : S = removal q r / q.β := by
          apply (eq_div_iff hb.ne').mpr
          apply mul_right_cancel₀ hi
          linarith
        left
        rw [hs] at h₁ ⊢
        simp only [E₂, Prod.mk.injEq, true_and]
        field_simp at h₁ ⊢
        linarith
      · rintro (h | ⟨_, h | h⟩)
        · rw [h]; exact he
        · exact False.elim (hi (congrArg Prod.snd h))
        · exact False.elim (hi (congrArg Prod.snd h))
  · rw [endemic q hm p hr]
    simp only [div_pos ha hr, true_and, lt_div_iff₀ hc, zero_mul,
      mul_pos_iff_of_pos_left hm, sub_pos]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    by_contra! hn
    have hh : pT q m r ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hn)) (sq_nonneg _)
    exact (hh.trans hp).not_gt h
  · rintro ⟨S, I⟩ hz
    by_cases hs : S = 0
    · subst S
      simp [extendedField, hc.ne']
    · have hS := lt_of_le_of_ne hz.1 (Ne.symm hs)
      simp [extendedField, hs, hS]

/-- At reproduction number two and the fold vaccination level for positive `m`,
the endemic branch meets the repeated root. The Jacobian there is nonzero but
squares to zero, and its characteristic polynomial is `X²`. -/
theorem vaccination_double_zero (q : Params) {m : ℝ} (hm : 0 < m) :
    E₂ q m 2 (pSN q m) = (q.A / 2, 0) ∧
    J q m 2 (pSN q m) ≠ 0 ∧
    J q m 2 (pSN q m) * J q m 2 (pSN q m) = 0 ∧
    (J q m 2 (pSN q m)).charpoly = Polynomial.X ^ 2 := by
  have ht : pT q m 2 = pSN q m := by unfold pT pSN; ring
  have he : E₂ q m 2 (pSN q m) = (q.A / 2, 0) := by
    rw [endemic q hm _ (by norm_num : (0 : ℝ) < 2), ht]
    simp
  have hj : J q m 2 (pSN q m) = !![0, -q.β * (q.A / 2); 0, 0] := by
    rw [J, he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [linearization, Params.jacobian, removal] <;> ring
  refine ⟨he, ?_, ?_, ?_⟩ <;> rw [hj]
  · intro h
    have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    simp [q.β_pos.ne', q.A_pos.ne'] at h₀
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- For positive `m`, the two disease-free roots at reproduction number two are distinct
below the fold for nonnegative vaccination and coalesce at the fold. Above it no positive
disease-free root exists for any positive reproduction parameter. The first component has
vaccination derivative `-m` and susceptible second derivative `-2` at the fold. -/
theorem vaccination_saddle_node (q : Params) {m : ℝ} (hm : 0 < m) :
    (∀ p : ℝ, 0 ≤ p → p < pSN q m → E₀ q m p ≠ E₁ q m p ∧
      polynomialField q m 2 p (E₀ q m p) = 0 ∧
      polynomialField q m 2 p (E₁ q m p) = 0) ∧
    E₀ q m (pSN q m) = (q.A / 2, 0) ∧
    E₁ q m (pSN q m) = (q.A / 2, 0) ∧
    (∀ r p : ℝ, 0 < r → pSN q m < p →
      ¬ ∃ S : ℝ, 0 < S ∧ polynomialField q m r p (S, 0) = 0) ∧
    HasDerivAt (fun p => (polynomialField q m 2 p (q.A / 2, 0)).1)
      (-m) (pSN q m) ∧
    HasDerivAt (fun S => deriv (fun s => (polynomialField q m 2 (pSN q m) (s, 0)).1) S)
      (-2) (q.A / 2) := by
  have hd : q.A ^ 2 - 4 * pSN q m * m = 0 := by unfold pSN; field_simp; ring
  refine ⟨?_, by simp [E₀, hd], by simp [E₁, hd], ?_, ?_, ?_⟩
  · intro p _ hp
    have hs := Real.sqrt_pos_of_pos (show 0 < q.A ^ 2 - 4 * p * m by
      rw [pSN, lt_div_iff₀ (by positivity)] at hp
      linarith)
    refine ⟨?_, (axis q hm 2 p _).mpr ⟨hp.le, Or.inl rfl⟩,
      (axis q hm 2 p _).mpr ⟨hp.le, Or.inr rfl⟩⟩
    intro h
    have hh := congrArg Prod.fst h
    dsimp [E₀, E₁] at hh
    linarith
  · rintro r p _ hp ⟨S, _, hz⟩
    exact hp.not_ge ((axis q hm r p S).mp hz).1
  · simpa [polynomialField] using (((hasDerivAt_id' (pSN q m)).mul_const m).const_sub
      (q.A / 2 * (q.A - q.A / 2)))
  · have h (S : ℝ) : deriv (fun s => (polynomialField q m 2 (pSN q m) (s, 0)).1) S =
        q.A - S - S := by
      have hS := hasDerivAt_id' S
      simpa [polynomialField, sub_eq_add_neg] using
        ((hS.fun_mul (hS.const_sub q.A)).sub_const (pSN q m * m)).deriv
    simp_rw [h]
    have hS := hasDerivAt_id' (q.A / 2)
    convert (hS.const_sub q.A).sub hS using 1
    norm_num

end WantedExt.Biology.Epidemiology.LogisticSIRDoubleZeroBifurcationWanted
