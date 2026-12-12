/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control reproduction number in the SEQAIJR model

The infected coordinates are `(E,Q,A,I,J)`. Their nonlinear incidence differs from
its disease-free linearization by the susceptible fraction `S/N`. When the five exit rates are
nonzero, solving `K V = F` gives a next-generation matrix whose only potentially nonzero row is
the first. Its spectral radius is the absolute value of its first diagonal entry, `Rc`.
Differentiating this entry yields both intervention thresholds. No positivity assumption on
the quarantine threshold is required.

Source: S. S. Nadim, I. Ghosh and J. Chattopadhyay, *Short-term predictions and
prevention strategies for COVID-19: A model based study*, arXiv:2003.08150v3, p. 7,
system (2.8); see §§3.2 and 3.5 for the thresholds, <https://arxiv.org/abs/2003.08150v3>.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SEQAIJRControlReproduction

open Matrix MathlibExt.Biology.Epidemiology

/-- Parameters of system (2.8): recruitment `Λ`, mortality `μ`, transmission `β`, relative
infectiousness `rQ,rA,rJ`, quarantine and isolation rates `γ₁,γ₂`, progression rates `k₁,k₂`,
asymptomatic fraction `p`, recovery rates `σ₁,…,σ₄`, and excess mortality `δ` in isolation.
The data are real; hypotheses on their values are imposed at the results that use them. -/
structure Parameters where
  Λ : ℝ
  μ : ℝ
  β : ℝ
  rQ : ℝ
  rA : ℝ
  rJ : ℝ
  γ₁ : ℝ
  γ₂ : ℝ
  k₁ : ℝ
  k₂ : ℝ
  p : ℝ
  σ₁ : ℝ
  σ₂ : ℝ
  σ₃ : ℝ
  σ₄ : ℝ
  δ : ℝ

namespace Parameters

/-- Total exit rate `γ₁ + k₁ + μ` from exposure. -/
noncomputable def a (P : Parameters) := P.γ₁ + (P.k₁ + P.μ)
/-- Total exit rate `k₂ + σ₁ + μ` from quarantine. -/
noncomputable def q (P : Parameters) := P.k₂ + P.σ₁ + P.μ
/-- Total exit rate `σ₂ + μ` from asymptomatic infection. -/
noncomputable def s (P : Parameters) := P.σ₂ + P.μ
/-- Total exit rate `γ₂ + σ₃ + μ` from symptomatic infection. -/
noncomputable def i (P : Parameters) := P.γ₂ + (P.σ₃ + P.μ)
/-- Total exit rate `δ + σ₄ + μ` from isolation. -/
noncomputable def j (P : Parameters) := P.δ + P.σ₄ + P.μ

end Parameters

/-- Infected coordinates `(E,Q,A,I,J)` of a state ordered `(S,E,Q,A,I,J,R)`. -/
def infected (x : Fin 7 → ℝ) : Fin 5 → ℝ := ![x 1, x 2, x 3, x 4, x 5]

/-- System (2.8), ordered `(S,E,Q,A,I,J,R)`. The incidence is
`L = β S (I + rQ Q + rA A + rJ J)/N`, where `N` sums all seven coordinates. The rates are
`Λ-L-μS`, `L-aE`, `γ₁E-qQ`, `p k₁E-sA`, `(1-p)k₁E-iI`, `k₂Q+γ₂I-jJ`,
`σ₁Q+σ₂A+σ₃I+σ₄J-μR`. Division is totalized at zero; the model uses `N > 0`. -/
noncomputable def field (P : Parameters) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let L := (x 0 / (∑ n, x n)) * P.β * (x 4 + P.rQ * x 2 + P.rA * x 3 + P.rJ * x 5)
  ![P.Λ - L - P.μ * x 0, L - P.a * x 1, P.γ₁ * x 1 - P.q * x 2,
    P.p * P.k₁ * x 1 - P.s * x 3, (1 - P.p) * P.k₁ * x 1 - P.i * x 4,
    P.k₂ * x 2 + P.γ₂ * x 4 - P.j * x 5,
    P.σ₁ * x 2 + P.σ₂ * x 3 + P.σ₃ * x 4 + P.σ₄ * x 5 - P.μ * x 6]

/-- The field sums to `Λ - μ N - δ J`: internal transitions cancel. -/
theorem sum_field (P : Parameters) (x : Fin 7 → ℝ) :
    ∑ n, field P x n = P.Λ - P.μ * (∑ n, x n) - P.δ * x 5 := by
  simp [field, Fin.sum_univ_succ, Parameters.a, Parameters.q, Parameters.s, Parameters.i,
    Parameters.j]
  ring

/-- For `μ ≠ 0`, a state with all five infected coordinates zero is stationary exactly when
its susceptible population is `Λ/μ` and its recovered population is zero (Nadim et al., §3.2). -/
theorem diseaseFree_iff (P : Parameters) (hμ : P.μ ≠ 0) (S R : ℝ) :
    field P ![S, 0, 0, 0, 0, 0, R] = 0 ↔ S = P.Λ / P.μ ∧ R = 0 := by
  constructor
  · intro h
    have hS : P.Λ - P.μ * S = 0 := by simpa [field] using congrFun h 0
    have hR : R = 0 := by simpa [field, hμ] using congrFun h 6
    exact ⟨(eq_div_iff hμ).2 (by linarith), hR⟩
  · rintro ⟨rfl, rfl⟩
    funext n
    fin_cases n <;> simp [field]
    field_simp
    ring

/-- `F` at the fully susceptible state: row `E` is `β (0,rQ,rA,1,rJ)` and the other rows vanish.
Infected coordinates are ordered `(E,Q,A,I,J)` throughout (Nadim et al., §3.2). -/
noncomputable def infectionMatrix (P : Parameters) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun n => if n = 0 then ![0, P.β * P.rQ, P.β * P.rA, P.β, P.β * P.rJ] else 0

/-- `V` in §3.2: diagonal `(a,q,s,i,j)`; off diagonal, the entries from `E` to `Q,A,I`
are `-γ₁,-p k₁,-(1-p)k₁`, and from `Q,I` to `J` are `-k₂,-γ₂`. All others are zero. -/
noncomputable def transferMatrix (P : Parameters) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![P.a, 0, 0, 0, 0; -P.γ₁, P.q, 0, 0, 0; -(P.p * P.k₁), 0, P.s, 0, 0;
    -((1 - P.p) * P.k₁), 0, 0, P.i, 0; 0, -P.k₂, 0, -P.γ₂, P.j]

/-- The infected field is exactly `(S/N) F y - V y`, where `y = (E,Q,A,I,J)`.
In particular, the incidence uses the full population, not just the susceptible and infectious. -/
theorem infected_field (P : Parameters) (x : Fin 7 → ℝ) :
    infected (field P x) = (x 0 / ∑ n, x n) • (infectionMatrix P *ᵥ infected x) -
      transferMatrix P *ᵥ infected x := by
  funext n
  fin_cases n <;> simp [infected, field, infectionMatrix, transferMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ] <;> ring

/-- At an infection-free state with susceptible population `S ≠ 0` and no recovered individuals,
the infected-coordinate Jacobian is `F - V`. The derivative of `S/N` contributes nothing:
it multiplies the zero new-infection vector. Take `S = Λ/μ` at the disease-free equilibrium. -/
theorem hasFDerivAt_infectedField (P : Parameters) (S : ℝ) (hS : S ≠ 0) :
    HasFDerivAt (fun y : Fin 5 → ℝ => infected (field P ![S, y 0, y 1, y 2, y 3, y 4, 0]))
      ((infectionMatrix P).toLin'.toContinuousLinearMap -
       (transferMatrix P).toLin'.toContinuousLinearMap) 0 := by
  let F := (infectionMatrix P).toLin'.toContinuousLinearMap
  let V := (transferMatrix P).toLin'.toContinuousLinearMap
  let scale (y : Fin 5 → ℝ) := S / (S + ∑ n, y n)
  have he : (fun y : Fin 5 → ℝ => infected (field P ![S, y 0, y 1, y 2, y 3, y 4, 0])) =
      fun y => scale y • F y - V y := by
    funext y
    rw [infected_field]
    have hy : infected ![S, y 0, y 1, y 2, y 3, y 4, 0] = y := by
      funext n
      fin_cases n <;> rfl
    simp [hy, scale, F, V, Fin.sum_univ_succ]
  have hd : DifferentiableAt ℝ scale 0 := by
    dsimp [scale]
    fun_prop (disch := simpa using hS)
  have hF : HasFDerivAt (fun y => scale y • F y) F 0 := by
    simpa [scale, hS] using hd.hasFDerivAt.smul (F.hasFDerivAt (x := 0))
  rw [he]
  exact hF.sub V.hasFDerivAt

namespace Parameters

/-- Quarantine-path weight `(rQ + k₂ rJ/j)/q`, including subsequent isolation. -/
noncomputable def quarantineWeight (P : Parameters) := (P.rQ + P.k₂ * (P.rJ / P.j)) / P.q
/-- Symptomatic-path weight `(1 + γ₂ rJ/j)/i`, including subsequent isolation. -/
noncomputable def symptomaticWeight (P : Parameters) := (P.γ₂ * (P.rJ / P.j) + 1) / P.i
/-- Contribution outside the quarantine branch, `p k₁ rA/s + (1-p) k₁ (1+γ₂ rJ/j)/i`. -/
noncomputable def otherWeight (P : Parameters) :=
  P.p * P.k₁ * (P.rA / P.s) + (1 - P.p) * P.k₁ * P.symptomaticWeight

end Parameters

/-- The control reproduction formula of §3.2, grouped by paths out of `E`:
`β [γ₁ (rQ + k₂ rJ/j)/q + p k₁ rA/s + (1-p) k₁ (1+γ₂ rJ/j)/i]/a`.
With all five exit rates `a,q,s,i,j` nonzero, the next-generation spectral radius is `|Rc|`;
it equals `Rc` when `Rc ≥ 0`. -/
noncomputable def Rc (P : Parameters) := P.β * ((P.γ₁ * P.quarantineWeight + P.otherWeight) / P.a)

/-- The five contributions in the order of the source: `Q,A,I`, then the two paths to `J`. -/
theorem Rc_five_terms (P : Parameters) : Rc P = P.β / P.a *
    (P.rQ * P.γ₁ / P.q + P.rA * P.p * P.k₁ / P.s + (1 - P.p) * P.k₁ / P.i +
      P.rJ * P.γ₁ * P.k₂ / (P.q * P.j) + P.rJ * (1 - P.p) * P.k₁ * P.γ₂ / (P.i * P.j)) := by
  simp only [Rc, Parameters.quarantineWeight, Parameters.otherWeight, Parameters.symptomaticWeight,
    div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- When all five exit rates `a,q,s,i,j` are nonzero, only the first row of `F V⁻¹` can be
nonzero. Its entries for `E,Q,A,I,J` are `Rc`, `β (rQ+k₂ rJ/j)/q`, `β rA/s`,
`β (1+γ₂ rJ/j)/i` and `β rJ/j`. -/
theorem nextGeneration_eq (P : Parameters) (ha : P.a ≠ 0) (hq : P.q ≠ 0) (hs : P.s ≠ 0)
    (hi : P.i ≠ 0) (hj : P.j ≠ 0) :
    infectionMatrix P * (transferMatrix P)⁻¹ = fun n => if n = 0 then
      ![Rc P, P.β * P.quarantineWeight, P.β * (P.rA / P.s), P.β * P.symptomaticWeight,
        P.β * (P.rJ / P.j)] else 0 := by
  let K : Matrix (Fin 5) (Fin 5) ℝ := fun n => if n = 0 then
    ![Rc P, P.β * P.quarantineWeight, P.β * (P.rA / P.s), P.β * P.symptomaticWeight,
      P.β * (P.rJ / P.j)] else 0
  have htri : (transferMatrix P).IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  have hdet : IsUnit (transferMatrix P).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_of_isLowerTriangular _ htri]
    simp [transferMatrix, Fin.prod_univ_succ, ha, hq, hs, hi, hj]
  have hK : K * transferMatrix P = infectionMatrix P := by
    ext n m
    rw [Matrix.mul_apply]
    fin_cases n <;> fin_cases m <;>
      simp [K, infectionMatrix, transferMatrix, Fin.sum_univ_succ, Rc,
        Parameters.otherWeight, Parameters.quarantineWeight, Parameters.symptomaticWeight] <;>
      field_simp [ha, hq, hs, hi, hj] <;> ring
  change _ = K
  rw [← hK, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- For nonzero exit rates, the next-generation spectral radius is `|Rc|`. Thus it is exactly
`Rc` where the five route contributions are nonnegative. -/
theorem R0_eq_abs_Rc (P : Parameters) (ha : P.a ≠ 0) (hq : P.q ≠ 0) (hs : P.s ≠ 0)
    (hi : P.i ≠ 0) (hj : P.j ≠ 0) : NextGenerationMatrix.R0 (infectionMatrix P)
      (transferMatrix P) = |Rc P| := by
  let K := infectionMatrix P * (transferMatrix P)⁻¹
  have hK := nextGeneration_eq P ha hq hs hi hj
  have entry (n m : Fin 5) : K.map (algebraMap ℝ ℂ) n m =
      if n = 0 then ((![Rc P, P.β * P.quarantineWeight, P.β * (P.rA / P.s),
        P.β * P.symptomaticWeight, P.β * (P.rJ / P.j)] m : ℝ) : ℂ) else 0 := by
    change ((K n m : ℝ) : ℂ) = _
    dsimp only [K]
    rw [hK]
    by_cases hn : n = 0 <;> simp [hn]
  have htri : (K.map (algebraMap ℝ ℂ)).IsUpperTriangular := by
    intro n m hmn
    have hn : n ≠ 0 := fun h => by subst n; exact Fin.not_lt_zero _ hmn
    simp only [entry, hn, ↓reduceIte]
  have hchar : (K.map (algebraMap ℝ ℂ)).charpoly =
      (Polynomial.X - Polynomial.C (Rc P : ℂ)) * Polynomial.X ^ 4 := by
    rw [Matrix.charpoly_of_isUpperTriangular _ htri]
    simp [Fin.prod_univ_succ, pow_succ, mul_assoc]
    simp [K, hK]
  have hspec : spectrum ℂ (K.map (algebraMap ℝ ℂ)) = {0, (Rc P : ℂ)} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
    simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero, or_comm]
  change (spectralRadius ℂ (K.map (algebraMap ℝ ℂ))).toReal = _
  rw [spectralRadius_eq_of_unital, hspec, iSup_insert, iSup_singleton]
  simp

/-- With positive exit rates, nonnegative transmission and progression rates and modifiers,
and `0 ≤ p ≤ 1`, the spectral radius is the five-term `Rc` without an absolute value. -/
theorem R0_eq_Rc (P : Parameters) (ha : 0 < P.a) (hq : 0 < P.q) (hs : 0 < P.s)
    (hi : 0 < P.i) (hj : 0 < P.j) (hβ : 0 ≤ P.β) (hrQ : 0 ≤ P.rQ) (hrA : 0 ≤ P.rA)
    (hrJ : 0 ≤ P.rJ) (hk₁ : 0 ≤ P.k₁) (hk₂ : 0 ≤ P.k₂) (hγ₁ : 0 ≤ P.γ₁)
    (hγ₂ : 0 ≤ P.γ₂) (hp₀ : 0 ≤ P.p) (hp₁ : P.p ≤ 1) :
    NextGenerationMatrix.R0 (infectionMatrix P) (transferMatrix P) = Rc P := by
  rw [R0_eq_abs_Rc P ha.ne' hq.ne' hs.ne' hi.ne' hj.ne', abs_of_nonneg]
  rw [Rc_five_terms]
  have : 0 ≤ 1 - P.p := sub_nonneg.mpr hp₁
  positivity

/-- The quarantine threshold in §3.5, in factored form: `q B/(k₁+μ) - k₂ rJ/j`, where
`B = p k₁ rA/s + (1-p) k₁ (1+γ₂ rJ/j)/i`. This value need not be positive. -/
noncomputable def quarantineThreshold (P : Parameters) :=
  P.q / (P.k₁ + P.μ) * P.otherWeight - P.k₂ * (P.rJ / P.j)

/-- When `q ≠ 0` and `k₁ + μ ≠ 0`, the factored quarantine threshold equals the expanded
formula in §3.5. Its second bracket is a difference, not a sum. -/
theorem quarantineThreshold_eq (P : Parameters) (hq : P.q ≠ 0) (hb : P.k₁ + P.μ ≠ 0) :
    quarantineThreshold P = P.q / (P.k₁ + P.μ) *
      (P.rA * P.p * P.k₁ / P.s + (1 - P.p) * P.k₁ / P.i) +
      P.rJ * P.q / ((P.k₁ + P.μ) * P.j) *
        ((1 - P.p) * P.k₁ * P.γ₂ / P.i - P.k₂ * (P.k₁ + P.μ) / P.q) := by
  have hcancel : P.q / (P.k₁ + P.μ) * (P.k₂ * (P.k₁ + P.μ) / P.q) = P.k₂ := by
    field_simp
  unfold quarantineThreshold Parameters.otherWeight Parameters.symptomaticWeight
  conv_lhs => rhs; lhs; rw [← hcancel]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- The isolation threshold in §3.5 is `j/(σ₃+μ)`. -/
noncomputable def isolationThreshold (P : Parameters) := P.j / (P.σ₃ + P.μ)

private theorem hasDerivAt_affineRatio (u v b x : ℝ) (hx : x + b ≠ 0) :
    HasDerivAt (fun t => (t * u + v) / (t + b)) ((b * u - v) / (x + b) ^ 2) x := by
  have hn : HasDerivAt (fun t => t * u + v) u x := by
    simpa using ((hasDerivAt_id' x).mul_const u).add_const v
  have hd : HasDerivAt (fun t : ℝ => t + b) 1 x := (hasDerivAt_id' x).add_const b
  apply (hn.div hd hx).congr_deriv
  ring

private theorem centerQuarantine (r c w b q : ℝ) (hb : b ≠ 0) (hq : q ≠ 0) :
    b * ((r + c) / q) - w = b / q * (r - (q / b * w - c)) := by
  field_simp
  ring

/-- Holding every other parameter fixed, `∂Rc/∂γ₁ = β (k₁+μ)/(q a²) (rQ-rγ₁)`
when `a,q,k₁+μ` are nonzero (Nadim et al., §3.5). -/
theorem hasDerivAt_Rc_quarantine (P : Parameters) (ha : P.a ≠ 0) (hq : P.q ≠ 0)
    (hb : P.k₁ + P.μ ≠ 0) : HasDerivAt (fun g => Rc { P with γ₁ := g })
      (P.β * ((P.k₁ + P.μ) / P.q) / P.a ^ 2 * (P.rQ - quarantineThreshold P)) P.γ₁ := by
  apply ((hasDerivAt_affineRatio P.quarantineWeight P.otherWeight (P.k₁ + P.μ) P.γ₁ ha).const_mul
    P.β).congr_deriv
  rw [show (P.k₁ + P.μ) * P.quarantineWeight - P.otherWeight =
      (P.k₁ + P.μ) / P.q * (P.rQ - quarantineThreshold P) from
    centerQuarantine _ _ _ _ _ hb hq]
  change P.β * (((P.k₁ + P.μ) / P.q * (P.rQ - quarantineThreshold P)) / P.a ^ 2) = _
  ring

/-- Holding every other parameter fixed, `∂Rc/∂γ₂` is `rJ-rγ₂` times
`β (1-p) k₁ (σ₃+μ)/(a j i²)` when `i,j,σ₃+μ` are nonzero. The formula includes `p = 1`.
Source: Nadim et al., §3.5. -/
theorem hasDerivAt_Rc_isolation (P : Parameters) (hi : P.i ≠ 0) (hj : P.j ≠ 0)
    (hc : P.σ₃ + P.μ ≠ 0) : HasDerivAt (fun g => Rc { P with γ₂ := g })
      (P.β * ((1 - P.p) * P.k₁) * ((P.σ₃ + P.μ) / P.j) / P.a / P.i ^ 2 *
        (P.rJ - isolationThreshold P)) P.γ₂ := by
  have h := hasDerivAt_affineRatio (P.rJ / P.j) 1 (P.σ₃ + P.μ) P.γ₂ hi
  have hnum : HasDerivAt (fun g => P.γ₁ * P.quarantineWeight +
      (P.p * P.k₁ * (P.rA / P.s) + (1 - P.p) * P.k₁ *
       ((g * (P.rJ / P.j) + 1) / (g + (P.σ₃ + P.μ)))))
      ((1 - P.p) * P.k₁ * (((P.σ₃ + P.μ) * (P.rJ / P.j) - 1) / P.i ^ 2)) P.γ₂ :=
    (((h.const_mul ((1 - P.p) * P.k₁)).const_add (P.p * P.k₁ * (P.rA / P.s))).const_add
      (P.γ₁ * P.quarantineWeight))
  apply ((hnum.div_const P.a).const_mul P.β).congr_deriv
  rw [show (P.σ₃ + P.μ) * (P.rJ / P.j) - 1 =
      (P.σ₃ + P.μ) / P.j * (P.rJ - isolationThreshold P) by
    unfold isolationThreshold
    field_simp]
  ring

private theorem sign_trichotomy (c x t : ℝ) (hc : 0 < c) :
    (c * (x - t) < 0 ↔ x < t) ∧ (c * (x - t) = 0 ↔ x = t) ∧ (0 < c * (x - t) ↔ t < x) := by
  simp [mul_neg_iff, hc, not_lt_of_ge hc.le, mul_pos_iff_of_pos_left hc, hc.ne', sub_eq_zero]

/-- Quarantining exposed individuals strictly decreases `Rc` exactly below the quarantine
threshold, is neutral at equality, and strictly increases `Rc` exactly above it. This requires
`β,q,k₁+μ > 0` and `a ≠ 0`, but not `rγ₁ > 0` (Nadim et al., §3.5). -/
theorem quarantine_threshold (P : Parameters) (hβ : 0 < P.β) (ha : P.a ≠ 0)
    (hq : 0 < P.q) (hb : 0 < P.k₁ + P.μ) :
    let D := deriv (fun g => Rc { P with γ₁ := g }) P.γ₁
    (D < 0 ↔ P.rQ < quarantineThreshold P) ∧ (D = 0 ↔ P.rQ = quarantineThreshold P) ∧
      (0 < D ↔ quarantineThreshold P < P.rQ) := by
  dsimp only
  rw [(hasDerivAt_Rc_quarantine P ha hq.ne' hb.ne').deriv]
  apply sign_trichotomy
  exact div_pos (mul_pos hβ (div_pos hb hq)) (sq_pos_of_ne_zero ha)

/-- The analogous strict isolation sign test holds for `β,a,j,σ₃+μ > 0`, `i ≠ 0`, and a
positive symptomatic pathway `(1-p)k₁ > 0`. Without that pathway the derivative vanishes,
regardless of `rJ` (Nadim et al., §3.5). -/
theorem isolation_threshold (P : Parameters) (hβ : 0 < P.β) (ha : 0 < P.a) (hi : P.i ≠ 0)
    (hj : 0 < P.j) (hc : 0 < P.σ₃ + P.μ) (hpath : 0 < (1 - P.p) * P.k₁) :
    let D := deriv (fun g => Rc { P with γ₂ := g }) P.γ₂
    (D < 0 ↔ P.rJ < isolationThreshold P) ∧ (D = 0 ↔ P.rJ = isolationThreshold P) ∧
      (0 < D ↔ isolationThreshold P < P.rJ) := by
  dsimp only
  rw [(hasDerivAt_Rc_isolation P hi hj.ne' hc.ne').deriv]
  apply sign_trichotomy
  exact div_pos (div_pos (mul_pos (mul_pos hβ hpath) (div_pos hc hj)) ha) (sq_pos_of_ne_zero hi)

end Domains.Biology.Epidemiology.SEQAIJRControlReproduction
