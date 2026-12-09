/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.OjaRuleTendstoOja
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Subtractive versus multiplicative synaptic normalization

`WantedExt.Biology.SynapticNormalizationWanted.subtractiveField` projects a Hebbian field
onto the zero-sum subspace, and
`WantedExt.Biology.SynapticNormalizationWanted.IsSubtractiveSolution` specifies its ODE
with two-sided derivatives at all nonnegative times.

## Main results

`WantedExt.Biology.SynapticNormalizationWanted.subtractive_vs_multiplicative_normalization`
compares the two flows for `n ≥ 2` and positive `a`, `b`, `τ`, `S`: it gives the spectrum
of `a I + b 11ᵀ`, Oja convergence for positive initial coordinate sum, conservation of the
subtractive coordinate sum, and exponential growth of every nonzero zero-sum perturbation.

The private lemmas
`WantedExt.Biology.SynapticNormalizationWanted.uniform_mulVec` and
`WantedExt.Biology.SynapticNormalizationWanted.uniform_top` compute the matrix action and
its simple top eigenvector.
`WantedExt.Biology.SynapticNormalizationWanted.subtractive_formula` computes the projected
field, and `WantedExt.Biology.SynapticNormalizationWanted.subtractive_evolution` proves
sum conservation and the exponential solution using a compensating exponential.

Source: K. D. Miller and D. J. C. MacKay, "The role of constraints in Hebbian learning",
Neural Computation 6(1) (1994), 100–126, https://doi.org/10.1162/neco.1994.6.1.100,
§2.1 (equations 2.2 and 2.4: subtractive normalization with n = (1, …, 1)ᵀ conserves n · w),
§2.3.3 (zero-sum eigenvectors of C grow at their unconstrained rate) and §4.1
(the multiplicative rule with k = 1, for which it credits Oja (1982) with convergence
to the principal eigenvector). The source does not prove the clauses specific to
`Q = a I + b 11ᵀ` (its spectrum, the field `a (w - e)`, the explicit solution and the
norm growth) or the convergence of every solution with positive initial coordinate sum.

Source: P. Dayan and L. F. Abbott, Theoretical Neuroscience, MIT Press (2001),
Ch. 8, §8.2.
-/

@[expose] public section

namespace WantedExt.Biology.SynapticNormalizationWanted

open Matrix Filter Topology WantedExt.Biology.Neuroscience.OjaRuleWanted

/-- Subtractive normalization projects the Hebbian field onto the zero-sum subspace. -/
noncomputable def subtractiveField {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) : Fin n → ℝ :=
  Q *ᵥ w - ((∑ i, (Q *ᵥ w) i) / (n : ℝ)) • (fun _ => 1)

/-- `w` solves the subtractively normalized Hebbian ODE
$w'(t) = \tau^{-1} \cdot \mathrm{subtractiveField}(Q, w(t))$ at every time $t \ge 0$ (two-sided
derivative, also at $t = 0$), where
$\mathrm{subtractiveField}(Q, x) = Q x - \big((\sum_i (Q x)_i) / n\big) \cdot \mathbf{1}$. -/
def IsSubtractiveSolution {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (w : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt w (τ⁻¹ • subtractiveField Q (w t)) t

private theorem uniform_mulVec (n : ℕ) (a b : ℝ) (v : Fin n → ℝ) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • vecMulVec (fun _ => 1) (fun _ => 1)) *ᵥ v =
      a • v + (b * ((fun _ => 1) ⬝ᵥ v)) • (fun _ => 1) := by
  simp [add_mulVec, smul_mulVec, vecMulVec_mulVec, smul_smul]

private theorem uniform_top (n : ℕ) (hn : 0 < (n : ℝ)) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    IsTopEigenvector
      (a • 1 + b • vecMulVec (fun _ => 1) (fun _ => 1) : Matrix (Fin n) (Fin n) ℝ)
      (a + (n : ℝ) * b) ((Real.sqrt (n : ℝ))⁻¹ • (fun _ => 1)) := by
  let u : Fin n → ℝ := fun _ => 1
  let c : Fin n → ℝ := (Real.sqrt (n : ℝ))⁻¹ • u
  have huu : u ⬝ᵥ u = (n : ℝ) := by simp [u, dotProduct]
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn.le
  have huc : u ⬝ᵥ c = (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ := by
    simp [c, dotProduct_smul, huu, smul_eq_mul, mul_comm]
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rw [uniform_mulVec]
    change a • c + (b * (u ⬝ᵥ c)) • u = (a + (n : ℝ) * b) • c
    rw [huc]
    ext i
    simp only [c, Pi.add_apply, Pi.smul_apply, u, smul_eq_mul]
    ring
  · change c ⬝ᵥ c = 1
    simp only [c, smul_dotProduct, dotProduct_smul, huu, smul_eq_mul]
    field_simp
    nlinarith [hsq]
  · intro v hv
    rw [uniform_mulVec] at hv
    have hi (i : Fin n) : a * v i + b * (u ⬝ᵥ v) = (a + (n : ℝ) * b) * v i := by
      simpa [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hv i
    refine ⟨(u ⬝ᵥ v) / Real.sqrt (n : ℝ), ?_⟩
    ext i
    change v i = ((u ⬝ᵥ v) / Real.sqrt (n : ℝ)) * ((Real.sqrt (n : ℝ))⁻¹ * 1)
    have heq : b * ((n : ℝ) * v i) = b * (u ⬝ᵥ v) := by nlinarith [hi i]
    have heq' := mul_left_cancel₀ hb.ne' heq
    field_simp
    rw [hsq]
    nlinarith [heq']
  · intro μ v hv0 hv
    rw [uniform_mulVec] at hv
    change a • v + (b * (u ⬝ᵥ v)) • u = μ • v at hv
    have hsum := congrArg (fun x => u ⬝ᵥ x) hv
    simp only [dotProduct_add, dotProduct_smul, huu, smul_eq_mul] at hsum
    by_cases hs : u ⬝ᵥ v = 0
    · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra h
        apply hv0
        ext i
        simpa using not_exists.mp h i
      have hvi : a * v i + b * (u ⬝ᵥ v) = μ * v i := by
        simpa [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hv i
      rw [hs, mul_zero, add_zero] at hvi
      have hm : a = μ := (mul_right_cancel₀ hi hvi)
      rw [← hm]
      exact le_add_of_nonneg_right (mul_nonneg hn.le hb.le)
    · have hm : a + (n : ℝ) * b = μ := by
        apply mul_right_cancel₀ hs
        nlinarith [hsum]
      exact hm.ge

private theorem subtractive_formula (n : ℕ) (hn : 0 < (n : ℝ)) (a b : ℝ)
    (v : Fin n → ℝ) :
    subtractiveField
      (a • 1 + b • vecMulVec (fun _ => 1) (fun _ => 1) : Matrix (Fin n) (Fin n) ℝ) v =
      a • (v - (((fun _ => 1) ⬝ᵥ v) / (n : ℝ)) • (fun _ => 1)) := by
  let Q : Matrix (Fin n) (Fin n) ℝ := a • 1 + b • vecMulVec (fun _ => 1) (fun _ => 1)
  have hsum : (∑ i, (Q *ᵥ v) i) =
      (a + (n : ℝ) * b) * ((fun _ => 1) ⬝ᵥ v) := by
    simp only [Q, uniform_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [dotProduct, mul_add, mul_comm, mul_left_comm]
  rw [subtractiveField, hsum, uniform_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  field_simp [hn.ne']
  ring

private theorem subtractive_evolution (n : ℕ) (hn : 0 < (n : ℝ)) (a b τ S : ℝ)
    (w : ℝ → Fin n → ℝ)
    (hw : IsSubtractiveSolution
      (a • 1 + b • vecMulVec (fun _ => 1) (fun _ => 1)) τ w)
    (hw0 : (fun _ => 1) ⬝ᵥ w 0 = S) :
    ∀ t : ℝ, 0 ≤ t → (fun _ => 1) ⬝ᵥ w t = S ∧
      w t - (S / (n : ℝ)) • (fun _ => 1) =
        Real.exp ((a / τ) * t) • (w 0 - (S / (n : ℝ)) • (fun _ => 1)) := by
  let u : Fin n → ℝ := fun _ => 1
  let Q : Matrix (Fin n) (Fin n) ℝ := a • 1 + b • vecMulVec u u
  let e : Fin n → ℝ := (S / (n : ℝ)) • u
  have huu : u ⬝ᵥ u = (n : ℝ) := by simp [u, dotProduct]
  have hz (v : Fin n → ℝ) : u ⬝ᵥ subtractiveField Q v = 0 := by
    rw [subtractive_formula n hn a b]
    change u ⬝ᵥ (a • (v - ((u ⬝ᵥ v) / (n : ℝ)) • u)) = 0
    rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, huu]
    simp [smul_eq_mul, hn.ne']
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun r => u ⬝ᵥ w r) 0 s := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt s (hw s hs)
    convert h using 1
    · ext r
      simp [u, dotProduct]
    · have hzero : ∑ i, subtractiveField Q (w s) i = 0 := by
        simpa [u, dotProduct] using hz (w s)
      change 0 = ∑ i, τ⁻¹ * subtractiveField Q (w s) i
      simp only [← Finset.mul_sum, hzero, mul_zero]
  have hsum (t : ℝ) (ht : 0 ≤ t) : u ⬝ᵥ w t = S := by
    rw [← hw0]
    refine (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) ?_ ht (le_refl 0)
    intro s hs
    simpa using (hd s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Ici (0 : ℝ) s hs)
  have hdev (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun r => w r - e) ((a / τ) • (w s - e)) s := by
    have h := (hw s hs).sub_const e
    rw [subtractive_formula n hn a b] at h
    change HasDerivAt (fun r => w r - e)
      (τ⁻¹ • a • (w s - ((u ⬝ᵥ w s) / (n : ℝ)) • u)) s at h
    rw [hsum s hs] at h
    simpa only [e, smul_smul, div_eq_mul_inv, mul_comm] using h
  let f : ℝ → Fin n → ℝ := fun s => Real.exp (-((a / τ) * s)) • (w s - e)
  have hf (s : ℝ) (hs : 0 ≤ s) : HasDerivAt f 0 s := by
    have he := ((hasDerivAt_id s).const_mul (a / τ)).neg.exp
    convert he.smul (hdev s hs) using 1
    · ext r; rfl
    · simp only [smul_smul]
      rw [← add_smul]
      change 0 = (Real.exp (-((a / τ) * s)) * (a / τ) +
        Real.exp (-((a / τ) * s)) * -((a / τ) * 1)) • (w s - e)
      have hc : Real.exp (-((a / τ) * s)) * (a / τ) +
          Real.exp (-((a / τ) * s)) * -((a / τ) * 1) = 0 := by ring
      rw [hc, zero_smul]
  intro t ht
  refine ⟨hsum t ht, ?_⟩
  have hft : f t = f 0 := by
    refine (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt) ?_ ht (le_refl 0)
    intro s hs
    simpa using (hf s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Ici (0 : ℝ) s hs)
  have hft' : Real.exp (-((a / τ) * t)) • (w t - e) = w 0 - e := by
    simpa [f] using hft
  have h := congrArg (fun v => Real.exp ((a / τ) * t) • v) hft'
  simpa [smul_smul, ← Real.exp_add] using h

/-- Subtractive versus multiplicative synaptic weight normalization. For `n ≥ 2` and
`a, b, τ, S > 0`, the symmetric positive definite correlation matrix `Q = a I + b 11ᵀ`
has simple leading eigenvalue `a + n b` and uniform unit eigenvector `c = n⁻¹ᐟ² 1`;
the zero-sum subspace has eigenvalue `a < a + n b`.

Multiplicative normalization preserves `c`, and every solution with positive initial
coordinate sum converges to `c`. Here `IsOjaSolution (τ⁻¹ • Q) w` expresses exactly
`τ w' = ojaField Q w`. Subtractive normalization preserves the sum-`S` hyperplane,
has uniform equilibrium `e = (S/n) 1`, and on that hyperplane its field is `a (w - e)`.
Every solution there has deviation `exp ((a/τ) t) • (w(0) - e)`; every nonzero zero-sum
perturbation yields such a solution and grows exponentially at the positive rate `a/τ`.
The norm in the growth clause may be the usual product norm, since the scalar growth
identity holds for every norm.

Source: K. D. Miller and D. J. C. MacKay, "The role of constraints in Hebbian learning",
Neural Computation 6(1) (1994), 100–126, https://doi.org/10.1162/neco.1994.6.1.100,
§2.1 (equations 2.2 and 2.4: subtractive normalization with n = (1, …, 1)ᵀ conserves n · w),
§2.3.3 (zero-sum eigenvectors of C grow at their unconstrained rate) and §4.1
(the multiplicative rule with k = 1, for which it credits Oja (1982) with convergence
to the principal eigenvector). The source does not prove the clauses specific to
`Q = a I + b 11ᵀ` (its spectrum, the field `a (w - e)`, the explicit solution and the
norm growth) or the convergence of every solution with positive initial coordinate sum.

Source: P. Dayan and L. F. Abbott, Theoretical Neuroscience, MIT Press (2001),
Ch. 8, §8.2. -/
public theorem subtractive_vs_multiplicative_normalization
    (n : ℕ) (hn : 2 ≤ n) (a b τ S : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hS : 0 < S) :
    let u : Fin n → ℝ := fun _ => 1
    let Q : Matrix (Fin n) (Fin n) ℝ := a • 1 + b • vecMulVec u u
    let c : Fin n → ℝ := (Real.sqrt (n : ℝ))⁻¹ • u
    let e : Fin n → ℝ := (S / (n : ℝ)) • u
    (Qᵀ = Q ∧ Q.PosDef ∧ IsTopEigenvector Q (a + (n : ℝ) * b) c ∧
      a < a + (n : ℝ) * b ∧
      ∀ δ : Fin n → ℝ, u ⬝ᵥ δ = 0 → Q *ᵥ δ = a • δ) ∧
    (ojaField Q c = 0 ∧
      ∀ w : ℝ → Fin n → ℝ, IsOjaSolution (τ⁻¹ • Q) w →
        0 < u ⬝ᵥ w 0 → Tendsto w atTop (𝓝 c)) ∧
    ((∀ v : Fin n → ℝ, u ⬝ᵥ subtractiveField Q v = 0) ∧
      subtractiveField Q e = 0 ∧
      (∀ v : Fin n → ℝ, u ⬝ᵥ v = S → subtractiveField Q v = a • (v - e)) ∧
      ∀ w : ℝ → Fin n → ℝ, IsSubtractiveSolution Q τ w → u ⬝ᵥ w 0 = S →
        ∀ t : ℝ, 0 ≤ t → u ⬝ᵥ w t = S ∧
          w t - e = Real.exp ((a / τ) * t) • (w 0 - e)) ∧
    (0 < a / τ ∧
      ∀ δ : Fin n → ℝ, u ⬝ᵥ δ = 0 → δ ≠ 0 →
        IsSubtractiveSolution Q τ (fun t => e + Real.exp ((a / τ) * t) • δ) ∧
        ∀ t : ℝ, 0 ≤ t →
          ‖Real.exp ((a / τ) * t) • δ‖ = Real.exp ((a / τ) * t) * ‖δ‖ ∧
          (0 < t → ‖δ‖ < ‖Real.exp ((a / τ) * t) • δ‖))
    := by
  intro u Q c e
  have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have huu : u ⬝ᵥ u = (n : ℝ) := by simp [u, dotProduct]
  have he : u ⬝ᵥ e = S := by
    apply mul_left_cancel₀ hS.ne'
    simp [e, dotProduct_smul, huu, smul_eq_mul, hn'.ne']
  have hpd : Q.PosDef := by
    have houter : (vecMulVec u u).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star u
    exact (Matrix.PosDef.one.smul ha).add_posSemidef (houter.smul hb.le)
  have htop : IsTopEigenvector Q (a + (n : ℝ) * b) c := uniform_top n hn' a b ha hb
  have hz (v : Fin n → ℝ) : u ⬝ᵥ subtractiveField Q v = 0 := by
    rw [subtractive_formula n hn' a b]
    change u ⬝ᵥ (a • (v - ((u ⬝ᵥ v) / (n : ℝ)) • u)) = 0
    rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, huu]
    simp [smul_eq_mul, hn'.ne']
  have hfield (v : Fin n → ℝ) (hv : u ⬝ᵥ v = S) :
      subtractiveField Q v = a • (v - e) := by
    rw [subtractive_formula n hn' a b]
    change a • (v - ((u ⬝ᵥ v) / (n : ℝ)) • u) = a • (v - e)
    rw [hv]
  refine ⟨⟨?_, hpd, htop, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨hz, ?_, hfield, ?_⟩,
    div_pos ha hτ, ?_⟩
  · simp [Q]
  · exact lt_add_of_pos_right a (mul_pos hn' hb)
  · intro δ hδ
    rw [uniform_mulVec]
    change a • δ + (b * (u ⬝ᵥ δ)) • u = a • δ
    simp [hδ]
  · rw [ojaField, htop.mulVec_eq, dotProduct_smul, htop.unit]
    simp
  · intro w hw hw0
    have hscaled : IsTopEigenvector (τ⁻¹ • Q) (τ⁻¹ * (a + (n : ℝ) * b)) c := by
      convert uniform_top n hn' (τ⁻¹ * a) (τ⁻¹ * b)
        (mul_pos (inv_pos.mpr hτ) ha) (mul_pos (inv_pos.mpr hτ) hb) using 1
      · simp only [Q, u, smul_add, smul_smul]
      · ring
    have hproj : w 0 ⬝ᵥ c = (Real.sqrt (n : ℝ))⁻¹ * (u ⬝ᵥ w 0) := by
      simp [c, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    apply (tendsto_oja (hpd.posSemidef.smul (inv_pos.mpr hτ).le) hscaled hw).1
    rw [hproj]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.2 hn')) hw0
  · rw [hfield e he]
    simp
  · intro w hw hw0
    exact subtractive_evolution n hn' a b τ S w hw hw0
  · intro δ hδ hδ0
    refine ⟨?_, ?_⟩
    · intro t ht
      have hsum : u ⬝ᵥ (e + Real.exp ((a / τ) * t) • δ) = S := by
        simp [dotProduct_add, dotProduct_smul, he, hδ, smul_eq_mul]
      have hd := ((((hasDerivAt_id t).const_mul (a / τ)).exp).smul_const δ).const_add e
      convert hd using 1
      · ext s; rfl
      · rw [hfield _ hsum]
        simp only [add_sub_cancel_left, smul_smul]
        congr 1
        simp only [mul_one, div_eq_mul_inv]
        dsimp only [id]
        ring
    · intro t ht
      have hnorm : ‖Real.exp ((a / τ) * t) • δ‖ = Real.exp ((a / τ) * t) * ‖δ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine ⟨hnorm, ?_⟩
      intro ht0
      rw [hnorm]
      have hg : 1 < Real.exp ((a / τ) * t) := Real.one_lt_exp_iff.mpr
        (mul_pos (div_pos ha hτ) ht0)
      have hd : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
      nlinarith

end WantedExt.Biology.SynapticNormalizationWanted
