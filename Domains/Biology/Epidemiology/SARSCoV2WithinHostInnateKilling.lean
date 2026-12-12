/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Analysis.ODE.GatedOrthantInvariance

/-!
# SARS-CoV-2 within-host model with density-dependent innate killing

The within-host model of SARS-CoV-2 shedding used by Goyal, Reeves, Cardozo-Ojeda, Schiffer and
Mayer: susceptible target cells `S`, infected cells `I`, free virus `V`, two precursor
compartments `M₁`, `M₂` and virus-specific effector cells `E`, with an innate killing rate
`δ I^k` that depends on the density of infected cells and a saturating adaptive killing rate
`m E^r / (E^r + φ^r)`.

## Main definitions

* `IsSolution`: a solution of the model on `[0, ∞)` from the source's initial state.

## Main results

* `IsSolution.targetCellLimited`: with `k = 0` and `m = 0`, `(S, I, V)` solves the
  target-cell-limited model.
* `nonneg_of_hasDerivWithinAt`, `IsSolution.nonneg`: solutions starting in the nonnegative
  orthant stay there, and `S` is nonincreasing.
* `exists_pos_eigenvalue_iff`: in the target-cell-limited model with the target cells frozen at
  `S₀`, the linear system of the infected compartments has a positive eigenvalue exactly when
  `β π S₀ / (γ δ) > 1`.
* `strictMonoOn_innateKillingRate`: for `k > 0` the per-cell innate killing rate `δ I^k`
  increases with the density of infected cells.

## References

* A. Goyal, D. B. Reeves, E. F. Cardozo-Ojeda, J. T. Schiffer and B. T. Mayer, "Viral load and
  contact heterogeneity predict SARS-CoV-2 transmission and super-spreading events", eLife 10
  (2021) e63537, https://doi.org/10.7554/eLife.63537, Materials and methods, "SARS-CoV-2
  within-host model" and "Influenza within-host model".
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SARSCoV2WithinHostInnateKilling

open Set Matrix

/-- **The SARS-CoV-2 within-host model with density-dependent innate killing.** The functions
`S, I, V, M₁, M₂, E : ℝ → ℝ` (susceptible target cells, infected cells, free virus, the two
precursor compartments and the virus-specific effector cells) solve the model from the source's
initial state, with infection rate `β`, per-cell virus production `π`, virus clearance `γ`,
innate killing rate `δ` with density exponent `k`, maximal adaptive killing `m` with Hill
coefficient `r` and half-saturation effector level `φ`, precursor proliferation `ω`, transition
rate `q` and effector death rate `δ_E`:

* `S(0) = 10⁷`, `I(0) = 1`, `V(0) = π I(0) / γ`, `M₁(0) = 1`, `M₂(0) = 0` and `E(0) = 0`;
* at every `t ≥ 0` (one-sided at `t = 0`),

$$
\begin{aligned}
\dot S &= -\beta V S, &
\dot I &= \beta V S - \delta I^{k} I - m \frac{E^{r}}{E^{r} + \phi^{r}} I, &
\dot V &= \pi I - \gamma V,\\
\dot M_1 &= \omega I M_1 - q M_1, &
\dot M_2 &= q (M_1 - M_2), &
\dot E &= q M_2 - \delta_E E.
\end{aligned}
$$

The powers are real powers (`Real.rpow`); for a negative base they follow Lean's convention,
which only matters off the nonnegative orthant. Also `0 ^ x = 0` for `x ≠ 0`, which matters only
for a negative exponent (the source fixes `r = 10`), and a quotient by `0` is `0`. The source writes
`c` for the clearance rate `γ` in the initial condition `V(0) = π I(0) / c`.

Source: A. Goyal, D. B. Reeves, E. F. Cardozo-Ojeda, J. T. Schiffer and B. T. Mayer, "Viral load
and contact heterogeneity predict SARS-CoV-2 transmission and super-spreading events", eLife 10
(2021) e63537, https://doi.org/10.7554/eLife.63537, Materials and methods, "SARS-CoV-2
within-host model". -/
def IsSolution (β π γ δ k m r φ ω q δE : ℝ) (S I V M₁ M₂ E : ℝ → ℝ) : Prop :=
  (S 0 = 10 ^ 7 ∧ I 0 = 1 ∧ V 0 = π * I 0 / γ ∧ M₁ 0 = 1 ∧ M₂ 0 = 0 ∧ E 0 = 0) ∧
    ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt S (-(β * V t * S t)) (Ici 0) t ∧
      HasDerivWithinAt I
        (β * V t * S t - δ * I t ^ k * I t - m * (E t ^ r / (E t ^ r + φ ^ r)) * I t)
        (Ici 0) t ∧
      HasDerivWithinAt V (π * I t - γ * V t) (Ici 0) t ∧
      HasDerivWithinAt M₁ (ω * I t * M₁ t - q * M₁ t) (Ici 0) t ∧
      HasDerivWithinAt M₂ (q * (M₁ t - M₂ t)) (Ici 0) t ∧
      HasDerivWithinAt E (q * M₂ t - δE * E t) (Ici 0) t

/-- **Reduction to the target-cell-limited model.** With `k = 0` and `m = 0` the innate killing
rate is constant and the adaptive response is absent, and `(S, I, V)` solves the
target-cell-limited model `Ṡ = -β V S`, `İ = β V S - δ I`, `V̇ = π I - γ V` on `[0, ∞)` from
`S(0) = 10⁷`, `I(0) = 1`, `V(0) = π I(0) / γ`.

The initial values are those of `IsSolution`; the source runs the reduced model for influenza
from other initial values.

Source: A. Goyal, D. B. Reeves, E. F. Cardozo-Ojeda, J. T. Schiffer and B. T. Mayer, eLife 10
(2021) e63537, Materials and methods, "Influenza within-host model" (the model with `k = 0` and
`m = 0`). -/
theorem IsSolution.targetCellLimited {β π γ δ r φ ω q δE : ℝ} {S I V M₁ M₂ E : ℝ → ℝ}
    (h : IsSolution β π γ δ 0 0 r φ ω q δE S I V M₁ M₂ E) :
    (S 0 = 10 ^ 7 ∧ I 0 = 1 ∧ V 0 = π * I 0 / γ) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt S (-(β * V t * S t)) (Ici 0) t ∧
        HasDerivWithinAt I (β * V t * S t - δ * I t) (Ici 0) t ∧
        HasDerivWithinAt V (π * I t - γ * V t) (Ici 0) t := by
  obtain ⟨⟨hS0, hI0, hV0, -⟩, hd⟩ := h
  refine ⟨⟨hS0, hI0, hV0⟩, fun t ht => ?_⟩
  obtain ⟨hS, hI, hV, -⟩ := hd t ht
  refine ⟨hS, ?_, hV⟩
  simpa [Real.rpow_zero] using hI

/-- Nonnegativity for a time-dependent linear field `y ↦ A(t) y` with nonnegative off-diagonal
entries and entries bounded on compact time intervals in `[0, ∞)`. -/
private theorem nonneg_of_linear {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ s u : ℝ, 0 ≤ s → ∃ C : ℝ, ∀ t ∈ Icc s u, ∀ i j, |A t i j| ≤ C)
    (hoff : ∀ t ∈ Ici (0 : ℝ), ∀ i j, i ≠ j → 0 ≤ A t i j)
    {x : ℝ → Fin n → ℝ} (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (A t *ᵥ x t) (Ici 0) t)
    (h0 : ∀ i, 0 ≤ x 0 i) : ∀ t ∈ Ici (0 : ℝ), ∀ i, 0 ≤ x t i := by
  intro t ht
  refine MathlibExt.Analysis.ODE.preserves_nonnegative_of_lipschitzOnWith_of_inward
    (f := fun t y => A t *ᵥ y) ordConnected_Ici ?_ ?_ hx self_mem_Ici h0 t ht ht
  · intro s hs u _ _ R
    obtain ⟨C, hC⟩ := hA s u hs
    refine ⟨⟨n * max C 0, mul_nonneg (Nat.cast_nonneg n) (le_max_right C 0)⟩, fun τ hτ => ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun y _ z _ => ?_
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (le_max_right C 0)) (norm_nonneg _))).2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    calc |∑ j, A τ i j * (y - z) j| ≤ ∑ j, |A τ i j * (y - z) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, max C 0 * ‖y - z‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul ((hC τ hτ i j).trans (le_max_left _ _))
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - z) j) (abs_nonneg _)
            (le_max_right _ _)
      _ = n * max C 0 * ‖y - z‖ := by simp [mul_assoc]
  · intro τ hτ y hy i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp [hi]
    · exact mul_nonneg (hoff τ hτ i j hij) (hy j)

/-- A function with a one-sided derivative within `[0, ∞)` at every `t ≥ 0`, composed with a
continuous map, is bounded on each compact interval `[s, u]` with `s ≥ 0`. -/
private theorem exists_bound_comp {f g d : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (d t) (Ici 0) t) (s u : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℝ, ∀ t ∈ Icc s u, |g (f t)| ≤ C := by
  have hc : ContinuousOn (g ∘ f) (Icc s u) := by
    refine hg.comp_continuousOn fun t ht => ?_
    exact ((hf t (hs.trans ht.1)).continuousWithinAt).mono fun τ hτ => hs.trans hτ.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨C, fun t ht => by simpa [Real.norm_eq_abs] using hC t ht⟩

/-- **Nonnegativity of the model** (derived here). Let the infection rate `β`, the virus
production `π`, the half-saturation level `φ`, the transition rate `q` and the density exponent
`k` be nonnegative; the other parameters are arbitrary. If `S, I, V, M₁, M₂, E` satisfy the
equations of the model (those of `IsSolution`) at every `t ≥ 0` (one-sided at `t = 0`) and are
nonnegative at `t = 0`, then they are nonnegative at every `t ≥ 0`, and `S` is nonincreasing on
`[0, ∞)`: the nonnegative orthant is forward invariant.

Source: derived here; the source states the model, not this property. -/
theorem nonneg_of_hasDerivWithinAt {β π γ δ k m r φ ω q δE : ℝ} {S I V M₁ M₂ E : ℝ → ℝ}
    (hβ : 0 ≤ β) (hπ : 0 ≤ π) (hk : 0 ≤ k) (hφ : 0 ≤ φ) (hq : 0 ≤ q)
    (hS : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt S (-(β * V t * S t)) (Ici 0) t)
    (hI : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt I
      (β * V t * S t - δ * I t ^ k * I t - m * (E t ^ r / (E t ^ r + φ ^ r)) * I t) (Ici 0) t)
    (hV : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (π * I t - γ * V t) (Ici 0) t)
    (hM₁ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt M₁ (ω * I t * M₁ t - q * M₁ t) (Ici 0) t)
    (hM₂ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt M₂ (q * (M₁ t - M₂ t)) (Ici 0) t)
    (hE : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt E (q * M₂ t - δE * E t) (Ici 0) t)
    (h0 : 0 ≤ S 0 ∧ 0 ≤ I 0 ∧ 0 ≤ V 0 ∧ 0 ≤ M₁ 0 ∧ 0 ≤ M₂ 0 ∧ 0 ≤ E 0) :
    (∀ t ∈ Ici (0 : ℝ), 0 ≤ S t ∧ 0 ≤ I t ∧ 0 ≤ V t ∧ 0 ≤ M₁ t ∧ 0 ≤ M₂ t ∧ 0 ≤ E t) ∧
      AntitoneOn S (Ici 0) := by
  obtain ⟨hS0, hI0, hV0, hM₁0, hM₂0, hE0⟩ := h0
  -- The precursor and effector compartments `(M₁, M₂, E)`.
  have hA := nonneg_of_linear (x := fun t => ![M₁ t, M₂ t, E t])
    (fun t => !![ω * I t - q, 0, 0; q, -q, 0; 0, q, -δE]) (fun s u hs => by
      obtain ⟨C, hC⟩ := exists_bound_comp continuous_id hI s u hs
      refine ⟨|ω| * C + |q| + |δE|, fun t ht i j => ?_⟩
      have hIC : |I t| ≤ C := hC t ht
      have hC0 : 0 ≤ C := (abs_nonneg _).trans hIC
      have e1 : |ω * I t - q| ≤ |ω| * C + |q| + |δE| := by
        calc |ω * I t - q| ≤ |ω * I t| + |q| := abs_sub _ _
          _ ≤ |ω| * C + |q| + |δE| := by
            rw [abs_mul]; nlinarith [abs_nonneg ω, abs_nonneg δE]
      have e2 : |q| ≤ |ω| * C + |q| + |δE| := by
        nlinarith [abs_nonneg ω, abs_nonneg δE]
      have e3 : |δE| ≤ |ω| * C + |q| + |δE| := by
        nlinarith [abs_nonneg ω, abs_nonneg q]
      have e0 : (0 : ℝ) ≤ |ω| * C + |q| + |δE| := (abs_nonneg _).trans e2
      fin_cases i <;> fin_cases j <;> simp [e0, e1, e2, e3])
    (fun t _ i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
    (fun t ht => by
      refine hasDerivWithinAt_pi.2 fun i => ?_
      fin_cases i
      · exact (hM₁ t ht).congr_deriv (by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
      · exact (hM₂ t ht).congr_deriv (by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
      · exact (hE t ht).congr_deriv (by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring))
    (fun i => by fin_cases i <;> simp [hM₁0, hM₂0, hE0])
  have hM₁n : ∀ t ∈ Ici (0 : ℝ), 0 ≤ M₁ t := fun t ht => by simpa using hA t ht 0
  have hM₂n : ∀ t ∈ Ici (0 : ℝ), 0 ≤ M₂ t := fun t ht => by simpa using hA t ht 1
  have hEn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ E t := fun t ht => by simpa using hA t ht 2
  -- The susceptible cells `S`.
  have hB := nonneg_of_linear (x := fun t => ![S t]) (fun t => !![-(β * V t)])
    (fun s u hs => by
      obtain ⟨C, hC⟩ := exists_bound_comp continuous_id hV s u hs
      refine ⟨|β| * C, fun t ht i j => ?_⟩
      have hVC : |V t| ≤ C := hC t ht
      fin_cases i; fin_cases j
      simpa [abs_mul] using mul_le_mul_of_nonneg_left hVC (abs_nonneg β))
    (fun t _ i j hij => absurd (Subsingleton.elim i j) hij)
    (fun t ht => by
      refine hasDerivWithinAt_pi.2 fun i => ?_
      fin_cases i
      exact (hS t ht).congr_deriv (by simp [Matrix.mulVec, dotProduct]))
    (fun i => by fin_cases i; simpa using hS0)
  have hSn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ S t := fun t ht => by simpa using hB t ht 0
  -- The infected cells and the virus `(I, V)`.
  have hC := nonneg_of_linear (x := fun t => ![I t, V t])
    (fun t => !![-(δ * I t ^ k + m * (E t ^ r / (E t ^ r + φ ^ r))), β * S t; π, -γ])
    (fun s u hs => by
      obtain ⟨Ck, hCk⟩ := exists_bound_comp (Real.continuous_rpow_const hk) hI s u hs
      obtain ⟨CS, hCS⟩ := exists_bound_comp continuous_id hS s u hs
      refine ⟨|δ| * Ck + |m| + |β| * CS + |π| + |γ|, fun t ht i j => ?_⟩
      have ht0 : (0 : ℝ) ≤ t := hs.trans ht.1
      have hk' : |I t ^ k| ≤ Ck := hCk t ht
      have hS' : |S t| ≤ CS := hCS t ht
      have hCk0 : 0 ≤ Ck := (abs_nonneg _).trans hk'
      have hCS0 : 0 ≤ CS := (abs_nonneg _).trans hS'
      have hEr : 0 ≤ E t ^ r := Real.rpow_nonneg (hEn t ht0) r
      have hφr : 0 ≤ φ ^ r := Real.rpow_nonneg hφ r
      have hH : |E t ^ r / (E t ^ r + φ ^ r)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg hEr (add_nonneg hEr hφr))]
        exact div_le_one_of_le₀ (le_add_of_nonneg_right hφr) (add_nonneg hEr hφr)
      have hδk : |δ * I t ^ k| ≤ |δ| * Ck := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hk' (abs_nonneg δ)
      have hmH : |m * (E t ^ r / (E t ^ r + φ ^ r))| ≤ |m| := by
        rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left hH (abs_nonneg m)
      have hβS : |β * S t| ≤ |β| * CS := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hS' (abs_nonneg β)
      have hc : |δ * I t ^ k + m * (E t ^ r / (E t ^ r + φ ^ r))| ≤ |δ| * Ck + |m| :=
        (abs_add_le _ _).trans (add_le_add hδk hmH)
      have p1 := mul_nonneg (abs_nonneg δ) hCk0
      have p2 := mul_nonneg (abs_nonneg β) hCS0
      have a1 := abs_nonneg m
      have a2 := abs_nonneg π
      have a3 := abs_nonneg γ
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, abs_neg] <;> linarith)
    (fun t ht i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa using mul_nonneg hβ (hSn t ht)
      · simpa using hπ
      · exact absurd rfl hij)
    (fun t ht => by
      refine hasDerivWithinAt_pi.2 fun i => ?_
      fin_cases i
      · exact (hI t ht).congr_deriv (by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
      · exact (hV t ht).congr_deriv (by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring))
    (fun i => by fin_cases i <;> simp [hI0, hV0])
  have hIn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ I t := fun t ht => by simpa using hC t ht 0
  have hVn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t := fun t ht => by simpa using hC t ht 1
  refine ⟨fun t ht => ⟨hSn t ht, hIn t ht, hVn t ht, hM₁n t ht, hM₂n t ht, hEn t ht⟩, ?_⟩
  -- `S` is nonincreasing, since `Ṡ = -β V S ≤ 0`.
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (hS t ht).continuousWithinAt) ?_ ?_
  · rw [interior_Ici]
    exact fun t ht => ((hS t (le_of_lt ht)).hasDerivAt
      (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    have ht0 : t ∈ Ici (0 : ℝ) := le_of_lt ht
    rw [((hS t ht0).hasDerivAt (Ici_mem_nhds ht)).deriv, neg_nonpos]
    exact mul_nonneg (mul_nonneg hβ (hVn t ht0)) (hSn t ht0)

/-- **Nonnegativity along the model** (derived here). Under the hypotheses of
`nonneg_of_hasDerivWithinAt` (`β, π, φ, q, k ≥ 0`) and `γ ≥ 0`, so that the initial virus
`V(0) = π I(0) / γ` is nonnegative, a solution of the model (`IsSolution`) is nonnegative at
every `t ≥ 0`, and `S` is nonincreasing on `[0, ∞)`.

Source: derived here; the source states the model, not this property. -/
theorem IsSolution.nonneg {β π γ δ k m r φ ω q δE : ℝ} {S I V M₁ M₂ E : ℝ → ℝ}
    (h : IsSolution β π γ δ k m r φ ω q δE S I V M₁ M₂ E)
    (hβ : 0 ≤ β) (hπ : 0 ≤ π) (hγ : 0 ≤ γ) (hk : 0 ≤ k) (hφ : 0 ≤ φ) (hq : 0 ≤ q) :
    (∀ t ∈ Ici (0 : ℝ), 0 ≤ S t ∧ 0 ≤ I t ∧ 0 ≤ V t ∧ 0 ≤ M₁ t ∧ 0 ≤ M₂ t ∧ 0 ≤ E t) ∧
      AntitoneOn S (Ici 0) := by
  obtain ⟨⟨hS0, hI0, hV0, hM₁0, hM₂0, hE0⟩, hd⟩ := h
  refine nonneg_of_hasDerivWithinAt hβ hπ hk hφ hq (fun t ht => (hd t ht).1)
    (fun t ht => (hd t ht).2.1) (fun t ht => (hd t ht).2.2.1) (fun t ht => (hd t ht).2.2.2.1)
    (fun t ht => (hd t ht).2.2.2.2.1) (fun t ht => (hd t ht).2.2.2.2.2) ?_
  rw [hS0, hI0, hV0, hI0, hM₁0, hM₂0, hE0]
  exact ⟨by norm_num, zero_le_one, div_nonneg (by simpa using hπ) hγ, zero_le_one, le_rfl, le_rfl⟩

/-- **Growth threshold of the target-cell-limited model** (derived here). In the
target-cell-limited model `Ṡ = -β V S`, `İ = β V S - δ I`, `V̇ = π I - γ V`, freezing the target
cells at a level `S₀` gives the linear system `İ = β S₀ V - δ I`, `V̇ = π I - γ V` for the
infected compartments, with matrix `J = [[-δ, β S₀], [π, -γ]]`. For `γ, δ > 0`, `J` has an
eigenvalue `ρ > 0` with an eigenvector `v ≠ 0` if and only if the within-host basic reproductive
number `β π S₀ / (γ δ)` exceeds `1`. This is the reading here of "infection grows from a small
inoculum".

Source: derived here; the source states the model, not this property. -/
theorem exists_pos_eigenvalue_iff {β π γ δ S₀ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    (∃ ρ : ℝ, 0 < ρ ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ !![-δ, β * S₀; π, -γ] *ᵥ v = ρ • v) ↔
      1 < β * π * S₀ / (γ * δ) := by
  rw [one_lt_div (mul_pos hγ hδ)]
  constructor
  · rintro ⟨ρ, hρ, v, hv, heq⟩
    -- `(ρ + δ) v₀ = β S₀ v₁` and `(ρ + γ) v₁ = π v₀`.
    have h0 : -δ * v 0 + β * S₀ * v 1 = ρ * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heq 0
    have h1 : π * v 0 + -γ * v 1 = ρ * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heq 1
    have hv1 : v 1 ≠ 0 := by
      intro h
      have : v 0 = 0 := by
        have : (ρ + δ) * v 0 = 0 := by rw [h] at h0; linarith
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact h'
      exact hv (funext fun i => by fin_cases i <;> simp [*])
    have key : (ρ + δ) * (ρ + γ) * v 1 = β * π * S₀ * v 1 := by
      have e1 : (ρ + γ) * v 1 = π * v 0 := by linarith
      have e0 : (ρ + δ) * v 0 = β * S₀ * v 1 := by linarith
      calc (ρ + δ) * (ρ + γ) * v 1 = π * ((ρ + δ) * v 0) := by rw [mul_assoc, e1]; ring
        _ = β * π * S₀ * v 1 := by rw [e0]; ring
    have := mul_right_cancel₀ hv1 key
    nlinarith
  · intro h
    set D := (γ - δ) ^ 2 + 4 * (β * π * S₀) with hD
    have hD0 : 0 ≤ D := by nlinarith
    set ρ := (Real.sqrt D - (γ + δ)) / 2 with hρ
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
    have hgt : γ + δ < Real.sqrt D := by
      rw [Real.lt_sqrt (by linarith)]
      nlinarith
    have hρ0 : 0 < ρ := by rw [hρ]; linarith
    have hprod : (ρ + δ) * (ρ + γ) = β * π * S₀ := by
      rw [hρ]; nlinarith [hsq]
    refine ⟨ρ, hρ0, ![β * S₀, ρ + δ], ?_, ?_⟩
    · intro h0
      have := congrFun h0 1
      simp at this
      linarith
    · funext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        nlinarith [hprod]

/-- **Density-dependent innate killing** (derived here). For `δ > 0` and a density exponent
`k > 0`, the per-cell innate killing rate `I ↦ δ I^k` is strictly increasing on `[0, ∞)`: the
killing of each infected cell accelerates as the density of infected cells rises.

Source: derived here, from the model of A. Goyal, D. B. Reeves, E. F. Cardozo-Ojeda,
J. T. Schiffer and B. T. Mayer, eLife 10 (2021) e63537, Materials and methods, "SARS-CoV-2
within-host model". -/
theorem strictMonoOn_innateKillingRate {δ k : ℝ} (hδ : 0 < δ) (hk : 0 < k) :
    StrictMonoOn (fun x : ℝ => δ * x ^ k) (Ici 0) :=
  fun _ ha _ _ hab => mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hab hk) hδ

end Domains.Biology.Epidemiology.SARSCoV2WithinHostInnateKilling
