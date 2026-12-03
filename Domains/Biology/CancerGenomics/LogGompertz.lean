/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CompartmentKinetics
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.ODE.CompactIntervalDuhamel
import MathlibExt.Analysis.ODE.TimeStepping.EulerStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forced log-Gompertz dynamics

The concentration equation has a time-dependent input rate. In the discrete concentration
update the input is instead an amount per step, so its contribution is `U s / volume`,
not `h * U s / volume`. The log-population update uses the effective concentration above a
threshold, weighted by a time-dependent exponential for each drug and cell type.

## References

* T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, “Combination Chemotherapy
  Optimization with Discrete Dosing”, *INFORMS Journal on Computing* 36 (2024), 434–455.
  https://doi.org/10.1287/ijoc.2022.0207. Equation and theorem numbers below refer to the
  authors' manuscript, https://arxiv.org/abs/2111.02000, §§2 and 3.3.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.LogGompertz

open Set Filter Topology

/-- Parameters shared across profiles and scenarios, with drugs indexed by `D` and cell types
by `Q`. Initial values and carrying capacities are specified separately on the log scale. -/
structure Model (D Q : Type*) where
  volume : ℝ
  volume_pos : 0 < volume
  elim : D → ℝ
  elim_pos : ∀ d, 0 < elim d
  threshold : D → ℝ
  growth : ℝ
  growth_pos : 0 < growth
  potency : D → Q → ℝ
  potency_pos : ∀ d q, 0 < potency d q
  resistance : D → Q → ℝ
  resistance_nonneg : ∀ d q, 0 ≤ resistance d q

variable {D Q : Type*}

/-- Concentration in excess of the drug's threshold; at or below the threshold it is zero. -/
noncomputable def Model.effective (m : Model D Q) (d : D) (c : ℝ) : ℝ := max 0 (c - m.threshold d)

/-- Total forcing at time `t` for cell type `q`, given the effective concentrations `E`. -/
noncomputable def Model.forcing [Fintype D] (m : Model D Q) (q : Q) (t : ℝ) (E : D → ℝ) : ℝ :=
  ∑ d, m.potency d q * Real.exp (-m.resistance d q * t) * E d

/-- An initial value and an equation on `[0,T]`, with one-sided derivatives at the endpoints. -/
def SolvesOn (T x₀ : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f t (x t)) (Icc 0 T) t

/-- Existence and uniqueness on the stated interval, not uniqueness of extensions outside it. -/
def WellPosedOn (T x₀ : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ x, SolvesOn T x₀ f x ∧ ∀ y, SolvesOn T x₀ f y → EqOn y x (Icc 0 T)

private theorem affine_wellPosedOn {T : ℝ} (hT : 0 ≤ T) (a x₀ : ℝ) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc 0 T)) : WellPosedOn T x₀ (fun t x ↦ a * x + b t) := by
  let A := a • ContinuousLinearMap.id ℝ ℝ
  obtain ⟨_, _, hu, _, _, hz₀, hz, hzx, _⟩ := MathlibExt.Analysis.ODE.variation_of_constants_on_Icc
    A (ContinuousLinearMap.id ℝ ℝ) hT b hb x₀
  refine ⟨_, ?_, fun y hy ↦ (hu y hy.1 (fun _ t ht ↦ ?_)).trans hzx.symm⟩
  · refine ⟨hz₀, fun t ht ↦ ?_⟩
    simpa [A, max_eq_left ht.1, min_eq_left ht.2] using (hz t).hasDerivWithinAt (s := Icc 0 T)
  · simpa [A] using hy.2 t ht

/-- The concentration and log-population initial value problems (Theorems 1–2). Continuous input
rates give a unique concentration for each drug. For those concentrations the thresholded,
exponentially weighted forcing gives a unique trajectory for each initial log-population.
Only continuity on `[0,T]` is needed; the result also holds for signed inputs. -/
theorem Model.wellPosed [Fintype D] (m : Model D Q) {T : ℝ} (hT : 0 ≤ T) (U : D → ℝ → ℝ)
    (hU : ∀ d, ContinuousOn (U d) (Icc 0 T)) (initial capacity : Q → ℝ) :
    (∀ d, WellPosedOn T 0 (fun t c ↦ -m.elim d * c + U d t / m.volume)) ∧
    ∀ C : D → ℝ → ℝ, (∀ d, SolvesOn T 0 (fun t c ↦ -m.elim d * c + U d t / m.volume) (C d)) →
      ∀ q, WellPosedOn T (initial q) (fun t p ↦ m.growth * (capacity q - p) -
        m.forcing q t (fun d ↦ m.effective d (C d t))) := by
  constructor
  · exact fun d ↦ affine_wellPosedOn hT _ _ ((hU d).div_const _)
  · intro C hC q
    have hc (d : D) : ContinuousOn (C d) (Icc 0 T) := fun t ht ↦
      ((hC d).2 t ht).continuousWithinAt
    let F := fun t ↦ m.forcing q t (fun d ↦ m.effective d (C d t))
    have hF : ContinuousOn F (Icc 0 T) := by
      unfold F Model.forcing Model.effective
      fun_prop
    have rhs (t p : ℝ) : m.growth * (capacity q - p) - F t =
        -m.growth * p + (m.growth * capacity q - F t) := by ring
    change WellPosedOn T _ (fun t p ↦ m.growth * (capacity q - p) - F t)
    simp only [rhs]
    exact affine_wellPosedOn hT _ _ (continuousOn_const.sub hF)

open MathlibExt.Biology.Biophysics.CompartmentKinetics in
/-- For constant infusion `R`, the one-compartment library's concentration with clearance
`ξ V` and zero initial amount solves the concentration equation of this model. -/
theorem Model.solvesOn_concentration (m : Model D Q) (d : D) (R T : ℝ) :
    SolvesOn T 0 (fun _ c ↦ -m.elim d * c + R / m.volume)
      (concentration (m.elim d * m.volume) m.volume R 0) := by
  have hk : elimRate (m.elim d * m.volume) m.volume = m.elim d := by
    simp [elimRate, m.volume_pos.ne']
  constructor
  · simp [concentration]
  · intro t _
    unfold concentration
    rw [hk]
    have hd := ((hasDerivAt_amount (m.elim d) R 0 t).div_const m.volume).hasDerivWithinAt
      (s := Icc 0 T)
    convert hd using 1
    ring

/-- Discrete concentration with elimination `ξ`, volume `V`, step `h` and amount `U s`
delivered during step `s` (equation (12b)). The model uses initial value zero;
allowing any initial value also describes perturbations. -/
noncomputable def concentrationEuler (ξ V h : ℝ) (U : ℕ → ℝ) (c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | s + 1 =>
    let c := concentrationEuler ξ V h U c₀ s
    c - h * ξ * c + U s / V

/-- Log-population Euler trajectory with growth `Λ`, constant log-capacity `pCap`,
step `h`, and total forcing `F s` at the left endpoint (equation (15d)). -/
noncomputable def logEuler (Λ h pCap : ℝ) (F : ℕ → ℝ) (p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | s + 1 =>
    let p := logEuler Λ h pCap F p₀ s
    p + h * (Λ * (pCap - p) - F s)

/-- For a fixed input, all trajectories are bounded and the difference between any two
initial conditions tends to zero. A forced trajectory need not itself converge. -/
def Stable (x : ℝ → ℕ → ℝ) : Prop :=
  (∀ z, ∃ M, ∀ n, |x z n| ≤ M) ∧ ∀ z w, Tendsto (fun n ↦ x z n - x w n) atTop (𝓝 0)

private theorem forced_stable {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (hstep : h < 2 / a)
    {b : ℕ → ℝ} {B : ℝ} (hb : ∀ n, |b n| ≤ B) {x : ℝ → ℕ → ℝ}
    (hx₀ : ∀ z, x z 0 = z) (hx : ∀ z n, x z (n + 1) = (1 - h * a) * x z n + b n) :
    Stable x := by
  let r := 1 - h * a
  have decay (z : ℝ) : Tendsto (fun n : ℕ ↦ r ^ n * z) atTop (𝓝 0) := by
    have e := MathlibExt.Analysis.ODE.TimeStepping.scalarEuler_real_tendsto_zero_iff
      (neg_neg_of_pos ha) hh
    simpa [r, sub_eq_add_neg] using (e.mpr (by simpa [abs_of_pos ha] using hstep) z)
  have hr : |r| < 1 := by
    rw [← Real.norm_eq_abs, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
    simpa using decay 1
  constructor
  · intro z
    let M := max |z| (B / (1 - |r|))
    have hM : B ≤ M * (1 - |r|) := (div_le_iff₀ (sub_pos.mpr hr)).mp (le_max_right ..)
    refine ⟨M, fun n ↦ ?_⟩
    induction n with
    | zero => rw [hx₀]; exact le_max_left ..
    | succ n ih =>
      rw [hx]
      calc |r * x z n + b n| ≤ |r| * |x z n| + |b n| := by rw [← abs_mul]; exact abs_add_le ..
           _ ≤ |r| * M + B := add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg r)) (hb n)
           _ ≤ M := by linarith
  · intro z w
    apply (decay (z - w)).congr
    intro n
    induction n with
    | zero => simp [hx₀]
    | succ n ih =>
      rw [hx, hx, pow_succ', mul_assoc, ih]
      change r * (x z n - x w n) = r * x z n + b n - (r * x w n + b n)
      ring

/-- Absolute stability of the discrete concentration equation (Theorem 3): a bounded sequence
of per-step amounts gives bounded concentrations and decaying initial perturbations. -/
theorem concentrationEuler_stable {ξ V h : ℝ} (hξ : 0 < ξ) (hV : 0 < V) (hh : 0 < h)
    (hstep : h < 2 / ξ) {U : ℕ → ℝ} {B : ℝ} (hU : ∀ s, |U s| ≤ B) :
    Stable (concentrationEuler ξ V h U) := by
  apply forced_stable hξ hh hstep (b := fun s ↦ U s / V) (B := B / V) _ (fun _ ↦ rfl)
  · intro z n
    let c := concentrationEuler ξ V h U z n
    change c - h * ξ * c + U n / V = (1 - h * ξ) * c + U n / V
    ring
  · intro n
    rw [abs_div, abs_of_pos hV]
    exact div_le_div_of_nonneg_right (hU n) hV.le

/-- Absolute stability of the log-population equation for arbitrary bounded forcing
(Theorem 4); this threshold does not require that the Euler multiplier be nonnegative. -/
theorem logEuler_stable {Λ h : ℝ} (hΛ : 0 < Λ) (hh : 0 < h) (hstep : h < 2 / Λ)
    (pCap : ℝ) {F : ℕ → ℝ} {B : ℝ} (hF : ∀ s, |F s| ≤ B) : Stable (logEuler Λ h pCap F) := by
  apply forced_stable hΛ hh hstep (b := fun s ↦ h * (Λ * pCap - F s))
    (B := h * (|Λ * pCap| + B)) _ (fun _ ↦ rfl)
  · intro z n
    let p := logEuler Λ h pCap F z n
    change p + h * (Λ * (pCap - p) - F n) = (1 - h * Λ) * p + h * (Λ * pCap - F n)
    ring
  · intro n
    rw [abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add le_rfl (hF n))) hh.le

/-- Log-population in one scenario. Only the initial and capacity vectors vary between
scenarios; the effective profile `E` and the model coefficients have no scenario index. -/
noncomputable def Model.logPopulation [Fintype D] (m : Model D Q) (h : ℝ)
    (initial capacity : Q → ℝ) (E : D → ℕ → ℝ) (q : Q) : ℕ → ℝ :=
  logEuler m.growth h (capacity q) (fun s ↦ m.forcing q (s * h) (fun d ↦ E d s)) (initial q)

/-- **Comparison of effective profiles** (Theorem 5). For each cell type and each scenario,
two trajectories with the same initial data and capacity are ordered oppositely to their
effective concentrations when `growth * h ≤ 1`. Only steps strictly before `S` enter the
comparison. It holds for all ordered profiles, in particular for feasible profiles of any
objective. No order on administered amounts is assumed. -/
theorem Model.logPopulation_le_of_profile_le [Fintype D] (m : Model D Q) {K S : ℕ} {h : ℝ}
    (hh : 0 < h) (hstep : m.growth * h ≤ 1) (initial capacity : Fin K → Q → ℝ)
    {E₁ E₂ : D → ℕ → ℝ} (hE : ∀ d s, s < S → E₂ d s ≤ E₁ d s) (k : Fin K) (q : Q) :
    m.logPopulation h (initial k) (capacity k) E₁ q S ≤
      m.logPopulation h (initial k) (capacity k) E₂ q S := by
  let P := fun E ↦ m.logPopulation h (initial k) (capacity k) E q
  let F := fun (E : D → ℕ → ℝ) (s : ℕ) ↦ m.forcing q (s * h) (fun d ↦ E d s)
  have step (E : D → ℕ → ℝ) (s : ℕ) : P E (s + 1) =
      (1 - m.growth * h) * P E s + h * (m.growth * capacity k q - F E s) := by
    change P E s + h * (m.growth * (capacity k q - P E s) - F E s) = _
    ring
  change P E₁ S ≤ P E₂ S
  induction S with
  | zero => exact le_rfl
  | succ s ih =>
    have hP := ih (fun d i hi ↦ hE d i (Nat.lt_succ_of_lt hi))
    have hF : F E₂ s ≤ F E₁ s := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left (hE d s (Nat.lt_succ_self s))
        (mul_nonneg (m.potency_pos d q).le (Real.exp_pos _).le)
    rw [step, step]
    exact add_le_add (mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hstep))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hF _) hh.le)

end Domains.Biology.CancerGenomics.LogGompertz
