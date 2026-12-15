/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticFoodChain.Model
public import Mathlib

/-!
# A deterministic solution functional for the stochastic food chain

For a fixed noise path `w : ℝ≥0 → (Fin n → ℝ)` we study the pathwise log-integral equation
of `IsFoodChain`, with `w t k` in place of `∑ l, Γ l k * B l t ω` (`IsSolution`).

* `flow a Γ x w t` is the coordinatewise `limsup` of explicit Euler schemes in log coordinates
  (multiplicative form) on the grid `t * i / N`; it only reads `w` at the grid points.
* `hmeas`, `hmeasurable`, `hcausal`: countable factorization through grid points in `[0, t]`,
  product-σ-algebra measurability and causality.
* `hid`, `hunique`: the Euler schemes converge to every solution (`tendsto_euler`), so `flow`
  evaluates solutions and solutions are unique (for `x ∈ closedOrthant n`).
* `hshift`, `hflow_shift`: flow property (needs `x ∈ closedOrthant n`, see
  `not_shift_without_closedOrthant`).
* `hexist`: global existence for continuous `w` with `w 0 = 0` (necessary, see
  `noise_zero_of_exists`), via Picard–Lindelöf for a truncated system and a priori bounds.
* `hcont`: continuity of `x ↦ flow a Γ x w t` on the closed orthant, via a priori bounds and
  Grönwall's inequality.
-/

@[expose] public section


noncomputable section

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainFlow
open WantedExt.Biology.StochasticFoodChainWanted
open MeasureTheory Filter Set
open scoped NNReal Topology

variable {n : ℕ}

/-! ### Solutions -/

/- Pathwise solutions of the food chain driven by the noise path `w`. -/
def IsSolution (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (w : ℝ≥0 → (Fin n → ℝ)) (x : State n) (y : ℝ≥0 → State n) : Prop :=
  Continuous y ∧ y 0 = x ∧
    ∀ t k, (x k = 0 → y t k = 0) ∧
      (0 < x k → 0 < y t k ∧
        Real.log (y t k) = Real.log (x k) +
          (∫ s in (0 : ℝ)..(t : ℝ), logDrift a Γ (y s.toNNReal) k) + w t k)

/- Solutions on the time interval `[0, T]` (the path itself is continuous everywhere). -/
def SolvesUpTo (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (w : ℝ≥0 → (Fin n → ℝ)) (x : State n) (y : ℝ≥0 → State n) (T : ℝ≥0) : Prop :=
  Continuous y ∧ y 0 = x ∧
    ∀ t ≤ T, ∀ k, (x k = 0 → y t k = 0) ∧
      (0 < x k → 0 < y t k ∧
        Real.log (y t k) = Real.log (x k) +
          (∫ s in (0 : ℝ)..(t : ℝ), logDrift a Γ (y s.toNNReal) k) + w t k)

section Basic

variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {w : ℝ≥0 → (Fin n → ℝ)}
  {x : State n} {y : ℝ≥0 → State n}

theorem IsSolution.solvesUpTo (h : IsSolution a Γ w x y) (T : ℝ≥0) :
    SolvesUpTo a Γ w x y T :=
  ⟨h.1, h.2.1, fun t _ k => h.2.2 t k⟩

theorem SolvesUpTo.mono {T T' : ℝ≥0} (h : SolvesUpTo a Γ w x y T) (hT : T' ≤ T) :
    SolvesUpTo a Γ w x y T' :=
  ⟨h.1, h.2.1, fun t ht k => h.2.2 t (ht.trans hT) k⟩

end Basic

/-! ### The drift -/

theorem continuous_coordinate (m : ℕ) : Continuous fun y : State n => coordinate y m := by
  unfold coordinate
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

theorem abs_coordinate_sub_le (y y' : State n) (m : ℕ) :
    |coordinate y m - coordinate y' m| ≤ ∑ j, |y j - y' j| := by
  unfold coordinate
  split_ifs with h
  · exact Finset.single_le_sum (f := fun j => |y j - y' j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ _)
  · simp only [sub_self, abs_zero]
    exact Finset.sum_nonneg (fun j _ => abs_nonneg _)

theorem continuous_logDrift (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Continuous fun y : State n => logDrift a Γ y k := by
  unfold logDrift
  split_ifs
  · exact (continuous_const.sub (continuous_const.mul (continuous_coordinate _))).add
      (continuous_const.mul (continuous_apply _))
  · exact (continuous_const.sub (continuous_const.mul (continuous_coordinate _))).add
      (continuous_const.mul (continuous_coordinate _))

theorem continuous_logDrift' (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun y : State n => logDrift a Γ y :=
  continuous_pi fun k => continuous_logDrift a Γ k

/- A Lipschitz constant of the drift, for the `ℓ¹` distance on states. -/
def lipC (a : Coefficients n) : ℝ :=
  ∑ j, (|a.attack j| + |a.efficiency j|) + |a.selfLimitation|

theorem lipC_nonneg (a : Coefficients n) : 0 ≤ lipC a := by
  unfold lipC
  have : 0 ≤ ∑ j, (|a.attack j| + |a.efficiency j|) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  positivity

theorem abs_logDrift_sub_le (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (y y' : State n) (k : Fin n) :
    |logDrift a Γ y k - logDrift a Γ y' k| ≤ lipC a * ∑ j, |y j - y' j| := by
  set S := ∑ j, |y j - y' j| with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hk : |y k - y' k| ≤ S :=
    Finset.single_le_sum (f := fun j => |y j - y' j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ _)
  have h1 := abs_coordinate_sub_le y y' (k.val + 1)
  have h2 := abs_coordinate_sub_le y y' (k.val - 1)
  have hαe : |a.attack k| + |a.efficiency k| ≤ ∑ j, (|a.attack j| + |a.efficiency j|) :=
    Finset.single_le_sum (f := fun j => |a.attack j| + |a.efficiency j|)
      (fun j _ => by positivity) (Finset.mem_univ _)
  have hC : (|a.attack k| + |a.efficiency k| + |a.selfLimitation|) * S ≤ lipC a * S :=
    mul_le_mul_of_nonneg_right (by unfold lipC; linarith) hS
  have hα := abs_nonneg (a.attack k)
  have he := abs_nonneg (a.efficiency k)
  have hc := abs_nonneg a.selfLimitation
  unfold logDrift
  split_ifs with h0
  · calc _ = |(-a.attack k) * (coordinate y (k.val + 1) - coordinate y' (k.val + 1)) +
            (-a.selfLimitation) * (y k - y' k)| := by congr 1; ring
      _ ≤ |a.attack k| * S + |a.selfLimitation| * S := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_neg, abs_neg]
          gcongr
      _ ≤ _ := by nlinarith
  · calc _ = |(-a.attack k) * (coordinate y (k.val + 1) - coordinate y' (k.val + 1)) +
            a.efficiency k * (coordinate y (k.val - 1) - coordinate y' (k.val - 1))| := by
            congr 1; ring
      _ ≤ |a.attack k| * S + |a.efficiency k| * S := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_neg]
          gcongr
      _ ≤ _ := by nlinarith

theorem logDrift_zero (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    logDrift a Γ 0 k = correctedGrowth a Γ k.val := by
  simp [logDrift, coordinate]

/-! ### Elementary bounds for the exponential -/

theorem abs_exp_sub_exp_le (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ max (Real.exp u) (Real.exp v) * |u - v| := by
  rcases le_total u v with h | h
  · have h1 : Real.exp v * (1 + (u - v)) ≤ Real.exp u := by
      have := Real.add_one_le_exp (u - v)
      calc Real.exp v * (1 + (u - v)) ≤ Real.exp v * Real.exp (u - v) := by
            gcongr; linarith
        _ = Real.exp u := by rw [← Real.exp_add]; ring_nf
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h)]
    calc Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  · have h1 : Real.exp u * (1 + (v - u)) ≤ Real.exp v := by
      have := Real.add_one_le_exp (v - u)
      calc Real.exp u * (1 + (v - u)) ≤ Real.exp u * Real.exp (v - u) := by
            gcongr; linarith
        _ = Real.exp v := by rw [← Real.exp_add]; ring_nf
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    calc Real.exp u - Real.exp v ≤ Real.exp u * (u - v) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

theorem abs_exp_min_sub_le (u v R : ℝ) :
    |Real.exp (min u R) - Real.exp (min v R)| ≤ Real.exp R * |u - v| := by
  refine (abs_exp_sub_exp_le _ _).trans ?_
  have h1 : max (Real.exp (min u R)) (Real.exp (min v R)) ≤ Real.exp R :=
    max_le (Real.exp_le_exp.2 (min_le_right _ _)) (Real.exp_le_exp.2 (min_le_right _ _))
  have h2 : |min u R - min v R| ≤ |u - v| := by
    have := abs_min_sub_min_le_max u R v R
    simpa using this
  exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le

/-! ### The Euler scheme and the solution functional -/

/- Multiplicative Euler scheme (explicit Euler in log coordinates) with step `h` and noise
values `u i` at the grid points. Zero coordinates stay zero. -/
def eulerSeq (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (x : State n)
    (u : ℕ → State n) : ℕ → State n
  | 0 => x
  | i + 1 => fun k => eulerSeq a Γ h x u i k *
      Real.exp (h * logDrift a Γ (eulerSeq a Γ h x u i) k + (u (i + 1) k - u i k))

/- The grid point `t * min i N / N`. -/
def gridPt (t : ℝ≥0) (N i : ℕ) : ℝ≥0 := t * ((min i N : ℕ) : ℝ≥0) / (N : ℝ≥0)

/- The Euler approximation with `N` steps of the state at time `t`. -/
def euler (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x : State n)
    (w : ℝ≥0 → (Fin n → ℝ)) (t : ℝ≥0) : State n :=
  eulerSeq a Γ ((t : ℝ) / N) x (fun i => w (gridPt t N i)) N

/- **The solution functional**: the coordinatewise `limsup` of the Euler approximations. -/
def flow (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (x : State n)
    (w : ℝ≥0 → (Fin n → ℝ)) (t : ℝ≥0) : State n :=
  fun k => limsup (fun N : ℕ => euler a Γ N x w t k) atTop

theorem gridPt_le (t : ℝ≥0) (N i : ℕ) : gridPt t N i ≤ t := by
  unfold gridPt
  rcases Nat.eq_zero_or_pos N with rfl | _
  · simp
  rw [mul_div_assoc]
  refine mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ ?_ (by positivity))
  exact_mod_cast min_le_right i N

theorem coe_gridPt {t : ℝ≥0} {N i : ℕ} (_hN : N ≠ 0) (hi : i ≤ N) :
    ((gridPt t N i : ℝ≥0) : ℝ) = i * ((t : ℝ) / N) := by
  unfold gridPt
  rw [min_eq_left hi]
  push_cast
  ring

theorem gridPt_zero (t : ℝ≥0) (N : ℕ) : gridPt t N 0 = 0 := by
  simp [gridPt]

theorem gridPt_self {t : ℝ≥0} {N : ℕ} (hN : N ≠ 0) : gridPt t N N = t := by
  apply NNReal.eq
  rw [coe_gridPt hN le_rfl]
  field_simp

/- The countable set of grid points used by `flow` at time `t`. -/
def gridSet (t : ℝ≥0) : Set ℝ≥0 := Set.range (fun p : ℕ × ℕ => gridPt t p.1 p.2)

/- `flow` at time `t`, as a function of the initial point and the restriction of the noise
path to `gridSet t`. -/
def flowG (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ≥0)
    (p : State n × (gridSet t → (Fin n → ℝ))) : State n :=
  fun k => limsup (fun N : ℕ => eulerSeq a Γ ((t : ℝ) / N) p.1
    (fun i => p.2 ⟨gridPt t N i, ⟨(N, i), rfl⟩⟩) N k) atTop

section Measurability

variable (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ)

theorem flow_eq_flowG (x : State n) (w : ℝ≥0 → (Fin n → ℝ)) (t : ℝ≥0) :
    flow a Γ x w t = flowG a Γ t (x, fun d => w d) := rfl

theorem measurable_eulerSeq {α : Type*} [MeasurableSpace α] (h : ℝ) {X : α → State n}
    {U : α → ℕ → State n} (hX : Measurable X) (hU : ∀ i, Measurable fun p => U p i) (i : ℕ) :
    Measurable fun p => eulerSeq a Γ h (X p) (U p) i := by
  induction i with
  | zero => simpa [eulerSeq] using hX
  | succ i ih =>
    refine Measurable.of_eval (fun k => ?_)
    have hk : Measurable fun p => eulerSeq a Γ h (X p) (U p) i k :=
      (measurable_pi_apply k).comp ih
    have hD : Measurable fun p => logDrift a Γ (eulerSeq a Γ h (X p) (U p) i) k :=
      (continuous_logDrift a Γ k).measurable.comp ih
    have hu1 : Measurable fun p => U p (i + 1) k := (measurable_pi_apply k).comp (hU (i + 1))
    have hu0 : Measurable fun p => U p i k := (measurable_pi_apply k).comp (hU i)
    exact hk.mul (Real.measurable_exp.comp ((measurable_const.mul hD).add (hu1.sub hu0)))

theorem measurable_flowG (t : ℝ≥0) : Measurable (flowG a Γ t (n := n)) := by
  refine Measurable.of_eval (fun k => ?_)
  refine Measurable.limsup (fun N => ?_)
  exact (measurable_pi_apply k).comp (measurable_eulerSeq a Γ ((t : ℝ) / N)
    (X := fun p : State n × (gridSet t → (Fin n → ℝ)) => p.1)
    (U := fun p i => p.2 ⟨gridPt t N i, ⟨(N, i), rfl⟩⟩) measurable_fst
    (fun i => (measurable_pi_apply _).comp measurable_snd) N)

/- **Measurability of the solution functional** for the product σ-algebra on path space. -/
theorem measurable_flow (t : ℝ≥0) :
    Measurable (fun p : State n × (ℝ≥0 → (Fin n → ℝ)) => flow a Γ p.1 p.2 t) := by
  have : (fun p : State n × (ℝ≥0 → (Fin n → ℝ)) => flow a Γ p.1 p.2 t) =
      flowG a Γ t ∘ (fun p => (p.1, fun d : gridSet t => p.2 d)) := rfl
  rw [this]
  exact (measurable_flowG a Γ t).comp (measurable_fst.prodMk
    (Measurable.of_eval (fun d => (measurable_pi_apply (d : ℝ≥0)).comp measurable_snd)))

/- **Countable factorization**: `flow · · t` depends measurably on the initial point and the
values of the noise path at countably many times in `[0, t]`. -/
theorem flow_factorization_Icc (t : ℝ≥0) :
    ∃ D : Set ℝ≥0, D.Countable ∧ D ⊆ Set.Icc 0 t ∧
      ∃ G : State n × (D → (Fin n → ℝ)) → State n, Measurable G ∧
        ∀ x w, flow a Γ x w t = G (x, fun d => w d) :=
  ⟨gridSet t, Set.countable_range _,
    Set.range_subset_iff.2 (fun p => ⟨by positivity, gridPt_le t p.1 p.2⟩),
    flowG a Γ t, measurable_flowG a Γ t, fun _ _ => rfl⟩

theorem flow_factorization (t : ℝ≥0) :
    ∃ D : Set ℝ≥0, D.Countable ∧
      ∃ G : State n × (D → (Fin n → ℝ)) → State n, Measurable G ∧
        ∀ x w, flow a Γ x w t = G (x, fun d => w d) := by
  obtain ⟨D, hD, -, G, hG, h⟩ := flow_factorization_Icc a Γ (n := n) t
  exact ⟨D, hD, G, hG, h⟩

/- **Causality**: `flow · w t` only depends on `w` on `[0, t]`. -/
theorem flow_congr (x : State n) {w w' : ℝ≥0 → (Fin n → ℝ)} (t : ℝ≥0)
    (h : ∀ u ≤ t, w u = w' u) : flow a Γ x w t = flow a Γ x w' t := by
  have : ∀ N, (fun i => w (gridPt t N i)) = (fun i => w' (gridPt t N i)) :=
    fun N => funext fun i => h _ (gridPt_le t N i)
  funext k
  unfold flow euler
  congr 1
  funext N
  rw [this N]

end Measurability


/-! ### Convergence of the Euler scheme -/

section Euler

variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ}

theorem eulerSeq_eq_zero {h : ℝ} {x : State n} {u : ℕ → State n} {k : Fin n} (hk : x k = 0) :
    ∀ i, eulerSeq a Γ h x u i k = 0
  | 0 => hk
  | i + 1 => by simp [eulerSeq, eulerSeq_eq_zero hk i]

theorem eulerSeq_pos {h : ℝ} {x : State n} {u : ℕ → State n} {k : Fin n} (hk : 0 < x k) :
    ∀ i, 0 < eulerSeq a Γ h x u i k
  | 0 => hk
  | i + 1 => mul_pos (eulerSeq_pos hk i) (Real.exp_pos _)

theorem log_eulerSeq_succ {h : ℝ} {x : State n} {u : ℕ → State n} {k : Fin n} (hk : 0 < x k)
    (i : ℕ) :
    Real.log (eulerSeq a Γ h x u (i + 1) k) = Real.log (eulerSeq a Γ h x u i k) +
      (h * logDrift a Γ (eulerSeq a Γ h x u i) k + (u (i + 1) k - u i k)) := by
  change Real.log (eulerSeq a Γ h x u i k * Real.exp _) = _
  rw [Real.log_mul (eulerSeq_pos hk i).ne' (Real.exp_pos _).ne', Real.log_exp]

variable {w : ℝ≥0 → (Fin n → ℝ)} {x : State n} {y : ℝ≥0 → State n}

theorem continuous_drift_path (hy : Continuous y) (k : Fin n) :
    Continuous fun s : ℝ => logDrift a Γ (y s.toNNReal) k :=
  (continuous_logDrift a Γ k).comp (hy.comp continuous_real_toNNReal)

theorem log_sol_sub {T : ℝ≥0} (hy : SolvesUpTo a Γ w x y T) {k : Fin n} (hk : 0 < x k)
    {s s' : ℝ≥0} (hs : s ≤ T) (hs' : s' ≤ T) :
    Real.log (y s' k) - Real.log (y s k) =
      (∫ τ in (s : ℝ)..(s' : ℝ), logDrift a Γ (y τ.toNNReal) k) + (w s' k - w s k) := by
  rw [((hy.2.2 s' hs' k).2 hk).2, ((hy.2.2 s hs k).2 hk).2]
  have hc := continuous_drift_path (a := a) (Γ := Γ) hy.1 k
  have h1 := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hc.intervalIntegrable 0 (s' : ℝ)) (hc.intervalIntegrable 0 (s : ℝ))
  rw [← h1]
  ring

/- Error bound for the Euler scheme in log coordinates. -/
theorem euler_error (hx : x ∈ closedOrthant n) {t : ℝ≥0} (hy : SolvesUpTo a Γ w x y t)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s ≤ t, ∀ j, y s j ≤ M) {ε : ℝ} (hε : 0 ≤ ε)
    {N : ℕ} (hN : N ≠ 0)
    (hunif : ∀ i < N, ∀ τ ∈ Set.Icc ((gridPt t N i : ℝ)) (gridPt t N (i + 1)), ∀ j,
      |logDrift a Γ (y (gridPt t N i)) j - logDrift a Γ (y τ.toNNReal) j| ≤ ε)
    (hsmall : n * ε * t * Real.exp (n * lipC a * M * Real.exp 1 * t) ≤ 1) :
    ∑ j, |Real.log (euler a Γ N x w t j) - Real.log (y t j)| ≤
      n * ε * t * Real.exp (n * lipC a * M * Real.exp 1 * t) := by
  set h : ℝ := (t : ℝ) / N with hh_def
  set L : ℝ := n * lipC a * M * Real.exp 1 with hL_def
  set u : ℕ → State n := fun i => w (gridPt t N i) with hu_def
  set Ys := eulerSeq a Γ h x u with hYs
  set e : ℕ → ℝ := fun i => ∑ j, |Real.log (Ys i j) - Real.log (y (gridPt t N i) j)|
    with he_def
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hh0 : 0 ≤ h := div_nonneg t.2 hNpos.le
  have hhN : (N : ℝ) * h = t := by rw [hh_def]; field_simp
  have hL0 : 0 ≤ L := by have := lipC_nonneg a; positivity
  have hgrid : ∀ i ≤ N, ((gridPt t N i : ℝ≥0) : ℝ) = i * h := fun i hi => coe_gridPt hN hi
  have hcmp : ∀ i ≤ N, e i ≤ 1 → ∀ l, |Ys i l - y (gridPt t N i) l| ≤
      M * Real.exp 1 * |Real.log (Ys i l) - Real.log (y (gridPt t N i) l)| := by
    intro i hi hei l
    rcases (hx l).eq_or_lt with hl | hl
    · have h0 : Ys i l = 0 := eulerSeq_eq_zero hl.symm i
      rw [h0, (hy.2.2 _ (gridPt_le t N i) l).1 hl.symm]; simp
    · have hYpos := eulerSeq_pos (a := a) (Γ := Γ) (h := h) (u := u) hl i
      have hypos := ((hy.2.2 _ (gridPt_le t N i) l).2 hl).1
      have hAB : |Real.log (Ys i l) - Real.log (y (gridPt t N i) l)| ≤ 1 :=
        (Finset.single_le_sum
          (f := fun j => |Real.log (Ys i j) - Real.log (y (gridPt t N i) j)|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ l)).trans hei
      set A := Real.log (Ys i l) with hA
      set B := Real.log (y (gridPt t N i) l) with hB
      have hexpB : Real.exp B ≤ M := by
        rw [hB, Real.exp_log hypos]; exact hM _ (gridPt_le t N i) l
      have hexpA : Real.exp A ≤ M * Real.exp 1 := by
        have : A = B + (A - B) := by ring
        rw [this, Real.exp_add]
        exact mul_le_mul hexpB (Real.exp_le_exp.2 ((le_abs_self _).trans hAB))
          (Real.exp_pos _).le hM0
      have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      calc |Ys i l - y (gridPt t N i) l| = |Real.exp A - Real.exp B| := by
            rw [hA, hB, Real.exp_log hYpos, Real.exp_log hypos]
        _ ≤ max (Real.exp A) (Real.exp B) * |A - B| := abs_exp_sub_exp_le A B
        _ ≤ M * Real.exp 1 * |A - B| := by
          gcongr
          exact max_le hexpA (hexpB.trans (le_mul_of_one_le_right hM0 h1))
  have hstep : ∀ i < N, e i ≤ 1 → e (i + 1) ≤ (1 + h * L) * e i + n * ε * h := by
    intro i hi hei
    have hiN : i ≤ N := hi.le
    have hi1N : i + 1 ≤ N := hi
    have hdiff : ∀ j, |logDrift a Γ (Ys i) j - logDrift a Γ (y (gridPt t N i)) j| ≤
        lipC a * (M * Real.exp 1 * e i) := by
      intro j
      refine (abs_logDrift_sub_le a Γ _ _ j).trans (mul_le_mul_of_nonneg_left ?_ (lipC_nonneg a))
      calc ∑ l, |Ys i l - y (gridPt t N i) l|
          ≤ ∑ l, M * Real.exp 1 * |Real.log (Ys i l) - Real.log (y (gridPt t N i) l)| :=
            Finset.sum_le_sum (fun l _ => hcmp i hiN hei l)
        _ = M * Real.exp 1 * e i := by rw [← Finset.mul_sum]
    have hterm : ∀ j, |Real.log (Ys (i + 1) j) - Real.log (y (gridPt t N (i + 1)) j)| ≤
        |Real.log (Ys i j) - Real.log (y (gridPt t N i) j)| +
          (h * (lipC a * (M * Real.exp 1 * e i)) + ε * h) := by
      intro j
      rcases (hx j).eq_or_lt with hj | hj
      · have h0 : Ys (i + 1) j = 0 := eulerSeq_eq_zero hj.symm (i + 1)
        rw [h0, (hy.2.2 _ (gridPt_le t N (i + 1)) j).1 hj.symm]
        simp only [Real.log_zero, sub_self, abs_zero]
        have := lipC_nonneg a
        have : 0 ≤ e i := Finset.sum_nonneg (fun j _ => abs_nonneg _)
        positivity
      · have hE := log_eulerSeq_succ (a := a) (Γ := Γ) (h := h) (u := u) hj i
        have hS := log_sol_sub hy hj (gridPt_le t N i) (gridPt_le t N (i + 1))
        have hgc := continuous_drift_path (a := a) (Γ := Γ) hy.1 j
        have hlen : ((gridPt t N (i + 1) : ℝ)) - gridPt t N i = h := by
          rw [hgrid _ hi1N, hgrid _ hiN]; push_cast; ring
        set I := ∫ τ in (gridPt t N i : ℝ)..(gridPt t N (i + 1) : ℝ),
          logDrift a Γ (y τ.toNNReal) j with hI
        have htrunc : |h * logDrift a Γ (y (gridPt t N i)) j - I| ≤ ε * h := by
          have : h * logDrift a Γ (y (gridPt t N i)) j - I =
              ∫ τ in (gridPt t N i : ℝ)..(gridPt t N (i + 1) : ℝ),
                (logDrift a Γ (y (gridPt t N i)) j - logDrift a Γ (y τ.toNNReal) j) := by
            rw [intervalIntegral.integral_sub intervalIntegrable_const
              (hgc.intervalIntegrable _ _), intervalIntegral.integral_const, hlen, smul_eq_mul]
          rw [this]
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (gridPt t N i : ℝ)) (b := (gridPt t N (i + 1) : ℝ)) (C := ε)
            (f := fun τ => logDrift a Γ (y (gridPt t N i)) j - logDrift a Γ (y τ.toNNReal) j)
            (fun τ hτ => by
              rw [Set.uIoc_of_le (by linarith [hlen, hh0])] at hτ
              rw [Real.norm_eq_abs]
              exact hunif i hi τ ⟨hτ.1.le, hτ.2⟩ j)
          rw [Real.norm_eq_abs, hlen, abs_of_nonneg hh0] at hb
          exact hb
        have hkey : Real.log (Ys (i + 1) j) - Real.log (y (gridPt t N (i + 1)) j) =
            (Real.log (Ys i j) - Real.log (y (gridPt t N i) j)) +
              h * (logDrift a Γ (Ys i) j - logDrift a Γ (y (gridPt t N i)) j) +
              (h * logDrift a Γ (y (gridPt t N i)) j - I) := by
          have hS' : Real.log (y (gridPt t N (i + 1)) j) =
              Real.log (y (gridPt t N i) j) + I + (u (i + 1) j - u i j) := by
            simp only [hu_def]; linarith [hS]
          rw [hE, hS']; ring
        rw [hkey]
        have h3 := mul_le_mul_of_nonneg_left (hdiff j) hh0
        calc _ ≤ |Real.log (Ys i j) - Real.log (y (gridPt t N i) j)| +
              |h * (logDrift a Γ (Ys i) j - logDrift a Γ (y (gridPt t N i)) j)| +
              |h * logDrift a Γ (y (gridPt t N i)) j - I| :=
            (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
          _ ≤ _ := by
            rw [abs_mul, abs_of_nonneg hh0]
            linarith
    calc e (i + 1) = ∑ j, |Real.log (Ys (i + 1) j) - Real.log (y (gridPt t N (i + 1)) j)| :=
          rfl
      _ ≤ ∑ j, (|Real.log (Ys i j) - Real.log (y (gridPt t N i) j)| +
            (h * (lipC a * (M * Real.exp 1 * e i)) + ε * h)) :=
          Finset.sum_le_sum (fun j _ => hterm j)
      _ = e i + n * (h * (lipC a * (M * Real.exp 1 * e i)) + ε * h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = (1 + h * L) * e i + n * ε * h := by rw [hL_def]; ring
  have hbound : ∀ i ≤ N, (n * ε * h) * i * Real.exp (L * h) ^ i ≤
      n * ε * t * Real.exp (L * t) := by
    intro i hi
    have hih : (i : ℝ) * h ≤ t := by
      rw [← hhN]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh0
    rw [← Real.exp_nat_mul]
    have h1 : (i : ℝ) * (L * h) ≤ L * t := by nlinarith
    calc n * ε * h * i * Real.exp (i * (L * h)) =
          n * ε * (i * h) * Real.exp (i * (L * h)) := by ring
      _ ≤ n * ε * t * Real.exp (L * t) := by gcongr
  have key : ∀ i ≤ N, e i ≤ (n * ε * h) * i * Real.exp (L * h) ^ i := by
    intro i
    induction i with
    | zero =>
      intro _
      have : e 0 = 0 := by
        simp only [he_def, hYs, eulerSeq, gridPt_zero, hy.2.1, sub_self, abs_zero,
          Finset.sum_const_zero]
      rw [this]; simp
    | succ i ih =>
      intro hi
      have hiN : i ≤ N := by omega
      have h1 := ih hiN
      have hei : e i ≤ 1 := h1.trans ((hbound i hiN).trans hsmall)
      have hs := hstep i (by omega) hei
      set q := Real.exp (L * h) with hq_def
      have hq : 1 + h * L ≤ q := by
        have := Real.add_one_le_exp (L * h); rw [hq_def]; linarith [mul_comm h L]
      have hq1 : 1 ≤ q := by nlinarith
      have hc : 0 ≤ n * ε * h := by positivity
      have hpow : 0 ≤ q ^ i := by positivity
      calc e (i + 1) ≤ (1 + h * L) * e i + n * ε * h := hs
        _ ≤ (1 + h * L) * ((n * ε * h) * i * q ^ i) + n * ε * h := by gcongr
        _ ≤ q * ((n * ε * h) * i * q ^ i) + (n * ε * h) * q ^ (i + 1) := by
            have h5 : 0 ≤ (n * ε * h) * i * q ^ i := by positivity
            exact add_le_add (mul_le_mul_of_nonneg_right hq h5)
              (le_mul_of_one_le_right hc (one_le_pow₀ hq1))
        _ = (n * ε * h) * ((i + 1 : ℕ) : ℝ) * q ^ (i + 1) := by push_cast; ring
  have hfin := key N le_rfl
  have hN' := hbound N le_rfl
  have : e N = ∑ j, |Real.log (euler a Γ N x w t j) - Real.log (y t j)| := by
    simp only [he_def, gridPt_self hN]; rfl
  rw [← this]
  exact hfin.trans hN'

/- **The Euler approximations converge to any solution.** -/
theorem tendsto_euler (hx : x ∈ closedOrthant n) {t : ℝ≥0} (hy : SolvesUpTo a Γ w x y t)
    (k : Fin n) : Tendsto (fun N => euler a Γ N x w t k) atTop (𝓝 (y t k)) := by
  rcases (hx k).eq_or_lt with hk | hk
  · have h1 : ∀ N, euler a Γ N x w t k = 0 := fun N => eulerSeq_eq_zero hk.symm N
    simp only [h1, (hy.2.2 t le_rfl k).1 hk.symm]
    exact tendsto_const_nhds
  have hyt := ((hy.2.2 t le_rfl k).2 hk).1
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hy.1.continuousOn
  set M := max C 0 with hM_def
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ s ≤ t, ∀ j, y s j ≤ M := fun s hs j =>
    (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (y s) j)).trans
      ((hC s ⟨zero_le, hs⟩).trans (le_max_left _ _)))
  set L := (n : ℝ) * lipC a * M * Real.exp 1 with hL_def
  set B := (n : ℝ) * t * Real.exp (L * t) with hB_def
  have hB : 0 ≤ B := by positivity
  have hlog : Tendsto (fun N => Real.log (euler a Γ N x w t k)) atTop
      (𝓝 (Real.log (y t k))) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    set ε := min 1 η / (B + 1) with hε_def
    have hmin : 0 < min 1 η := lt_min one_pos hη
    have hε : 0 < ε := by positivity
    have hεB : ε * B < min 1 η := by
      rw [hε_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    have hgc : Continuous fun s : ℝ => logDrift a Γ (y s.toNNReal) :=
      (continuous_logDrift' a Γ).comp (hy.1.comp continuous_real_toNNReal)
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0 : ℝ)) (b := t)).uniformContinuousOn_of_continuous
        hgc.continuousOn) ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((t : ℝ) / δ)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : N ≠ 0 := by have := le_of_max_le_right hN; omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN1
    have hh : (t : ℝ) / N < δ := by
      rw [div_lt_iff₀ hNpos]
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast le_of_max_le_left hN
      rw [div_lt_iff₀ hδ] at hN₀
      nlinarith
    have hunif : ∀ i < N, ∀ τ ∈ Set.Icc ((gridPt t N i : ℝ)) (gridPt t N (i + 1)), ∀ j,
        |logDrift a Γ (y (gridPt t N i)) j - logDrift a Γ (y τ.toNNReal) j| ≤ ε := by
      intro i hi τ hτ j
      have hgi := coe_gridPt (t := t) hN1 hi.le
      have hgi1 := coe_gridPt (t := t) hN1 (show i + 1 ≤ N from hi)
      have hti : (gridPt t N i : ℝ) ∈ Set.Icc (0 : ℝ) t :=
        ⟨NNReal.coe_nonneg _, by exact_mod_cast gridPt_le t N i⟩
      have hτ' : τ ∈ Set.Icc (0 : ℝ) t :=
        ⟨(NNReal.coe_nonneg _).trans hτ.1,
          hτ.2.trans (by exact_mod_cast gridPt_le t N (i + 1))⟩
      have hdist : dist ((gridPt t N i : ℝ)) τ < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hτ.1])]
        have : (gridPt t N (i + 1) : ℝ) - gridPt t N i = t / N := by
          rw [hgi, hgi1]; push_cast; ring
        linarith [hτ.2]
      have h1 := hδu _ hti _ hτ' hdist
      have h2 := dist_le_pi_dist (logDrift a Γ (y (gridPt t N i : ℝ).toNNReal))
        (logDrift a Γ (y τ.toNNReal)) j
      rw [Real.toNNReal_coe, Real.dist_eq] at h2
      rw [Real.toNNReal_coe] at h1
      exact h2.trans h1.le
    have herr := euler_error hx hy hM0 hM hε.le hN1 hunif (by
      have : (n : ℝ) * ε * t * Real.exp (n * lipC a * M * Real.exp 1 * t) = ε * B := by
        rw [hB_def, hL_def]; ring
      rw [this]; exact hεB.le.trans (min_le_left _ _))
    rw [Real.dist_eq]
    have hsingle := Finset.single_le_sum
      (f := fun j => |Real.log (euler a Γ N x w t j) - Real.log (y t j)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ k)
    calc _ ≤ _ := hsingle
      _ ≤ _ := herr
      _ = ε * B := by rw [hB_def, hL_def]; ring
      _ < min 1 η := hεB
      _ ≤ η := min_le_right _ _
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  rw [Real.exp_log hyt] at hexp
  refine hexp.congr (fun N => ?_)
  simp only [Function.comp]
  exact Real.exp_log (eulerSeq_pos hk N)

/- **Identification on `[0, T]`.** -/
theorem flow_eq_of_solvesUpTo (hx : x ∈ closedOrthant n) {T : ℝ≥0}
    (hy : SolvesUpTo a Γ w x y T) {t : ℝ≥0} (ht : t ≤ T) : flow a Γ x w t = y t :=
  funext fun k => (tendsto_euler hx (hy.mono ht) k).limsup_eq

/- **Identification**: `flow` evaluates every solution. -/
theorem flow_eq_of_isSolution (hx : x ∈ closedOrthant n) (hy : IsSolution a Γ w x y)
    (t : ℝ≥0) : flow a Γ x w t = y t :=
  flow_eq_of_solvesUpTo hx (hy.solvesUpTo t) le_rfl

/- **Pathwise uniqueness.** -/
theorem isSolution_unique (hx : x ∈ closedOrthant n) {y' : ℝ≥0 → State n}
    (hy : IsSolution a Γ w x y) (hy' : IsSolution a Γ w x y') : y = y' :=
  funext fun t => (flow_eq_of_isSolution hx hy t).symm.trans (flow_eq_of_isSolution hx hy' t)

end Euler


/-! ### The flow property -/

/- The noise path of `IsFoodChain` for the outcome `ω`. -/
def noise {Ω : Type*} (Γ : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ℝ≥0 → Fin n → ℝ :=
  fun t k => ∑ l : Fin n, Γ l k * B l t ω

/- The noise path restarted at time `t₀`. -/
def shiftPath (w : ℝ≥0 → Fin n → ℝ) (t₀ : ℝ≥0) : ℝ≥0 → Fin n → ℝ := fun u => w (t₀ + u) - w t₀

section Shift

variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {w : ℝ≥0 → (Fin n → ℝ)}
  {x : State n} {y : ℝ≥0 → State n}

theorem IsSolution.mem_closedOrthant (hx : x ∈ closedOrthant n) (hy : IsSolution a Γ w x y)
    (t : ℝ≥0) : y t ∈ closedOrthant n := fun k => by
  rcases (hx k).eq_or_lt with hk | hk
  · exact ((hy.2.2 t k).1 hk.symm).ge
  · exact ((hy.2.2 t k).2 hk).1.le

/- **Flow property**: a solution restarted at `t₀` solves the equation driven by the
restarted noise. -/
theorem IsSolution.shift (hx : x ∈ closedOrthant n) (hy : IsSolution a Γ w x y) (t₀ : ℝ≥0) :
    IsSolution a Γ (shiftPath w t₀) (y t₀) (fun u => y (t₀ + u)) := by
  refine ⟨hy.1.comp (continuous_const.add continuous_id), by simp,
    fun u k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · have hx0 : x k = 0 := by
      rcases (hx k).eq_or_lt with h | h
      · exact h.symm
      · exact absurd hk ((hy.2.2 t₀ k).2 h).1.ne'
    exact (hy.2.2 _ k).1 hx0
  · have hxk : 0 < x k := by
      rcases (hx k).eq_or_lt with h | h
      · rw [(hy.2.2 t₀ k).1 h.symm] at hk; exact absurd hk (lt_irrefl _)
      · exact h
    refine ⟨((hy.2.2 _ k).2 hxk).1, ?_⟩
    rw [((hy.2.2 _ k).2 hxk).2, ((hy.2.2 t₀ k).2 hxk).2]
    have hc := continuous_drift_path (a := a) (Γ := Γ) hy.1 k
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 (t₀ : ℝ)) (hc.intervalIntegrable (t₀ : ℝ) ((t₀ + u : ℝ≥0) : ℝ))
    have h2 : (∫ s in (t₀ : ℝ)..((t₀ + u : ℝ≥0) : ℝ), logDrift a Γ (y s.toNNReal) k) =
        ∫ s in (0 : ℝ)..(u : ℝ), logDrift a Γ (y (t₀ + s.toNNReal)) k := by
      rw [NNReal.coe_add]
      have h3 := intervalIntegral.integral_comp_add_left
        (fun s : ℝ => logDrift a Γ (y s.toNNReal) k) (a := (0 : ℝ)) (b := (u : ℝ)) (t₀ : ℝ)
      rw [add_zero] at h3
      rw [← h3]
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le (NNReal.coe_nonneg u)] at hs
      rw [Real.toNNReal_add (NNReal.coe_nonneg t₀) hs.1, Real.toNNReal_coe]
    rw [← hsplit, h2]
    simp only [shiftPath, Pi.sub_apply]
    ring

/- The solution functional restarted at `t₀`. -/
theorem flow_shift (hx : x ∈ closedOrthant n) (hy : IsSolution a Γ w x y) (t₀ u : ℝ≥0) :
    flow a Γ (y t₀) (shiftPath w t₀) u = y (t₀ + u) :=
  flow_eq_of_isSolution (hy.mem_closedOrthant hx t₀) (hy.shift hx t₀) u

end Shift


/-! ### A priori bounds -/

section Apriori

variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ}

/- A bound on the corrected growth rates. -/
def growthBound (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin n, |correctedGrowth a Γ j.val|

/- A bound on the efficiencies. -/
def effBound (a : Coefficients n) : ℝ := ∑ j, |a.efficiency j|

theorem growthBound_nonneg : 0 ≤ growthBound a Γ :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem effBound_nonneg : 0 ≤ effBound a :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem coordinate_fin (x : State n) (k : Fin n) : coordinate x k.val = x k := by
  simp [coordinate, k.2]

theorem coordinate_nonneg {x : State n} (hx : x ∈ closedOrthant n) (m : ℕ) :
    0 ≤ coordinate x m := by
  unfold coordinate
  split_ifs
  · exact hx _
  · exact le_rfl

theorem attack_nonneg (ha : a.Positive) (k : Fin n) : 0 ≤ a.attack k := by
  rcases lt_or_ge (k.val + 1) n with h | h
  · exact (ha.2.2.2.1 k h).le
  · have : k.val + 1 = n := by omega
    exact (ha.2.2.2.2 k this).ge

theorem logDrift_le (ha : a.Positive) {y : State n} (hy : y ∈ closedOrthant n) (k : Fin n) :
    logDrift a Γ y k ≤ growthBound a Γ +
      (if k.val = 0 then 0 else effBound a * coordinate y (k.val - 1)) := by
  have hg : correctedGrowth a Γ k.val ≤ growthBound a Γ :=
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun j : Fin n => |correctedGrowth a Γ j.val|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ k))
  have hα : 0 ≤ a.attack k * coordinate y (k.val + 1) :=
    mul_nonneg (attack_nonneg ha k) (coordinate_nonneg hy _)
  unfold logDrift
  split_ifs with h0
  · have : 0 ≤ a.selfLimitation * y k := mul_nonneg ha.1.le (hy k)
    rw [neg_mul]
    linarith
  · have he : a.efficiency k ≤ effBound a :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |a.efficiency j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ k))
    have := mul_le_mul_of_nonneg_right he (coordinate_nonneg hy (k.val - 1))
    linarith

/- The a priori upper bounds, species by species. -/
def bnd (A E W T : ℝ) (x : State n) : ℕ → ℝ
  | 0 => coordinate x 0 * Real.exp (A * T + W)
  | m + 1 => coordinate x (m + 1) * Real.exp (A * T + E * T * bnd A E W T x m + W)

theorem bnd_nonneg {A E W T : ℝ} {x : State n} (hx : x ∈ closedOrthant n) :
    ∀ m, 0 ≤ bnd A E W T x m
  | 0 => mul_nonneg (coordinate_nonneg hx 0) (Real.exp_pos _).le
  | _ + 1 => mul_nonneg (coordinate_nonneg hx _) (Real.exp_pos _).le

theorem continuous_bnd (A E W T : ℝ) : ∀ m, Continuous fun x : State n => bnd A E W T x m
  | 0 => by
    simp only [bnd]
    exact (continuous_coordinate 0).mul continuous_const
  | m + 1 => by
    simp only [bnd]
    exact (continuous_coordinate _).mul (Real.continuous_exp.comp
      ((continuous_const.add (continuous_const.mul (continuous_bnd A E W T m))).add
        continuous_const))

theorem bnd_eq_zero {A E W T : ℝ} {x : State n} {k : Fin n} (hk : x k = 0) :
    bnd A E W T x k.val = 0 := by
  rcases h : k.val with _ | _
  · simp only [bnd]
    rw [← h, coordinate_fin, hk, zero_mul]
  · simp only [bnd]
    rw [← h, coordinate_fin, hk, zero_mul]

/- **A priori bound.** If `0 ≤ Y_k(s) ≤ x_k exp(∫₀ˢ logDrift(Y) k + w_k(s))` on `[0, T]`,
then the right-hand side is bounded by `bnd`. -/
theorem apriori (ha : a.Positive) {x : State n} (hx : x ∈ closedOrthant n) {T W : ℝ}
    {Yf : ℝ → State n} {wr : ℝ → State n}
    (hc : ContinuousOn Yf (Icc 0 T))
    (h0 : ∀ s ∈ Icc 0 T, Yf s ∈ closedOrthant n)
    (hle : ∀ s ∈ Icc 0 T, ∀ k, Yf s k ≤
      x k * Real.exp ((∫ u in (0 : ℝ)..s, logDrift a Γ (Yf u) k) + wr s k))
    (hW : ∀ s ∈ Icc 0 T, ∀ k, wr s k ≤ W) :
    ∀ m, ∀ k : Fin n, k.val = m → ∀ s ∈ Icc 0 T,
      x k * Real.exp ((∫ u in (0 : ℝ)..s, logDrift a Γ (Yf u) k) + wr s k) ≤
        bnd (growthBound a Γ) (effBound a) W T x m := by
  have hA : 0 ≤ growthBound a Γ := growthBound_nonneg
  have hE : 0 ≤ effBound a := effBound_nonneg
  have hint : ∀ k, ∀ s ∈ Icc 0 T,
      IntervalIntegrable (fun u => logDrift a Γ (Yf u) k) volume 0 s := by
    intro k s hs
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs.1]
    exact ((continuous_logDrift a Γ k).comp_continuousOn hc).mono
      (Set.Icc_subset_Icc_right hs.2)
  intro m
  induction m with
  | zero =>
    intro k hk s hs
    have hint_le : (∫ u in (0 : ℝ)..s, logDrift a Γ (Yf u) k) ≤ growthBound a Γ * T := by
      calc (∫ u in (0 : ℝ)..s, logDrift a Γ (Yf u) k) ≤ ∫ u in (0 : ℝ)..s, growthBound a Γ :=
            intervalIntegral.integral_mono_on hs.1 (hint k s hs) intervalIntegrable_const
              (fun u hu => by
                have := logDrift_le (Γ := Γ) ha (h0 u ⟨hu.1, hu.2.trans hs.2⟩) k
                simp only [hk, ↓reduceIte, add_zero] at this
                exact this)
        _ = s * growthBound a Γ := by simp
        _ ≤ growthBound a Γ * T := by nlinarith [hs.2]
    simp only [bnd]
    rw [← hk, coordinate_fin]
    gcongr
    · exact hx k
    · linarith [hW s hs k]
  | succ m ih =>
    intro k hk s hs
    have hm : m < n := by omega
    set k' : Fin n := ⟨m, hm⟩ with hk'
    set V := bnd (growthBound a Γ) (effBound a) W T x m with hV
    have hV0 : 0 ≤ V := bnd_nonneg hx m
    have hint_le : (∫ u in (0 : ℝ)..s, logDrift a Γ (Yf u) k) ≤
        (growthBound a Γ + effBound a * V) * T := by
      calc (∫ u in (0 : ℝ)..s, logDrift a Γ (Yf u) k)
          ≤ ∫ u in (0 : ℝ)..s, (growthBound a Γ + effBound a * V) :=
            intervalIntegral.integral_mono_on hs.1 (hint k s hs) intervalIntegrable_const
              (fun u hu => by
                have hu' : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans hs.2⟩
                have h1 := logDrift_le (Γ := Γ) ha (h0 u hu') k
                have hk0 : k.val ≠ 0 := by omega
                simp only [hk0, ↓reduceIte] at h1
                have h2 : coordinate (Yf u) (k.val - 1) = Yf u k' := by
                  rw [show k.val - 1 = m by omega]
                  exact coordinate_fin (Yf u) k'
                have h3 : Yf u k' ≤ V := (hle u hu' k').trans (ih k' rfl u hu')
                rw [h2] at h1
                have := mul_le_mul_of_nonneg_left h3 hE
                linarith)
        _ = s * (growthBound a Γ + effBound a * V) := by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ (growthBound a Γ + effBound a * V) * T := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
    simp only [bnd]
    rw [← hk, coordinate_fin, ← hV]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hx k)
    have : (growthBound a Γ + effBound a * V) * T =
        growthBound a Γ * T + effBound a * T * V := by ring
    linarith [hW s hs k]

end Apriori

/-! ### Global existence -/

section Existence

variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ}

theorem abs_logDrift_le (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (y : State n)
    (k : Fin n) : |logDrift a Γ y k| ≤ growthBound a Γ + lipC a * ∑ j, |y j| := by
  have h1 := abs_logDrift_sub_le a Γ y 0 k
  rw [logDrift_zero] at h1
  simp only [Pi.zero_apply, sub_zero] at h1
  have h2 : |correctedGrowth a Γ k.val| ≤ growthBound a Γ :=
    Finset.single_le_sum (f := fun j : Fin n => |correctedGrowth a Γ j.val|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ k)
  have h3 := abs_sub_abs_le_abs_sub (logDrift a Γ y k) (correctedGrowth a Γ k.val)
  linarith

/- The truncated state used in the existence proof. -/
def truncState (x : State n) (wr : ℝ → State n) (R s : ℝ) (v : State n) : State n :=
  fun j => if 0 < x j then Real.exp (min (v j + wr s j) R) else 0

theorem truncState_lip (x : State n) (wr : ℝ → State n) (R s : ℝ) (v v' : State n) :
    ∑ j, |truncState x wr R s v j - truncState x wr R s v' j| ≤
      n * (Real.exp R * dist v v') := by
  have : ∀ j, |truncState x wr R s v j - truncState x wr R s v' j| ≤
      Real.exp R * dist v v' := by
    intro j
    simp only [truncState]
    split_ifs
    · refine (abs_exp_min_sub_le _ _ R).trans ?_
      gcongr
      rw [show v j + wr s j - (v' j + wr s j) = v j - v' j by ring, ← Real.dist_eq]
      exact dist_le_pi_dist v v' j
    · simp only [sub_self, abs_zero]; positivity
  calc ∑ j, |truncState x wr R s v j - truncState x wr R s v' j|
      ≤ ∑ _j : Fin n, Real.exp R * dist v v' := Finset.sum_le_sum (fun j _ => this j)
    _ = n * (Real.exp R * dist v v') := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem truncState_bd (x : State n) (wr : ℝ → State n) (R s : ℝ) (v : State n) :
    ∑ j, |truncState x wr R s v j| ≤ n * Real.exp R := by
  have : ∀ j, |truncState x wr R s v j| ≤ Real.exp R := by
    intro j
    simp only [truncState]
    split_ifs
    · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (min_le_right _ _)
    · simp only [abs_zero]; positivity
  calc ∑ j, |truncState x wr R s v j| ≤ ∑ _j : Fin n, Real.exp R :=
        Finset.sum_le_sum (fun j _ => this j)
    _ = n * Real.exp R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem continuous_truncState (x : State n) {wr : ℝ → State n} (hwrc : Continuous wr)
    (R : ℝ) : Continuous (fun p : ℝ × State n => truncState x wr R p.1 p.2) := by
  refine continuous_pi (fun j => ?_)
  simp only [truncState]
  split_ifs
  · exact Real.continuous_exp.comp ((((continuous_apply j).comp continuous_snd).add
      ((continuous_apply j).comp (hwrc.comp continuous_fst))).min continuous_const)
  · exact continuous_const

theorem truncState_nonneg (x : State n) (wr : ℝ → State n) (R s : ℝ) (v : State n) :
    truncState x wr R s v ∈ closedOrthant n := by
  intro j
  simp only [truncState]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/- Global (on `[0, T]`) solutions of the truncated system, by Picard–Lindelöf. -/
theorem exists_truncated (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (x : State n)
    {wr : ℝ → State n} (hwrc : Continuous wr) (R : ℝ) {Tr : ℝ} (hT0 : 0 ≤ Tr) :
    ∃ v : ℝ → State n, ContinuousOn v (Icc 0 Tr) ∧ ∀ s ∈ Icc 0 Tr, ∀ k,
      v s k = Real.log (x k) + ∫ u in (0 : ℝ)..s, logDrift a Γ (truncState x wr R u (v u)) k := by
  set f : ℝ → State n → State n := fun s v k => logDrift a Γ (truncState x wr R s v) k with hf
  set v₀ : State n := fun k => Real.log (x k) with hv₀
  have hA0 : 0 ≤ growthBound a Γ := growthBound_nonneg
  have hC0 : 0 ≤ lipC a := lipC_nonneg a
  have hf_cont : Continuous (fun p : ℝ × State n => f p.1 p.2) :=
    (continuous_logDrift' a Γ).comp (continuous_truncState x hwrc R)
  set cK : ℝ := lipC a * (n * Real.exp R) with hcK
  set cL : ℝ := growthBound a Γ + lipC a * (n * Real.exp R) with hcL
  have hcK0 : 0 ≤ cK := by positivity
  have hcL0 : 0 ≤ cL := by positivity
  have hPL : IsPicardLindelof f (tmin := 0) (tmax := Tr)
      (⟨0, le_rfl, hT0⟩ : Icc (0 : ℝ) Tr) v₀ (cL * Tr).toNNReal 0 cL.toNNReal cK.toNNReal := by
    refine ⟨fun s _ => ?_, fun v _ => ?_, fun s _ v _ => ?_, ?_⟩
    · refine (LipschitzWith.of_dist_le_mul fun v v' => ?_).lipschitzOnWith
      rw [Real.coe_toNNReal _ hcK0]
      refine (dist_pi_le_iff (by positivity)).2 (fun k => ?_)
      rw [Real.dist_eq]
      refine (abs_logDrift_sub_le a Γ _ _ k).trans ?_
      calc lipC a * ∑ j, |truncState x wr R s v j - truncState x wr R s v' j|
          ≤ lipC a * (n * (Real.exp R * dist v v')) :=
            mul_le_mul_of_nonneg_left (truncState_lip x wr R s v v') hC0
        _ = cK * dist v v' := by rw [hcK]; ring
    · exact (hf_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    · rw [Real.coe_toNNReal _ hcL0]
      refine (pi_norm_le_iff_of_nonneg hcL0).2 (fun k => ?_)
      rw [Real.norm_eq_abs]
      refine (abs_logDrift_le a Γ _ k).trans ?_
      have := mul_le_mul_of_nonneg_left (truncState_bd x wr R s v) hC0
      rw [hcL]
      linarith
    · rw [Real.coe_toNNReal _ hcL0, Real.coe_toNNReal _ (by positivity), NNReal.coe_zero,
        sub_zero]
      simp only [sub_zero, sub_self]
      rw [max_eq_left hT0]
  obtain ⟨v, hv0, hvd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hv0' : v 0 = v₀ := hv0
  have hvc : ContinuousOn v (Icc 0 Tr) := fun s hs => (hvd s hs).continuousWithinAt
  have hfvc : ∀ k, ContinuousOn (fun u => f u (v u) k) (Icc 0 Tr) := fun k =>
    (continuous_apply k).comp_continuousOn
      (hf_cont.comp_continuousOn (continuousOn_id.prodMk hvc))
  refine ⟨v, hvc, fun s hs k => ?_⟩
  have hd : ∀ u ∈ Ioo 0 s, HasDerivAt (fun r => v r k) (f u (v u) k) u := fun u hu =>
    ((hasDerivWithinAt_pi.1 (hvd u ⟨hu.1.le, hu.2.le.trans hs.2⟩)) k).hasDerivAt
      (Icc_mem_nhds hu.1 (hu.2.trans_le hs.2))
  have hck : ContinuousOn (fun r => v r k) (Icc 0 s) :=
    ((continuous_apply k).comp_continuousOn hvc).mono (Set.Icc_subset_Icc_right hs.2)
  have hint : IntervalIntegrable (fun u => f u (v u) k) volume 0 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs.1]
    exact (hfvc k).mono (Set.Icc_subset_Icc_right hs.2)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hck hd hint
  have h2 : (∫ u in (0 : ℝ)..s, logDrift a Γ (truncState x wr R u (v u)) k) =
      ∫ u in (0 : ℝ)..s, f u (v u) k := rfl
  rw [h2, this, hv0']
  simp only [hv₀]
  ring

/- Existence of a solution on `[0, T]`, via Picard–Lindelöf for a truncated system and the
a priori bounds. -/
theorem exists_solvesUpTo (ha : a.Positive) {w : ℝ≥0 → (Fin n → ℝ)} (hw : Continuous w)
    (hw0 : w 0 = 0) {x : State n} (hx : x ∈ closedOrthant n) (T : ℝ≥0) :
    ∃ y, SolvesUpTo a Γ w x y T := by
  have hT0 : 0 ≤ (T : ℝ) := T.2
  set wr : ℝ → State n := fun s => w s.toNNReal with hwr
  have hwrc : Continuous wr := hw.comp continuous_real_toNNReal
  obtain ⟨W0, hW0⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).exists_bound_of_continuousOn
      hwrc.continuousOn
  have hW : ∀ s ∈ Icc 0 (T : ℝ), ∀ k, wr s k ≤ W0 := fun s hs k =>
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((norm_le_pi_norm (wr s) k).trans (hW0 s hs)))
  set V := bnd (growthBound a Γ) (effBound a) W0 (T : ℝ) x with hV
  set R : ℝ := ∑ k : Fin n, |Real.log (V k.val)| with hR_def
  have hR : ∀ k : Fin n, Real.log (V k.val) ≤ R := fun k =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k : Fin n => |Real.log (V k.val)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  obtain ⟨v, hvc, hvint⟩ := exists_truncated a Γ x hwrc R hT0
  set Yf : ℝ → State n := fun s => truncState x wr R s (v s) with hYf
  have hYfc : ContinuousOn Yf (Icc 0 (T : ℝ)) := by
    have h := (continuous_truncState x hwrc R).comp_continuousOn
      (s := Icc 0 (T : ℝ)) (continuousOn_id.prodMk hvc)
    rw [hYf]
    exact h
  have h0 : ∀ s ∈ Icc 0 (T : ℝ), Yf s ∈ closedOrthant n :=
    fun s _ => truncState_nonneg x wr R s (v s)
  have hle : ∀ s ∈ Icc 0 (T : ℝ), ∀ k, Yf s k ≤
      x k * Real.exp ((∫ u in (0 : ℝ)..s, logDrift a Γ (Yf u) k) + wr s k) := by
    intro s hs k
    by_cases hk : 0 < x k
    · have : Yf s k = Real.exp (min (v s k + wr s k) R) := by
        simp only [hYf, truncState, hk, ↓reduceIte]
      rw [this, hvint s hs k]
      calc Real.exp (min (Real.log (x k) + (∫ u in (0 : ℝ)..s, logDrift a Γ (Yf u) k) +
            wr s k) R)
          ≤ Real.exp (Real.log (x k) + (∫ u in (0 : ℝ)..s, logDrift a Γ (Yf u) k) + wr s k) :=
            Real.exp_le_exp.2 (min_le_left _ _)
        _ = _ := by rw [add_assoc, Real.exp_add, Real.exp_log hk]
    · have hx0 : x k = 0 := le_antisymm (not_lt.1 hk) (hx k)
      have : Yf s k = 0 := by simp only [hYf, truncState, hk, ↓reduceIte]
      rw [this, hx0, zero_mul]
  have hbd := apriori (Γ := Γ) ha hx hYfc h0 hle hW
  have hZ : ∀ s ∈ Icc 0 (T : ℝ), ∀ k, 0 < x k → v s k + wr s k ≤ R := by
    intro s hs k hk
    have h1 := hbd k.val k rfl s hs
    have hpos : 0 < x k * Real.exp ((∫ u in (0 : ℝ)..s, logDrift a Γ (Yf u) k) + wr s k) :=
      mul_pos hk (Real.exp_pos _)
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp, ← add_assoc] at h2
    have h3 : v s k = Real.log (x k) + ∫ u in (0 : ℝ)..s, logDrift a Γ (Yf u) k :=
      hvint s hs k
    rw [← h3] at h2
    exact h2.trans (hR k)
  have hYfeq : ∀ s ∈ Icc 0 (T : ℝ), ∀ k, 0 < x k → Yf s k = Real.exp (v s k + wr s k) := by
    intro s hs k hk
    simp only [hYf, truncState, hk, ↓reduceIte, min_eq_left (hZ s hs k hk)]
  have hYf0 : ∀ s, ∀ k, ¬ 0 < x k → Yf s k = 0 := by
    intro s k hk
    simp only [hYf, truncState, hk, ↓reduceIte]
  have hmem : ∀ t : ℝ≥0, min (t : ℝ) T ∈ Icc 0 (T : ℝ) :=
    fun t => ⟨le_min t.2 hT0, min_le_right _ _⟩
  refine ⟨fun t => Yf (min (t : ℝ) T), ?_, ?_, fun t ht k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · exact hYfc.comp_continuous (continuous_subtype_val.min continuous_const) hmem
  · funext k
    simp only [NNReal.coe_zero, min_eq_left hT0]
    by_cases hk : 0 < x k
    · rw [hYfeq 0 ⟨le_rfl, hT0⟩ k hk, hvint 0 ⟨le_rfl, hT0⟩ k]
      simp only [intervalIntegral.integral_same, add_zero, hwr, Real.toNNReal_zero, hw0,
        Pi.zero_apply]
      exact Real.exp_log hk
    · rw [hYf0 0 k hk]
      exact (le_antisymm (not_lt.1 hk) (hx k)).symm
  · exact hYf0 _ k (by rw [hk]; exact lt_irrefl 0)
  · have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
    have hts : min (t : ℝ) T = t := min_eq_left htT
    have hmt : (t : ℝ) ∈ Icc 0 (T : ℝ) := ⟨t.2, htT⟩
    simp only [hts]
    rw [hYfeq t hmt k hk]
    refine ⟨Real.exp_pos _, ?_⟩
    rw [Real.log_exp, hvint t hmt k]
    have hcongr : (∫ u in (0 : ℝ)..(t : ℝ), logDrift a Γ (truncState x wr R u (v u)) k) =
        ∫ u in (0 : ℝ)..(t : ℝ), logDrift a Γ (Yf (min ((u.toNNReal : ℝ≥0) : ℝ) T)) k := by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu
      simp only [hYf]
      rw [Real.coe_toNNReal u hu.1, min_eq_left (hu.2.trans htT)]
    rw [hcongr]
    simp only [hwr, Real.toNNReal_coe]

/- **Global existence**: for continuous noise with `w 0 = 0`, `flow` is a solution from
every initial point of the closed orthant. -/
theorem isSolution_flow (ha : a.Positive) {w : ℝ≥0 → (Fin n → ℝ)} (hw : Continuous w)
    (hw0 : w 0 = 0) {x : State n} (hx : x ∈ closedOrthant n) :
    IsSolution a Γ w x (flow a Γ x w) := by
  have hT : ∀ T, ∃ y, SolvesUpTo a Γ w x y T := exists_solvesUpTo ha hw hw0 hx
  choose Y hY using hT
  have heq : ∀ T t, t ≤ T → flow a Γ x w t = Y T t := fun T t ht =>
    flow_eq_of_solvesUpTo hx (hY T) ht
  refine ⟨?_, ?_, fun t k => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    have : Y (t + 1) =ᶠ[𝓝 t] flow a Γ x w := by
      filter_upwards [Iio_mem_nhds (show t < t + 1 from lt_add_one t)] with s hs using
        (heq (t + 1) s hs.le).symm
    exact ((hY (t + 1)).1.continuousAt).congr this
  · rw [heq 0 0 le_rfl]; exact (hY 0).2.1
  · have h1 := (hY t).2.2 t le_rfl k
    rw [heq t t le_rfl]
    have hint : (∫ s in (0 : ℝ)..(t : ℝ), logDrift a Γ (flow a Γ x w s.toNNReal) k) =
        ∫ s in (0 : ℝ)..(t : ℝ), logDrift a Γ (Y t s.toNNReal) k := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hs
      rw [heq t s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)]
    rw [hint]
    exact h1

theorem exists_isSolution (ha : a.Positive) {w : ℝ≥0 → (Fin n → ℝ)} (hw : Continuous w)
    (hw0 : w 0 = 0) {x : State n} (hx : x ∈ closedOrthant n) :
    ∃ y, IsSolution a Γ w x y :=
  ⟨_, isSolution_flow ha hw hw0 hx⟩

/- The hypothesis `w 0 = 0` is necessary for existence from every initial point. -/
theorem noise_zero_of_exists {w : ℝ≥0 → (Fin n → ℝ)}
    (hex : ∀ x ∈ closedOrthant n, ∃ y, IsSolution a Γ w x y) : w 0 = 0 := by
  obtain ⟨y, hy⟩ := hex (fun _ => 1) (fun _ => zero_le_one)
  funext k
  have h := ((hy.2.2 0 k).2 one_pos).2
  rw [hy.2.1] at h
  simp at h
  exact h.symm

end Existence


/-! ### Continuity in the initial point -/

section Continuity

variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {w : ℝ≥0 → (Fin n → ℝ)}

/- Grönwall's inequality in integral form. -/
theorem gronwall_integral {Δ : ℝ → ℝ} {δ K T : ℝ} (hK : 0 < K) (hΔc : Continuous Δ)
    (hΔ0 : ∀ s ∈ Icc 0 T, 0 ≤ Δ s)
    (h : ∀ s ∈ Icc 0 T, Δ s ≤ δ + K * ∫ u in (0 : ℝ)..s, Δ u) :
    ∀ s ∈ Icc 0 T, Δ s ≤ δ * Real.exp (K * s) := by
  set F : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, Δ u with hF_def
  have hF : ∀ s, HasDerivAt F (Δ s) s := fun s =>
    (hΔc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hF0 : ∀ s ∈ Icc 0 T, 0 ≤ F s := fun s hs =>
    intervalIntegral.integral_nonneg hs.1 (fun u hu => hΔ0 u ⟨hu.1, hu.2.trans hs.2⟩)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := F) (f' := Δ) (δ := 0) (K := K)
    (ε := δ) (a := 0) (b := T)
    (fun s _ => (hF s).continuousAt.continuousWithinAt)
    (fun s _ => (hF s).hasDerivWithinAt)
    (by simp [hF_def])
    (fun s hs => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hΔ0 s ⟨hs.1, hs.2.le⟩),
        abs_of_nonneg (hF0 s ⟨hs.1, hs.2.le⟩)]
      linarith [h s ⟨hs.1, hs.2.le⟩])
  intro s hs
  have h1 := hg s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (hF0 s hs), sub_zero, gronwallBound_of_K_ne_0 hK.ne']
    at h1
  simp only [zero_mul, zero_add] at h1
  have h2 := h s hs
  have h3 : K * F s ≤ δ * (Real.exp (K * s) - 1) := by
    calc K * F s ≤ K * (δ / K * (Real.exp (K * s) - 1)) :=
          mul_le_mul_of_nonneg_left h1 hK.le
      _ = δ * (Real.exp (K * s) - 1) := by field_simp
  have h4 : F s = ∫ u in (0 : ℝ)..s, Δ u := rfl
  rw [← h4] at h2
  linarith

/- A priori bound for solutions. -/
theorem IsSolution.le_bnd (ha : a.Positive) {x : State n} {y : ℝ≥0 → State n}
    (hx : x ∈ closedOrthant n) (hy : IsSolution a Γ w x y) {T : ℝ≥0} {W : ℝ}
    (hW : ∀ s ≤ T, ∀ k, w s k ≤ W) :
    ∀ s ≤ T, ∀ k, y s k ≤ bnd (growthBound a Γ) (effBound a) W T x k.val := by
  set Yf : ℝ → State n := fun u => y u.toNNReal with hYf
  set wr : ℝ → State n := fun u => w u.toNNReal with hwr
  have hc : ContinuousOn Yf (Icc 0 (T : ℝ)) :=
    (hy.1.comp continuous_real_toNNReal).continuousOn
  have h0 : ∀ s ∈ Icc 0 (T : ℝ), Yf s ∈ closedOrthant n := fun s _ =>
    hy.mem_closedOrthant hx _
  have hle : ∀ s ∈ Icc 0 (T : ℝ), ∀ k, Yf s k ≤
      x k * Real.exp ((∫ u in (0 : ℝ)..s, logDrift a Γ (Yf u) k) + wr s k) := by
    intro s hs k
    rcases (hx k).eq_or_lt with hk | hk
    · have : Yf s k = 0 := (hy.2.2 _ k).1 hk.symm
      rw [this, ← hk, zero_mul]
    · have h1 := (hy.2.2 s.toNNReal k).2 hk
      rw [Real.coe_toNNReal s hs.1] at h1
      have e : Yf s k = x k * Real.exp ((∫ u in (0 : ℝ)..s, logDrift a Γ (y u.toNNReal) k) +
          w s.toNNReal k) := by
        change y s.toNNReal k = _
        rw [← Real.exp_log h1.1, h1.2, add_assoc, Real.exp_add, Real.exp_log hk]
      exact e.le
  have hW' : ∀ s ∈ Icc 0 (T : ℝ), ∀ k, wr s k ≤ W := fun s hs k =>
    hW _ (Real.toNNReal_le_iff_le_coe.2 hs.2) k
  have hb := apriori (Γ := Γ) ha hx hc h0 hle hW'
  intro s hs k
  have hs' : (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s.2, by exact_mod_cast hs⟩
  have h1 := (hle s hs' k).trans (hb k.val k rfl s hs')
  simpa [hYf] using h1

/- Stability estimate: dependence on the initial point at coordinates that are positive at
the reference point. -/
theorem stability {x x₀ : State n} {y y₀ : ℝ≥0 → State n} (hx : x ∈ closedOrthant n)
    (hx₀ : x₀ ∈ closedOrthant n) (hy : IsSolution a Γ w x y) (hy₀ : IsSolution a Γ w x₀ y₀)
    {T : ℝ≥0} {M β : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s ≤ T, ∀ i, y s i ≤ M ∧ y₀ s i ≤ M)
    (hP : ∀ j, 0 < x₀ j → 0 < x j)
    (hβ : ∀ s ≤ T, ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < x₀ i), y s i ≤ β)
    (k : Fin n) (hk : 0 < x₀ k) :
    |y T k - y₀ T k| ≤
      M * (((∑ j ∈ Finset.univ.filter (fun j => 0 < x₀ j), |Real.log (x j) - Real.log (x₀ j)|)
        + n * lipC a * T * β) * Real.exp ((n * lipC a * M + 1) * T)) := by
  set P := Finset.univ.filter (fun j => 0 < x₀ j) with hP_def
  set Q := Finset.univ.filter (fun j => ¬ 0 < x₀ j) with hQ_def
  have hC0 := lipC_nonneg a
  have hβ0 : 0 ≤ β := (Finset.sum_nonneg (fun i _ => hy.mem_closedOrthant hx 0 i)).trans
    (hβ 0 (zero_le))
  have hposP : ∀ j ∈ P, ∀ s, 0 < y s j ∧ 0 < y₀ s j := by
    intro j hj s
    have hj' : 0 < x₀ j := (Finset.mem_filter.1 hj).2
    exact ⟨((hy.2.2 s j).2 (hP j hj')).1, ((hy₀.2.2 s j).2 hj').1⟩
  set Δ : ℝ → ℝ := fun s => ∑ j ∈ P,
    |Real.log (y s.toNNReal j) - Real.log (y₀ s.toNNReal j)| with hΔ_def
  have hΔc : Continuous Δ := by
    refine continuous_finsetSum _ (fun j hj => ?_)
    refine (((continuous_apply j).comp (hy.1.comp continuous_real_toNNReal)).log
      (fun s => (hposP j hj _).1.ne')).sub
      (((continuous_apply j).comp (hy₀.1.comp continuous_real_toNNReal)).log
      (fun s => (hposP j hj _).2.ne')) |>.abs
  have hΔ0 : ∀ s, 0 ≤ Δ s := fun s => Finset.sum_nonneg (fun j _ => abs_nonneg _)
  -- pointwise difference of the states
  have hdiff : ∀ s : ℝ≥0, s ≤ T → ∑ i, |y s i - y₀ s i| ≤ M * Δ s + β := by
    intro s hs
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < x₀ i)]
    have h1 : ∑ i ∈ P, |y s i - y₀ s i| ≤ M * Δ s := by
      rw [hΔ_def]
      simp only [Real.toNNReal_coe]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hp := hposP i hi s
      calc |y s i - y₀ s i| =
            |Real.exp (Real.log (y s i)) - Real.exp (Real.log (y₀ s i))| := by
            rw [Real.exp_log hp.1, Real.exp_log hp.2]
        _ ≤ max (Real.exp (Real.log (y s i))) (Real.exp (Real.log (y₀ s i))) *
            |Real.log (y s i) - Real.log (y₀ s i)| := abs_exp_sub_exp_le _ _
        _ ≤ M * |Real.log (y s i) - Real.log (y₀ s i)| := by
            rw [Real.exp_log hp.1, Real.exp_log hp.2]
            gcongr
            exact max_le (hM s hs i).1 (hM s hs i).2
    have h2 : ∑ i ∈ Q, |y s i - y₀ s i| ≤ β := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i hi => ?_))) (hβ s hs)
      have hi' : ¬ 0 < x₀ i := (Finset.mem_filter.1 hi).2
      have hx0 : x₀ i = 0 := le_antisymm (not_lt.1 hi') (hx₀ i)
      rw [(hy₀.2.2 s i).1 hx0, sub_zero, abs_of_nonneg (hy.mem_closedOrthant hx s i)]
    linarith
  -- the integral inequality
  set α := ∑ j ∈ P, |Real.log (x j) - Real.log (x₀ j)| with hα_def
  set K := n * lipC a * M + 1 with hK_def
  have hK : 0 < K := by positivity
  have hcont_d : ∀ j, Continuous fun u : ℝ =>
      logDrift a Γ (y u.toNNReal) j - logDrift a Γ (y₀ u.toNNReal) j := fun j =>
    (continuous_drift_path hy.1 j).sub (continuous_drift_path hy₀.1 j)
  have hlog : ∀ s ∈ Icc (0 : ℝ) T, ∀ j ∈ P,
      |Real.log (y s.toNNReal j) - Real.log (y₀ s.toNNReal j)| ≤
        |Real.log (x j) - Real.log (x₀ j)| +
          (lipC a * M * (∫ u in (0 : ℝ)..s, Δ u) + lipC a * β * T) := by
    intro s hs j hj
    have hj' : 0 < x₀ j := (Finset.mem_filter.1 hj).2
    have e1 := ((hy.2.2 s.toNNReal j).2 (hP j hj')).2
    have e2 := ((hy₀.2.2 s.toNNReal j).2 hj').2
    rw [Real.coe_toNNReal s hs.1] at e1 e2
    have hsplit : Real.log (y s.toNNReal j) - Real.log (y₀ s.toNNReal j) =
        (Real.log (x j) - Real.log (x₀ j)) + ∫ u in (0 : ℝ)..s,
          (logDrift a Γ (y u.toNNReal) j - logDrift a Γ (y₀ u.toNNReal) j) := by
      rw [e1, e2, intervalIntegral.integral_sub
        ((continuous_drift_path hy.1 j).intervalIntegrable _ _)
        ((continuous_drift_path hy₀.1 j).intervalIntegrable _ _)]
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (intervalIntegral.abs_integral_le_integral_abs hs.1).trans ?_
    have hpt : ∀ u ∈ Icc (0 : ℝ) s,
        |logDrift a Γ (y u.toNNReal) j - logDrift a Γ (y₀ u.toNNReal) j| ≤
          lipC a * M * Δ u + lipC a * β := by
      intro u hu
      have hu' : u.toNNReal ≤ T :=
        Real.toNNReal_le_iff_le_coe.2 (hu.2.trans hs.2)
      refine (abs_logDrift_sub_le a Γ _ _ j).trans ?_
      have := mul_le_mul_of_nonneg_left (hdiff u.toNNReal hu') hC0
      have hΔu : Δ (u.toNNReal : ℝ) = Δ u := by
        simp only [hΔ_def, Real.toNNReal_coe]
      rw [hΔu] at this
      linarith
    calc (∫ u in (0 : ℝ)..s,
          |logDrift a Γ (y u.toNNReal) j - logDrift a Γ (y₀ u.toNNReal) j|)
        ≤ ∫ u in (0 : ℝ)..s, (lipC a * M * Δ u + lipC a * β) :=
          intervalIntegral.integral_mono_on hs.1 ((hcont_d j).abs.intervalIntegrable _ _)
            (((continuous_const.mul hΔc).add continuous_const).intervalIntegrable _ _) hpt
      _ = lipC a * M * (∫ u in (0 : ℝ)..s, Δ u) + lipC a * β * s := by
          have hi1 : IntervalIntegrable (fun u => lipC a * M * Δ u) volume 0 s :=
            (continuous_const.mul hΔc).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1
            intervalIntegrable_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const]
          simp only [sub_zero, smul_eq_mul]
          ring
      _ ≤ lipC a * M * (∫ u in (0 : ℝ)..s, Δ u) + lipC a * β * T := by
          gcongr
          exact hs.2
  have hcardP : (P.card : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => 0 < x₀ j)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hineq : ∀ s ∈ Icc (0 : ℝ) T,
      Δ s ≤ (α + n * lipC a * T * β) + K * ∫ u in (0 : ℝ)..s, Δ u := by
    intro s hs
    have hI0 : 0 ≤ ∫ u in (0 : ℝ)..s, Δ u :=
      intervalIntegral.integral_nonneg hs.1 (fun u _ => hΔ0 u)
    have hc0 : 0 ≤ lipC a * M * (∫ u in (0 : ℝ)..s, Δ u) + lipC a * β * T := by positivity
    calc Δ s ≤ ∑ j ∈ P, (|Real.log (x j) - Real.log (x₀ j)| +
          (lipC a * M * (∫ u in (0 : ℝ)..s, Δ u) + lipC a * β * T)) :=
          Finset.sum_le_sum (fun j hj => hlog s hs j hj)
      _ = α + P.card * (lipC a * M * (∫ u in (0 : ℝ)..s, Δ u) + lipC a * β * T) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ α + n * (lipC a * M * (∫ u in (0 : ℝ)..s, Δ u) + lipC a * β * T) := by
          gcongr
      _ ≤ (α + n * lipC a * T * β) + K * ∫ u in (0 : ℝ)..s, Δ u := by
          rw [hK_def]; nlinarith
  have hg := gronwall_integral hK hΔc (fun s _ => hΔ0 s) hineq (T : ℝ) ⟨T.2, le_rfl⟩
  have hkP : k ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
  have hsingle : |Real.log (y T k) - Real.log (y₀ T k)| ≤ Δ T := by
    have := Finset.single_le_sum
      (f := fun j => |Real.log (y (T : ℝ).toNNReal j) - Real.log (y₀ (T : ℝ).toNNReal j)|)
      (fun j _ => abs_nonneg _) hkP
    simpa [hΔ_def] using this
  have hp := hposP k hkP T
  calc |y T k - y₀ T k| =
        |Real.exp (Real.log (y T k)) - Real.exp (Real.log (y₀ T k))| := by
        rw [Real.exp_log hp.1, Real.exp_log hp.2]
    _ ≤ max (Real.exp (Real.log (y T k))) (Real.exp (Real.log (y₀ T k))) *
        |Real.log (y T k) - Real.log (y₀ T k)| := abs_exp_sub_exp_le _ _
    _ ≤ M * Δ T := by
        rw [Real.exp_log hp.1, Real.exp_log hp.2]
        exact mul_le_mul (max_le (hM T le_rfl k).1 (hM T le_rfl k).2) hsingle
          (abs_nonneg _) hM0
    _ ≤ _ := mul_le_mul_of_nonneg_left hg hM0

/- **Continuity in the initial point** on the closed orthant (including boundary points),
for continuous noise with `w 0 = 0`. -/
theorem continuousOn_flow (ha : a.Positive) (hw : Continuous w) (hw0 : w 0 = 0) (t : ℝ≥0) :
    ContinuousOn (fun x => flow a Γ x w t) (closedOrthant n) := by
  intro x₀ hx₀
  have hsol : ∀ x ∈ closedOrthant n, IsSolution a Γ w x (flow a Γ x w) := fun x hx =>
    isSolution_flow ha hw hw0 hx
  obtain ⟨W0, hW0⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hw.continuousOn
  have hW : ∀ s ≤ t, ∀ k, w s k ≤ W0 := fun s hs k =>
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((norm_le_pi_norm (w s) k).trans (hW0 s ⟨zero_le, hs⟩)))
  set bd : State n → ℕ → ℝ := fun x m => bnd (growthBound a Γ) (effBound a) W0 t x m with hbd
  have hbdc : ∀ m, Continuous fun x => bd x m := fun m => continuous_bnd _ _ _ _ m
  have hle : ∀ x ∈ closedOrthant n, ∀ s ≤ t, ∀ k, flow a Γ x w s k ≤ bd x k.val :=
    fun x hx => (hsol x hx).le_bnd ha hx hW
  set S := closedOrthant n
  refine tendsto_pi_nhds.2 (fun k => ?_)
  rcases (hx₀ k).eq_or_lt with hk | hk
  · -- boundary coordinate: squeeze between `0` and the a priori bound
    have hval : flow a Γ x₀ w t k = 0 := ((hsol x₀ hx₀).2.2 t k).1 hk.symm
    change Tendsto _ _ (𝓝 (flow a Γ x₀ w t k))
    rw [hval]
    have hb0 : bd x₀ k.val = 0 := bnd_eq_zero hk.symm
    have hlim : Tendsto (fun x => bd x k.val) (𝓝[S] x₀) (𝓝 0) := by
      rw [← hb0]; exact (hbdc k.val).continuousAt.continuousWithinAt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hsol x hx).mem_closedOrthant hx t k
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact hle x hx t le_rfl k
  · -- interior coordinate: Grönwall
    set P := Finset.univ.filter (fun j => 0 < x₀ j) with hP_def
    set Q := Finset.univ.filter (fun j => ¬ 0 < x₀ j) with hQ_def
    set M : ℝ := ∑ j : Fin n, (bd x₀ j.val + 1) with hM_def
    have hM1 : ∀ j : Fin n, bd x₀ j.val + 1 ≤ M := fun j =>
      Finset.single_le_sum (f := fun j : Fin n => bd x₀ j.val + 1)
        (fun j _ => by have := bnd_nonneg (A := growthBound a Γ) (E := effBound a) (W := W0)
                        (T := (t : ℝ)) hx₀ j.val; linarith) (Finset.mem_univ j)
    have hM0 : 0 ≤ M := Finset.sum_nonneg (fun j _ => by
      have := bnd_nonneg (A := growthBound a Γ) (E := effBound a) (W := W0)
        (T := (t : ℝ)) hx₀ j.val; linarith)
    set δ : State n → ℝ := fun x =>
      (∑ j ∈ P, |Real.log (x j) - Real.log (x₀ j)|) +
        n * lipC a * t * (∑ i ∈ Q, bd x i.val) with hδ_def
    have hδlim : Tendsto δ (𝓝[S] x₀) (𝓝 0) := by
      have h1 : Tendsto (fun x : State n => ∑ j ∈ P, |Real.log (x j) - Real.log (x₀ j)|)
          (𝓝 x₀) (𝓝 (∑ j ∈ P, |Real.log (x₀ j) - Real.log (x₀ j)|)) := by
        refine tendsto_finsetSum _ (fun j hj => ?_)
        have hj' : x₀ j ≠ 0 := ((Finset.mem_filter.1 hj).2).ne'
        have hc : ContinuousAt (fun x : State n => Real.log (x j)) x₀ :=
          (Real.continuousAt_log hj').comp (f := fun x : State n => x j)
            (continuous_apply j).continuousAt
        exact ((hc.sub continuousAt_const).abs).tendsto
      have h2 : Tendsto (fun x : State n => ∑ i ∈ Q, bd x i.val) (𝓝 x₀)
          (𝓝 (∑ i ∈ Q, bd x₀ i.val)) :=
        tendsto_finsetSum _ (fun i _ => (hbdc i.val).continuousAt.tendsto)
      have h3 : (∑ i ∈ Q, bd x₀ i.val) = 0 := Finset.sum_eq_zero (fun i hi => by
        have hi' : ¬ 0 < x₀ i := (Finset.mem_filter.1 hi).2
        exact bnd_eq_zero (le_antisymm (not_lt.1 hi') (hx₀ i)))
      have h4 := (h1.add (h2.const_mul (n * lipC a * t))).mono_left
        (nhdsWithin_le_nhds (s := S))
      simp only [sub_self, abs_zero, Finset.sum_const_zero, h3, mul_zero, add_zero] at h4
      exact h4
    have hev1 : ∀ᶠ x in 𝓝[S] x₀, ∀ j, 0 < x₀ j → 0 < x j := by
      refine Filter.eventually_all.2 (fun j => ?_)
      by_cases hj : 0 < x₀ j
      · have : ∀ᶠ x in 𝓝 x₀, 0 < x j :=
          (continuous_apply j).continuousAt.eventually (lt_mem_nhds hj)
        exact (this.mono (fun x hx _ => hx)).filter_mono nhdsWithin_le_nhds
      · exact Filter.Eventually.of_forall (fun x h => absurd h hj)
    have hev2 : ∀ᶠ x in 𝓝[S] x₀, ∀ j : Fin n, bd x j.val ≤ bd x₀ j.val + 1 := by
      refine Filter.eventually_all.2 (fun j => ?_)
      exact ((hbdc j.val).continuousAt.eventually
        (gt_mem_nhds (lt_add_one (bd x₀ j.val)))).filter_mono nhdsWithin_le_nhds |>.mono
          (fun x hx => hx.le)
    have hbound : ∀ᶠ x in 𝓝[S] x₀, |flow a Γ x w t k - flow a Γ x₀ w t k| ≤
        M * (δ x * Real.exp ((n * lipC a * M + 1) * t)) := by
      filter_upwards [self_mem_nhdsWithin, hev1, hev2] with x hx hP hb
      have := stability (a := a) (Γ := Γ) (w := w) hx hx₀ (hsol x hx) (hsol x₀ hx₀)
        (T := t) (M := M) (β := ∑ i ∈ Q, bd x i.val) hM0
        (fun s hs i => ⟨(hle x hx s hs i).trans ((hb i).trans (hM1 i)),
          (hle x₀ hx₀ s hs i).trans (by linarith [hM1 i])⟩) hP
        (fun s hs => Finset.sum_le_sum (fun i _ => hle x hx s hs i)) k hk
      simpa [hδ_def] using this
    have hlim0 : Tendsto (fun x => M * (δ x * Real.exp ((n * lipC a * M + 1) * t)))
        (𝓝[S] x₀) (𝓝 0) := by
      have := (hδlim.mul_const (Real.exp ((n * lipC a * M + 1) * t))).const_mul M
      simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall (fun x => norm_nonneg _)) ?_ hlim0
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs]
    exact hx

/- Continuity in the initial point, assuming existence of solutions from every point of the
closed orthant (this forces `w 0 = 0`). -/
theorem continuousOn_flow_of_exists (ha : a.Positive) (hw : Continuous w)
    (hex : ∀ x ∈ closedOrthant n, ∃ y, IsSolution a Γ w x y) (t : ℝ≥0) :
    ContinuousOn (fun x => flow a Γ x w t) (closedOrthant n) :=
  continuousOn_flow ha hw (noise_zero_of_exists hex) t

end Continuity


/-! ### Interface: the properties of `flow` used by the Markov, moment and occupation layers -/

section Interface

variable (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ)

/- Countable factorization of `flow · · t` through the grid points in `[0, t]`. -/
theorem hmeas : ∀ t : ℝ≥0, ∃ D : Set ℝ≥0, D.Countable ∧ D ⊆ Set.Icc 0 t ∧
    ∃ G : State n × (D → (Fin n → ℝ)) → State n, Measurable G ∧
      ∀ x w, flow a Γ x w t = G (x, fun d => w d) :=
  fun t => flow_factorization_Icc a Γ t

/- Identification of solutions (continuity of `w` is not needed). -/
theorem hid : ∀ w x y, Continuous w → x ∈ closedOrthant n → IsSolution a Γ w x y →
    ∀ t, flow a Γ x w t = y t :=
  fun _ _ _ _ hx hy t => flow_eq_of_isSolution hx hy t

/- Flow property. The hypothesis `x ∈ closedOrthant n` is necessary, see
`not_shift_without_closedOrthant`. -/
theorem hshift : ∀ w x y t₀, x ∈ closedOrthant n → IsSolution a Γ w x y →
    IsSolution a Γ (shiftPath w t₀) (y t₀) (fun u => y (t₀ + u)) :=
  fun _ _ _ t₀ hx hy => hy.shift hx t₀

/- Continuity in the initial point, for continuous noise with `w 0 = 0`. -/
theorem hcont (ha : a.Positive) : ∀ w, Continuous w → w 0 = 0 → ∀ t,
    ContinuousOn (fun x => flow a Γ x w t) (closedOrthant n) :=
  fun _ hw hw0 t => continuousOn_flow ha hw hw0 t

/- Global existence: `flow` is a solution from every point of the closed orthant, for
continuous noise with `w 0 = 0`. -/
theorem hexist (ha : a.Positive) : ∀ w, Continuous w → w 0 = 0 →
    ∀ x ∈ closedOrthant n, IsSolution a Γ w x (flow a Γ x w) :=
  fun _ hw hw0 _ hx => isSolution_flow ha hw hw0 hx

/- Pathwise uniqueness. -/
theorem hunique : ∀ w x y y', x ∈ closedOrthant n → IsSolution a Γ w x y →
    IsSolution a Γ w x y' → y = y' :=
  fun _ _ _ _ hx hy hy' => isSolution_unique hx hy hy'

/- Causality: `flow · w t` only depends on `w` on `[0, t]`. -/
theorem hcausal : ∀ x (w w' : ℝ≥0 → Fin n → ℝ) t, (∀ u ≤ t, w u = w' u) →
    flow a Γ x w t = flow a Γ x w' t :=
  fun x _ _ t h => flow_congr a Γ x t h

/- Measurability of `flow · · t` for the product σ-algebra on path space. -/
theorem hmeasurable : ∀ t : ℝ≥0,
    Measurable (fun p : State n × (ℝ≥0 → (Fin n → ℝ)) => flow a Γ p.1 p.2 t) :=
  fun t => measurable_flow a Γ t

/- The restarted solution is evaluated by `flow` with the restarted noise. -/
theorem hflow_shift : ∀ w x y t₀ u, x ∈ closedOrthant n → IsSolution a Γ w x y →
    flow a Γ (y t₀) (shiftPath w t₀) u = y (t₀ + u) :=
  fun _ _ _ t₀ u hx hy => flow_shift hx hy t₀ u

end Interface

/- Without `x ∈ closedOrthant n`, the flow property fails: a negative coordinate is only
constrained by continuity, so it can reach `0` and leave it again. -/
theorem not_shift_without_closedOrthant (a : Coefficients 1) (Γ : Matrix (Fin 1) (Fin 1) ℝ) :
    ¬ ∀ (w : ℝ≥0 → Fin 1 → ℝ) (x : State 1) (y : ℝ≥0 → State 1) (t₀ : ℝ≥0),
      IsSolution a Γ w x y → IsSolution a Γ (shiftPath w t₀) (y t₀) (fun u => y (t₀ + u)) := by
  intro h
  have hy : IsSolution a Γ 0 (fun _ => -1) (fun t _ => -1 + (t : ℝ)) := by
    refine ⟨continuous_pi (fun _ => continuous_const.add continuous_subtype_val), by simp,
      fun t k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · norm_num at hk
    · norm_num at hk
  have h2 := ((h 0 _ _ 1 hy).2.2 1 0).1 (by norm_num)
  norm_num at h2

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainFlow
end
