/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Epidemic threshold of SIS with contact, local and global awareness

An SIS infection spreads on an uncorrelated network with degree distribution `P` over the
degrees `1, …, n`, mean degree `⟨k⟩` and recovery rate `γ = 1`. Along an edge from an
infectious node `j` to a susceptible node `i` the infection rate is `q_ij = A_i T_j` with
transmission rate `T_j = λ` and admission rate
`A_i = ψ(k_i) (1 - α k_i^inf / k_i) (1 - β ρ(t))`, where `ψ` is a positive non-increasing
function of the degree (contact awareness), `k_i^inf` the number of infected neighbours of
`i`, `α ∈ [0, 1]` the strength of local awareness, `ρ(t)` the overall prevalence and
`β ∈ [0, 1]` the strength of global awareness. With `ρ_k` the prevalence among degree-`k`
nodes and `Θ = ∑_k k P(k) ρ_k / ⟨k⟩` the probability that a random edge points to an
infected node, the heterogeneous mean-field equations are

`dρ_k/dt = -ρ_k + λ k ψ(k) (1 - ρ_k) Θ (1 - αΘ) (1 - βρ)
  - λα ψ(k) (1 - ρ_k) (1 - βρ) Θ (1 - Θ)`,

with `ρ = ∑_k P(k) ρ_k`.

With `⟨k²ψ(k)⟩ > α⟨kψ(k)⟩`, the infection-free equilibrium `ρ ≡ 0` is locally
asymptotically stable if `λ < λc` and unstable if `λ > λc`, where
`λc = ⟨k⟩ / (⟨k²ψ(k)⟩ - α⟨kψ(k)⟩)`. In particular `λc` does not depend on the global
awareness `β`, is strictly increasing in the local awareness `α` on its domain in `[0, 1]`,
and for `α = 0`, `ψ ≡ 1` reduces to the classical threshold `λc = ⟨k⟩ / ⟨k²⟩`.

The degree distribution `P`, the nonemptiness of the degree range and `λ ≥ 0` are the
source's standing assumptions; the critical case `λ = λc` is not covered, as in the source.

Sources: Q. Wu, X. Fu, M. Small, X.-J. Xu, "The impact of awareness on epidemic spreading
in networks", Chaos 22 (2012) 013101, Section II (admission rate, Eq. 2; mean-field
equations, Eq. 9) and Section III (Lemma 1, Jacobian `J₀`, threshold Eq. 11),
https://doi.org/10.1063/1.3673573.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted

open Filter Topology

/-- Mean degree `⟨k⟩ = ∑_k k P(k)` over the degrees `k = 1, …, n` (the degree class
`k : Fin n` has degree `k + 1`). -/
noncomputable def meanDegree (n : ℕ) (P : Fin n → ℝ) : ℝ :=
  ∑ k, P k * ((k.val : ℝ) + 1)

/-- Overall prevalence `ρ = ∑ k, P k * ρ k`. -/
noncomputable def prevalence (n : ℕ) (P : Fin n → ℝ) (ρ : Fin n → ℝ) : ℝ :=
  ∑ k, P k * ρ k

/-- Edge-weighted prevalence `Θ = (∑_k k P(k) ρ_k) / ⟨k⟩` over the degrees `k = 1, …, n`
(the degree class `k : Fin n` has degree `k + 1`). -/
noncomputable def edgePrevalence (n : ℕ) (P : Fin n → ℝ) (ρ : Fin n → ℝ) : ℝ :=
  (∑ k, ((k.val : ℝ) + 1) * P k * ρ k) / meanDegree n P

/-- The heterogeneous mean-field vector field (Eq. 9 of the source, with `γ = 1`):
`-ρ_k + λ k ψ(k) (1 - ρ_k) Θ (1 - αΘ) (1 - βρ)
- λα ψ(k) (1 - ρ_k) (1 - βρ) Θ (1 - Θ)`. -/
noncomputable def awarenessField (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β lam : ℝ)
    (ρ : Fin n → ℝ) : Fin n → ℝ := fun k =>
  let Θ := edgePrevalence n P ρ
  let ρbar := prevalence n P ρ
  let deg : ℝ := (k.val : ℝ) + 1
  (-ρ k) + lam * deg * ψ (k.val + 1) * (1 - ρ k) * Θ * (1 - α * Θ) * (1 - β * ρbar)
    - lam * α * ψ (k.val + 1) * (1 - ρ k) * (1 - β * ρbar) * Θ * (1 - Θ)

/-- The moment `⟨k²ψ(k)⟩ = ∑_k P(k) k² ψ(k)` over the degrees `k = 1, …, n`
(the degree class `k : Fin n` has degree `k + 1`). -/
noncomputable def degSqPsiMoment (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ k, P k * ((k.val : ℝ) + 1) ^ 2 * ψ (k.val + 1)

/-- The moment `⟨kψ(k)⟩ = ∑_k P(k) k ψ(k)` over the degrees `k = 1, …, n`
(the degree class `k : Fin n` has degree `k + 1`). -/
noncomputable def degPsiMoment (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ k, P k * ((k.val : ℝ) + 1) * ψ (k.val + 1)

/-- The epidemic threshold `λc = ⟨k⟩ / (⟨k²ψ(k)⟩ - α⟨kψ(k)⟩)` (Eq. 11 of the source). -/
noncomputable def threshold (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α : ℝ) : ℝ :=
  meanDegree n P / (degSqPsiMoment n P ψ - α * degPsiMoment n P ψ)

/-- The state space `[0, 1]ⁿ` of degree-class prevalences. -/
def stateSpace (n : ℕ) : Set (Fin n → ℝ) := {ρ | ∀ k, ρ k ∈ Set.Icc (0 : ℝ) 1}

/-- Model hypotheses: `n ≥ 1` degree classes `1, …, n`; `P` a degree distribution; `ψ` a
positive non-increasing function of the degree; awareness strengths in `[0, 1]`. -/
structure AwarenessSIS (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β : ℝ) : Prop where
  n_pos : 0 < n
  P_nonneg : ∀ k, 0 ≤ P k
  P_sum : ∑ k, P k = 1
  psi_pos : ∀ k, 0 < ψ k
  psi_antitone : Antitone ψ
  alpha_mem : α ∈ Set.Icc (0 : ℝ) 1
  beta_mem : β ∈ Set.Icc (0 : ℝ) 1

/-- Lyapunov stability of `e` for the solutions of `x' = F x` on `[0, ∞)` staying in `D`: for
every `ε > 0` there is `δ > 0` such that every such solution with `‖x(0) - e‖ < δ` has
`‖x(t) - e‖ < ε` for all `t ≥ 0`. -/
def LyapunovStable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (D : Set V) (e : V) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) →
    (∀ t, 0 ≤ t → x t ∈ D) → dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε

/-- Local asymptotic stability of `e`: Lyapunov stability, and some `δ > 0` such that every
solution of `x' = F x` on `[0, ∞)` staying in `D` with `‖x(0) - e‖ < δ` tends to `e` as
`t → ∞`. -/
def LocallyAsymptoticallyStable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (D : Set V) (e : V) : Prop :=
  LyapunovStable F D e ∧ ∃ δ > 0, ∀ x : ℝ → V,
    IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) → (∀ t, 0 ≤ t → x t ∈ D) →
    dist (x 0) e < δ → Tendsto x atTop (𝓝 e)

/-- Instability of `e`: failure of Lyapunov stability for the solutions staying in `D`. -/
def Unstable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (D : Set V) (e : V) : Prop :=
  ¬LyapunovStable F D e

private lemma positive_mass (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β : ℝ)
    (h : AwarenessSIS n P ψ α β) : ∃ k, 0 < P k := by
  have hs : 0 < ∑ k, P k := by rw [h.P_sum]; exact zero_lt_one
  obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg (fun k _ => h.P_nonneg k)).mp hs
  exact ⟨k, hk⟩

private lemma moments_pos (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β : ℝ)
    (h : AwarenessSIS n P ψ α β) :
    0 < meanDegree n P ∧ 0 < degPsiMoment n P ψ := by
  obtain ⟨k, hk⟩ := positive_mass n P ψ α β h
  have hd (i : Fin n) : 0 < (i.val : ℝ) + 1 := by positivity
  constructor
  · exact (Finset.sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (h.P_nonneg i)
      (hd i).le)).mpr ⟨k, Finset.mem_univ k, mul_pos hk (hd k)⟩
  · exact (Finset.sum_pos_iff_of_nonneg (fun i _ =>
      mul_nonneg (mul_nonneg (h.P_nonneg i) (hd i).le) (h.psi_pos _).le)).mpr
      ⟨k, Finset.mem_univ k, mul_pos (mul_pos hk (hd k)) (h.psi_pos _)⟩

private lemma prevalence_bounds (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β : ℝ)
    (h : AwarenessSIS n P ψ α β) (x : Fin n → ℝ) (hx : x ∈ stateSpace n)
    (r : ℝ) (hr : ∀ k, x k ≤ r) :
    0 ≤ prevalence n P x ∧ prevalence n P x ≤ r ∧
    0 ≤ edgePrevalence n P x ∧ edgePrevalence n P x ≤ r := by
  have hm := (moments_pos n P ψ α β h).1
  have hw (k : Fin n) : 0 ≤ ((k.val : ℝ) + 1) * P k := by
    exact mul_nonneg (by positivity) (h.P_nonneg k)
  have heq : ∑ k, ((k.val : ℝ) + 1) * P k = meanDegree n P := by
    simp only [meanDegree, mul_comm]
  refine ⟨Finset.sum_nonneg (fun k _ => mul_nonneg (h.P_nonneg k) (hx k).1), ?_,
    div_nonneg (Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (hx k).1)) hm.le, ?_⟩
  · calc prevalence n P x ≤ ∑ k, P k * r :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hr k) (h.P_nonneg k))
      _ = r := by rw [← Finset.sum_mul, h.P_sum, one_mul]
  · apply (div_le_iff₀ hm).mpr
    calc (∑ k, ((k.val : ℝ) + 1) * P k * x k) ≤
        ∑ k, ((k.val : ℝ) + 1) * P k * r :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hr k) (hw k))
      _ = r * meanDegree n P := by rw [← Finset.sum_mul, heq, mul_comm]

private lemma field_factor (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β lam : ℝ)
    (x : Fin n → ℝ) (k : Fin n) :
    awarenessField n P ψ α β lam x k = -x k +
      lam * ψ (k.val + 1) * edgePrevalence n P x * (1 - x k) *
      (1 - β * prevalence n P x) *
      (((k.val : ℝ) + 1 - α) - α * (k.val : ℝ) * edgePrevalence n P x) := by
  unfold awarenessField
  ring

private lemma field_bounds (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β lam : ℝ)
    (h : AwarenessSIS n P ψ α β) (hlam : 0 ≤ lam) (x : Fin n → ℝ)
    (hx : x ∈ stateSpace n) (k : Fin n) :
    0 ≤ awarenessField n P ψ α β lam x k + x k ∧
    awarenessField n P ψ α β lam x k ≤
      -x k + lam * ψ (k.val + 1) * ((k.val : ℝ) + 1 - α) * edgePrevalence n P x := by
  obtain ⟨hp, hp1, ht, ht1⟩ := prevalence_bounds n P ψ α β h x hx 1
    (fun i => (hx i).2)
  have hd : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
  have ha := h.alpha_mem
  have hb := h.beta_mem
  have hc : 0 ≤ (k.val : ℝ) + 1 - α := by linarith [ha.2]
  have hq0 : 0 ≤ ((k.val : ℝ) + 1 - α) - α * (k.val : ℝ) * edgePrevalence n P x := by
    have hmul := mul_le_mul_of_nonneg_left ht1 (mul_nonneg ha.1 hd)
    have had := mul_le_mul_of_nonneg_right ha.2 hd
    nlinarith
  have hq1 : ((k.val : ℝ) + 1 - α) - α * (k.val : ℝ) * edgePrevalence n P x ≤
      (k.val : ℝ) + 1 - α := sub_le_self _ (mul_nonneg (mul_nonneg ha.1 hd) ht)
  have hg0 : 0 ≤ 1 - β * prevalence n P x := by
    nlinarith [mul_le_mul_of_nonneg_left hp1 hb.1, hb.2]
  have hg1 : 1 - β * prevalence n P x ≤ 1 := by
    nlinarith [mul_nonneg hb.1 hp]
  have hbase : 0 ≤ lam * ψ (k.val + 1) * edgePrevalence n P x :=
    mul_nonneg (mul_nonneg hlam (h.psi_pos _).le) ht
  rw [field_factor]
  constructor
  · have hm := mul_nonneg (mul_nonneg (mul_nonneg hbase (sub_nonneg.mpr (hx k).2))
      hg0) hq0
    linarith
  · have hm := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self 1 (hx k).1) hbase)
        hg1 hg0 (by simpa using hbase)) hq1 hq0 (by simpa using hbase)
    nlinarith

private lemma moment_sum (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α : ℝ) :
    (∑ k, ((k.val : ℝ) + 1) * P k * ψ (k.val + 1) * ((k.val : ℝ) + 1 - α)) =
      degSqPsiMoment n P ψ - α * degPsiMoment n P ψ := by
  unfold degSqPsiMoment degPsiMoment
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma edge_field_le (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β lam : ℝ)
    (h : AwarenessSIS n P ψ α β) (hlam : 0 ≤ lam) (x : Fin n → ℝ)
    (hx : x ∈ stateSpace n) :
    edgePrevalence n P (awarenessField n P ψ α β lam x) ≤
      (-1 + lam * (degSqPsiMoment n P ψ - α * degPsiMoment n P ψ) /
        meanDegree n P) * edgePrevalence n P x := by
  have hm := (moments_pos n P ψ α β h).1
  have hw (k : Fin n) : 0 ≤ ((k.val : ℝ) + 1) * P k :=
    mul_nonneg (by positivity) (h.P_nonneg k)
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (field_bounds n P ψ α β lam h hlam x hx k).2
      (hw k))
  have he : (∑ k, ((k.val : ℝ) + 1) * P k *
      (-x k + lam * ψ (k.val + 1) * ((k.val : ℝ) + 1 - α) * edgePrevalence n P x)) =
      -(∑ k, ((k.val : ℝ) + 1) * P k * x k) +
      lam * (degSqPsiMoment n P ψ - α * degPsiMoment n P ψ) * edgePrevalence n P x := by
    rw [← moment_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he] at hs
  unfold edgePrevalence
  calc (∑ k, ((k.val : ℝ) + 1) * P k * awarenessField n P ψ α β lam x k) /
      meanDegree n P ≤
        (-(∑ k, ((k.val : ℝ) + 1) * P k * x k) +
        lam * (degSqPsiMoment n P ψ - α * degPsiMoment n P ψ) *
          ((∑ k, ((k.val : ℝ) + 1) * P k * x k) / meanDegree n P)) / meanDegree n P :=
        div_le_div_of_nonneg_right hs hm.le
    _ = _ := by ring

private lemma edge_deriv (n : ℕ) (P : Fin n → ℝ) (F : (Fin n → ℝ) → Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (hx : IsIntegralCurveOn x (fun _ => F) (Set.Ici 0))
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => edgePrevalence n P (x s))
      (edgePrevalence n P (F (x t))) (Set.Ici 0) t := by
  unfold edgePrevalence
  apply HasDerivWithinAt.div_const
  apply HasDerivWithinAt.fun_sum
  intro k _
  exact (hasDerivWithinAt_pi.mp (hx t ht) k).const_mul _

private noncomputable def weightedPrevalence (n : ℕ) (P : Fin n → ℝ) (η : ℝ)
    (x : Fin n → ℝ) : ℝ := edgePrevalence n P x + η * ∑ k, x k

private lemma weighted_bounds (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β η : ℝ)
    (h : AwarenessSIS n P ψ α β) (hη : 0 ≤ η) (x : Fin n → ℝ)
    (hx : x ∈ stateSpace n) :
    η * ‖x‖ ≤ weightedPrevalence n P η x ∧
    weightedPrevalence n P η x ≤ (1 + η * n) * ‖x‖ := by
  have hk (k : Fin n) : x k ≤ ‖x‖ :=
    (le_abs_self _).trans (norm_le_pi_norm x k)
  obtain ⟨_, _, ht, htn⟩ := prevalence_bounds n P ψ α β h x hx ‖x‖ hk
  have hs0 : 0 ≤ ∑ k, x k := Finset.sum_nonneg (fun k _ => (hx k).1)
  have hs1 : ‖x‖ ≤ ∑ k, x k := by
    apply (pi_norm_le_iff_of_nonneg hs0).mpr
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (hx k).1]
    exact Finset.single_le_sum (fun i _ => (hx i).1) (Finset.mem_univ k)
  have hs2 : (∑ k, x k) ≤ n * ‖x‖ := by
    calc (∑ k, x k) ≤ ∑ _ : Fin n, ‖x‖ := Finset.sum_le_sum (fun k _ => hk k)
      _ = n * ‖x‖ := by simp
  unfold weightedPrevalence
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hs1 hη]
  · nlinarith [mul_le_mul_of_nonneg_left hs2 hη]

private lemma weighted_deriv (n : ℕ) (P : Fin n → ℝ) (η : ℝ)
    (F : (Fin n → ℝ) → Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (hx : IsIntegralCurveOn x (fun _ => F) (Set.Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => weightedPrevalence n P η (x s))
      (weightedPrevalence n P η (F (x t))) (Set.Ici 0) t := by
  exact (edge_deriv n P F x hx t ht).add
    ((HasDerivWithinAt.fun_sum (fun k _ => hasDerivWithinAt_pi.mp (hx t ht) k)).const_mul η)

private lemma decay_estimate (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β lam : ℝ)
    (h : AwarenessSIS n P ψ α β) (hlam : 0 ≤ lam)
    (hpos : α * degPsiMoment n P ψ < degSqPsiMoment n P ψ)
    (hlt : lam < threshold n P ψ α) :
    ∃ C > 0, ∃ c > 0, ∀ x : ℝ → Fin n → ℝ,
      IsIntegralCurveOn x (fun _ => awarenessField n P ψ α β lam) (Set.Ici 0) →
      (∀ t, 0 ≤ t → x t ∈ stateSpace n) → ∀ t, 0 ≤ t →
      ‖x t‖ ≤ C * Real.exp (-c * t) * ‖x 0‖ := by
  have hm := (moments_pos n P ψ α β h).1
  let r := 1 - lam * (degSqPsiMoment n P ψ - α * degPsiMoment n P ψ) / meanDegree n P
  have hr : 0 < r := by
    have ht := (lt_div_iff₀ (sub_pos.mpr hpos)).mp hlt
    have ht' : lam * (degSqPsiMoment n P ψ - α * degPsiMoment n P ψ) /
        meanDegree n P < 1 := (div_lt_one hm).mpr ht
    exact sub_pos.mpr ht'
  let c := min (r / 2) (1 / 2)
  have hc : 0 < c := lt_min (half_pos hr) (by norm_num)
  have hcr : 2 * c ≤ r := by have := min_le_left (r / 2) (1 / 2 : ℝ); dsimp [c]; linarith
  have hc1 : c ≤ 1 := (min_le_right (r / 2) (1 / 2 : ℝ)).trans (by norm_num)
  let A := ∑ k : Fin n, lam * ψ (k.val + 1) * ((k.val : ℝ) + 1 - α)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun k _ =>
    mul_nonneg (mul_nonneg hlam (h.psi_pos _).le) (by
      have hd : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
      linarith [h.alpha_mem.2]))
  let η := c / (A + 1)
  have hη : 0 < η := div_pos hc (by linarith)
  have hηA : η * A ≤ c := by
    have he : η * (A + 1) = c := div_mul_cancel₀ _ (by linarith)
    nlinarith
  let C := (1 + η * n) / η
  have hC : 0 < C := div_pos (by positivity) hη
  refine ⟨C, hC, c, hc, fun x hx hxbox t ht => ?_⟩
  have hd : ∀ s, 0 ≤ s → weightedPrevalence n P η (awarenessField n P ψ α β lam (x s)) ≤
      -c * weightedPrevalence n P η (x s) := by
    intro s hs
    have hθ := (prevalence_bounds n P ψ α β h (x s) (hxbox s hs) 1
      (fun k => (hxbox s hs k).2)).2.2.1
    have hsum0 : 0 ≤ ∑ k, x s k := Finset.sum_nonneg (fun k _ => (hxbox s hs k).1)
    have hθ' := edge_field_le n P ψ α β lam h hlam (x s) (hxbox s hs)
    have hsum : (∑ k, awarenessField n P ψ α β lam (x s) k) ≤
        -(∑ k, x s k) + A * edgePrevalence n P (x s) := by
      calc (∑ k, awarenessField n P ψ α β lam (x s) k) ≤
          ∑ k, (-x s k + lam * ψ (k.val + 1) * ((k.val : ℝ) + 1 - α) *
            edgePrevalence n P (x s)) :=
              Finset.sum_le_sum (fun k _ => (field_bounds n P ψ α β lam h hlam
                (x s) (hxbox s hs) k).2)
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
    change edgePrevalence n P (awarenessField n P ψ α β lam (x s)) +
      η * ∑ k, awarenessField n P ψ α β lam (x s) k ≤
        -c * (edgePrevalence n P (x s) + η * ∑ k, x s k)
    have hsum' := mul_le_mul_of_nonneg_left hsum hη.le
    have hθr : edgePrevalence n P (awarenessField n P ψ α β lam (x s)) ≤
        -r * edgePrevalence n P (x s) := by
      convert hθ' using 1; dsimp [r]; ring
    have hθc := mul_le_mul_of_nonneg_right hηA hθ
    have hθcr := mul_le_mul_of_nonneg_right hcr hθ
    have hsc := mul_nonneg (sub_nonneg.mpr hc1) (mul_nonneg hη.le hsum0)
    nlinarith
  have hdec := le_exp_mul_of_hasDerivWithinAt_Ici
    (fun s hs => weighted_deriv n P η _ x hx s hs) hd ht
  have hlo := (weighted_bounds n P ψ α β η h hη.le (x t) (hxbox t ht)).1
  have hup := (weighted_bounds n P ψ α β η h hη.le (x 0) (hxbox 0 le_rfl)).2
  have hbound := hdec.trans (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le)
  have hmul : ‖x t‖ * η ≤ Real.exp (-c * t) * ((1 + η * n) * ‖x 0‖) := by
    nlinarith
  have heq : Real.exp (-c * t) * ((1 + η * n) * ‖x 0‖) =
      (C * Real.exp (-c * t) * ‖x 0‖) * η := by
    dsimp [C]
    field_simp [hη.ne']
  exact le_of_mul_le_mul_right (hmul.trans_eq heq) hη

private lemma stable_below (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β lam : ℝ)
    (h : AwarenessSIS n P ψ α β) (hlam : 0 ≤ lam)
    (hpos : α * degPsiMoment n P ψ < degSqPsiMoment n P ψ)
    (hlt : lam < threshold n P ψ α) :
    LocallyAsymptoticallyStable (awarenessField n P ψ α β lam) (stateSpace n) 0 := by
  obtain ⟨C, hC, c, hc, hb⟩ := decay_estimate n P ψ α β lam h hlam hpos hlt
  constructor
  · intro ε hε
    refine ⟨ε / C, div_pos hε hC, fun x hx hxbox hx0 t ht => ?_⟩
    rw [dist_zero_right] at hx0 ⊢
    have he : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hm : C * Real.exp (-c * t) * ‖x 0‖ ≤ C * ‖x 0‖ :=
      mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left he hC.le) (norm_nonneg (x 0))
    exact ((hb x hx hxbox t ht).trans hm).trans_lt (by nlinarith [(lt_div_iff₀ hC).mp hx0])
  · refine ⟨1, zero_lt_one, fun x hx hxbox _ => ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have he : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) := by
      have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hc)
      exact he.congr (fun t => by simp only [Function.comp_apply, id_eq, neg_mul])
    have hlim : Tendsto (fun t => C * Real.exp (-c * t) * ‖x 0‖) atTop (𝓝 0) := by
      simpa using (he.const_mul C).mul_const ‖x 0‖
    apply squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg (x t))) _ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hb x hx hxbox t ht

private lemma field_lower (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β lam : ℝ)
    (h : AwarenessSIS n P ψ α β) (hlam : 0 ≤ lam) (x : Fin n → ℝ)
    (hx : x ∈ stateSpace n) (ε : ℝ) (hε : ε ≤ 1) (hxε : ∀ k, x k ≤ ε)
    (k : Fin n) :
    -x k + lam * ψ (k.val + 1) * ((k.val : ℝ) + 1 - α) * (1 - ε) ^ 3 *
      edgePrevalence n P x ≤ awarenessField n P ψ α β lam x k := by
  obtain ⟨hp, hpε, ht, htε⟩ := prevalence_bounds n P ψ α β h x hx ε hxε
  have hd : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
  have hc : 0 ≤ (k.val : ℝ) + 1 - α := by linarith [h.alpha_mem.2]
  have hv : 0 ≤ 1 - ε := sub_nonneg.mpr hε
  have hg : 1 - ε ≤ 1 - β * prevalence n P x := by
    have hb := mul_le_mul_of_nonneg_right h.beta_mem.2 hp
    nlinarith
  have hq : ((k.val : ℝ) + 1 - α) * (1 - ε) ≤
      ((k.val : ℝ) + 1 - α) - α * (k.val : ℝ) * edgePrevalence n P x := by
    have h1 := mul_nonneg hc (sub_nonneg.mpr htε)
    have h2 := mul_nonneg (mul_nonneg (show 0 ≤ (k.val : ℝ) + 1 by positivity)
      (sub_nonneg.mpr h.alpha_mem.2)) ht
    nlinarith
  have hab : (1 - ε) * (1 - ε) ≤ (1 - x k) * (1 - β * prevalence n P x) :=
    mul_le_mul (sub_le_sub_left (hxε k) 1) hg hv (sub_nonneg.mpr (hx k).2)
  have habq := mul_le_mul hab hq (mul_nonneg hc hv)
    (mul_nonneg (sub_nonneg.mpr (hx k).2) (hv.trans hg))
  have hbase : 0 ≤ lam * ψ (k.val + 1) * edgePrevalence n P x :=
    mul_nonneg (mul_nonneg hlam (h.psi_pos _).le) ht
  have hmul := mul_le_mul_of_nonneg_left habq hbase
  rw [field_factor]
  nlinarith

private lemma edge_field_ge (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β lam : ℝ)
    (h : AwarenessSIS n P ψ α β) (hlam : 0 ≤ lam) (x : Fin n → ℝ)
    (hx : x ∈ stateSpace n) (ε : ℝ) (hε : ε ≤ 1) (hxε : ∀ k, x k ≤ ε) :
    (-1 + lam * (degSqPsiMoment n P ψ - α * degPsiMoment n P ψ) /
      meanDegree n P * (1 - ε) ^ 3) * edgePrevalence n P x ≤
      edgePrevalence n P (awarenessField n P ψ α β lam x) := by
  have hm := (moments_pos n P ψ α β h).1
  have hw (k : Fin n) : 0 ≤ ((k.val : ℝ) + 1) * P k :=
    mul_nonneg (by positivity) (h.P_nonneg k)
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (field_lower n P ψ α β lam h hlam x hx ε hε hxε k) (hw k))
  have he : (∑ k, ((k.val : ℝ) + 1) * P k *
      (-x k + lam * ψ (k.val + 1) * ((k.val : ℝ) + 1 - α) * (1 - ε) ^ 3 *
        edgePrevalence n P x)) = -(∑ k, ((k.val : ℝ) + 1) * P k * x k) +
      lam * (degSqPsiMoment n P ψ - α * degPsiMoment n P ψ) * (1 - ε) ^ 3 *
        edgePrevalence n P x := by
    rw [← moment_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he] at hs
  have hs' := div_le_div_of_nonneg_right hs hm.le
  unfold edgePrevalence at hs' ⊢
  convert hs' using 1; ring

private lemma forward_solution (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β lam : ℝ)
    (h : AwarenessSIS n P ψ α β) (hlam : 0 ≤ lam) (y : Fin n → ℝ)
    (hy : y ∈ stateSpace n) :
    ∃ x : ℝ → Fin n → ℝ, x 0 = y ∧
      IsIntegralCurveOn x (fun _ => awarenessField n P ψ α β lam) (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → x t ∈ stateSpace n := by
  have hc : ContDiff ℝ 1 (awarenessField n P ψ α β lam) := by
    unfold awarenessField edgePrevalence prevalence
    fun_prop
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Set.Icc (0 : Fin n → ℝ) 1)) hc.locallyLipschitz.locallyLipschitzOn
  have hin : ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, ∀ k,
      (x k = 0 → 0 ≤ awarenessField n P ψ α β lam x k) ∧
      (x k = 1 → awarenessField n P ψ α β lam x k ≤ 0) := by
    intro x hx k
    have hx' : x ∈ stateSpace n := fun i => ⟨hx.1 i, hx.2 i⟩
    constructor
    · intro hk
      simpa [hk] using (field_bounds n P ψ α β lam h hlam x hx' k).1
    · intro hk
      rw [field_factor, hk]
      norm_num
  obtain ⟨x, hx0, hxbox, hxd⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    (F := awarenessField n P ψ α β lam) (lo := 0) (hi := 1)
    (fun _ => zero_le_one) hK hin 0
    (show y ∈ Set.Icc (0 : Fin n → ℝ) 1 from ⟨fun k => (hy k).1, fun k => (hy k).2⟩)
  exact ⟨x, hx0, fun t ht => (hxd t ht).hasDerivWithinAt,
    fun t ht k => ⟨(hxbox t ht).1 k, (hxbox t ht).2 k⟩⟩

private lemma unstable_above (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β lam : ℝ)
    (h : AwarenessSIS n P ψ α β) (hlam : 0 ≤ lam)
    (hpos : α * degPsiMoment n P ψ < degSqPsiMoment n P ψ)
    (hlt : threshold n P ψ α < lam) :
    Unstable (awarenessField n P ψ α β lam) (stateSpace n) 0 := by
  have hm := (moments_pos n P ψ α β h).1
  let R := lam * (degSqPsiMoment n P ψ - α * degPsiMoment n P ψ) / meanDegree n P
  have hR : 1 < R := by
    have ht := (div_lt_iff₀ (sub_pos.mpr hpos)).mp hlt
    exact (one_lt_div hm).mpr (by nlinarith)
  have hcont : Continuous (fun ε : ℝ => R * (1 - ε) ^ 3) := by fun_prop
  have hneigh : ∀ᶠ ε in 𝓝 (0 : ℝ), 1 < R * (1 - ε) ^ 3 :=
    hcont.continuousAt (Ioi_mem_nhds (by simpa using hR))
  obtain ⟨d, hd, hdb⟩ := Metric.eventually_nhds_iff.mp hneigh
  let ε := min (d / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hd) (by norm_num)
  have hε1 : ε ≤ 1 := (min_le_right (d / 2) (1 / 2 : ℝ)).trans (by norm_num)
  have hεd : ε < d := (min_le_left (d / 2) (1 / 2 : ℝ)).trans_lt (by linarith)
  have hc : 0 < -1 + R * (1 - ε) ^ 3 := by
    have := hdb (show dist ε 0 < d by simpa [Real.dist_eq, abs_of_pos hε] using hεd)
    linarith
  intro hstable
  obtain ⟨δ, hδ, hδbound⟩ := hstable ε hε
  let a := min (δ / 2) (1 / 2)
  have ha : 0 < a := lt_min (half_pos hδ) (by norm_num)
  have ha1 : a ≤ 1 := (min_le_right (δ / 2) (1 / 2 : ℝ)).trans (by norm_num)
  have haδ : a < δ := (min_le_left (δ / 2) (1 / 2 : ℝ)).trans_lt (by linarith)
  obtain ⟨x, hx0, hx, hxbox⟩ := forward_solution n P ψ α β lam h hlam (fun _ => a)
    (fun _ => ⟨ha.le, ha1⟩)
  have hxδ : dist (x 0) 0 < δ := by
    rw [hx0, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg ha.le).mpr (fun _ => by simp [abs_of_pos ha]) |>.trans_lt haδ
  have hxε : ∀ t, 0 ≤ t → ∀ k, x t k ≤ ε := by
    intro t ht k
    have hn : ‖x t‖ < ε := by simpa using hδbound x hx hxbox hxδ t ht
    exact ((le_abs_self _).trans (norm_le_pi_norm (x t) k)).trans hn.le
  have hθ0 : edgePrevalence n P (x 0) = a := by
    rw [hx0]
    unfold edgePrevalence
    rw [← Finset.sum_mul]
    have he : ∑ k, ((k.val : ℝ) + 1) * P k = meanDegree n P := by
      simp only [meanDegree, mul_comm]
    rw [he, mul_div_cancel_left₀ a hm.ne']
  have hbound : ∀ t, 0 ≤ t → Real.exp ((-1 + R * (1 - ε) ^ 3) * t) * a ≤ 1 := by
    intro t ht
    have hdec := le_exp_mul_of_hasDerivWithinAt_Ici
      (a := -(-1 + R * (1 - ε) ^ 3))
      (u := fun s => -edgePrevalence n P (x s))
      (u' := fun s => -edgePrevalence n P (awarenessField n P ψ α β lam (x s)))
      (fun s hs => (edge_deriv n P _ x hx s hs).neg)
      (fun s hs => by
        have hf := edge_field_ge n P ψ α β lam h hlam (x s) (hxbox s hs) ε hε1 (hxε s hs)
        change (-1 + R * (1 - ε) ^ 3) * edgePrevalence n P (x s) ≤ _ at hf
        nlinarith) ht
    rw [hθ0] at hdec
    have hθ1 := (prevalence_bounds n P ψ α β h (x t) (hxbox t ht) 1
      (fun k => (hxbox t ht k).2)).2.2.2
    simp only [neg_neg, mul_neg] at hdec
    linarith
  have hlim : Tendsto (fun t : ℝ => Real.exp ((-1 + R * (1 - ε) ^ 3) * t) * a)
      atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).atTop_mul_const ha
  obtain ⟨t, ht, ht2⟩ := (eventually_ge_atTop (0 : ℝ)).and (hlim (eventually_gt_atTop 1)) |>.exists
  exact (not_lt_of_ge (hbound t ht)) ht2

/-- **Epidemic threshold of SIS with contact, local and global awareness.** Theorem of Wu,
Fu, Small and Xu (2012), threshold Eq. 11: with `⟨k²ψ(k)⟩ > α⟨kψ(k)⟩` (`hpos`) and
`0 ≤ λ` (`hlam`), `ρ ≡ 0` is an equilibrium of the mean-field equations (Eq. 9); it is
locally asymptotically stable in `[0, 1]ⁿ` if `λ < λc` and unstable if `λ > λc`; `λc`
is strictly increasing in `α` on its domain in `[0, 1]`; for `α = 0`, `ψ ≡ 1` it is the
classical threshold `⟨k⟩ / ⟨k²⟩`. Stability and instability concern the solutions that stay
in `[0, 1]ⁿ`.

Source: Wu, Fu, Small and Xu (2012), Sections II–III. -/
public theorem epidemic_threshold (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ)
    (α β lam : ℝ) (hmodel : AwarenessSIS n P ψ α β) (hlam : 0 ≤ lam)
    (hpos : α * degPsiMoment n P ψ < degSqPsiMoment n P ψ) :
    awarenessField n P ψ α β lam 0 = 0 ∧
    (lam < threshold n P ψ α →
      LocallyAsymptoticallyStable (awarenessField n P ψ α β lam) (stateSpace n) 0) ∧
    (threshold n P ψ α < lam →
      Unstable (awarenessField n P ψ α β lam) (stateSpace n) 0) ∧
    StrictMonoOn (threshold n P ψ)
      {α | α ∈ Set.Icc (0 : ℝ) 1 ∧ α * degPsiMoment n P ψ < degSqPsiMoment n P ψ} ∧
    threshold n P (fun _ => 1) 0
      = meanDegree n P / (∑ k, P k * ((k.val : ℝ) + 1) ^ 2)
    := by
  have hm := (moments_pos n P ψ α β hmodel).1
  have hB := (moments_pos n P ψ α β hmodel).2
  refine ⟨?_, stable_below n P ψ α β lam hmodel hlam hpos,
    unstable_above n P ψ α β lam hmodel hlam hpos, ?_, ?_⟩
  · funext k
    simp [awarenessField, edgePrevalence, prevalence]
  · intro a ha b hb hab
    exact div_lt_div_of_pos_left hm (sub_pos.mpr hb.2)
      (sub_lt_sub_left (mul_lt_mul_of_pos_right hab hB) _)
  · simp [threshold, degSqPsiMoment]

end WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted
