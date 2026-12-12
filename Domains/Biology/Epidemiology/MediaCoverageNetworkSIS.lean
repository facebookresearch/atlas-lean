/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# The heterogeneous mean-field SIS model with media coverage

On an uncorrelated network with degree distribution `p(k)`, `k = 1, …, n`, let `i_k(t) ∈ [0, 1]` be
the infected fraction of the nodes of degree `k` and
`Θ(t) = (1 / ⟨k⟩) ∑_k k p(k) i_k(t)` the probability that a random edge points to an infected node.
A media variable `M(t) ≥ 0` grows with prevalence and reduces the transmission of a node of degree
`k` by the saturating factor `P(M, k) = k M / (a + k M)`:

`i_k' = β (1 - P(M, k)) k (1 - i_k) Θ - μ i_k`, `M' = m₀ + ω N ∑_k p(k) i_k - λ M`,

with `β, μ, a, ω, λ > 0`, `N > 0` nodes and baseline coverage `m₀ ≥ 0`. The basic reproduction
number is `R₀ = (a β λ / (μ ⟨k⟩)) ∑_k k² p(k) / (a λ + k m₀)`.

The degrees are indexed by `Fin n`: the index `k` stands for the degree `k + 1`.

## Main definitions

* `MediaCoverageNetworkSIS.Params n`: the parameters, with the degree distribution `p`;
* `Params.field`: the vector field of the model on `(i, M) ∈ (Fin n → ℝ) × ℝ`;
* `Params.E₀`: the disease-free equilibrium `(0, m₀ / λ)`;
* `feasibleSet`, `Params.box`: the biologically relevant region `[0, 1]^n × [0, ∞)` and the
  box `[0, 1]^n × [m₀ / λ, (m₀ + ω N) / λ]`;
* `R0Formula`, `Params.R0`: the basic reproduction number;
* `Params.newInfectionMatrix`: the new-infection matrix at the disease-free equilibrium;
* `IsGloballyAttractingOn`, `IsUnstableOn`: attractivity of an equilibrium from a set of initial
  states, and instability for initial states in a set.

## Main results

* `Params.field_E₀`, `Params.field_zero_iff`: `E₀` is the unique disease-free equilibrium;
* `R0Formula_of_m₀_eq_zero`: for `m₀ = 0`, `R₀ = β ⟨k²⟩ / (μ ⟨k⟩)`;
* `R0Formula_lt_of_pos`, `R0Formula_strictAntiOn`: for `m₀ > 0`, `R₀ < a β λ / (μ m₀)` for every
  degree distribution, and `R₀` is strictly decreasing in `m₀`.

## References

* Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, *Impact of media coverage on epidemic spreading
  in complex networks*, Physica A 392 (2013) 5824–5835, doi:10.1016/j.physa.2013.07.067:
  Section 2 and Section 3.1.
-/

@[expose] public section

open Set Filter Topology Finset

namespace Domains.Biology.Epidemiology.MediaCoverageNetworkSIS

/-- The degree `k + 1` of the index `k : Fin n`. -/
def deg {n : ℕ} (k : Fin n) : ℝ := (k : ℕ) + 1

theorem one_le_deg {n : ℕ} (k : Fin n) : 1 ≤ deg k := by
  unfold deg
  have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  linarith

theorem deg_pos {n : ℕ} (k : Fin n) : 0 < deg k := lt_of_lt_of_le one_pos (one_le_deg k)

/-- The mean degree `⟨k⟩ = ∑ k p(k)` of a degree distribution. -/
def meanDeg {n : ℕ} (p : Fin n → ℝ) : ℝ := ∑ k, deg k * p k

/-- The second moment `⟨k²⟩ = ∑ k² p(k)` of a degree distribution. -/
def secondMoment {n : ℕ} (p : Fin n → ℝ) : ℝ := ∑ k, deg k ^ 2 * p k

/-- **The mean degree is positive** for a degree distribution. -/
theorem meanDeg_pos {n : ℕ} {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) :
    0 < meanDeg p := by
  have h : ∑ k, p k ≤ meanDeg p :=
    Finset.sum_le_sum fun k _ => by
      have := one_le_deg k
      nlinarith [hp k]
  linarith

/-- **The basic reproduction number** `R₀ = (a β λ / (μ ⟨k⟩)) ∑_k k² p(k) / (a λ + k m₀)` as a
function of the transmission rate `β`, the recovery rate `μ`, the saturation constant `a`, the
media decay rate `λ`, the baseline coverage `m₀` and the degree distribution `p`.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392 (2013) 5824–5835, Section 3.1
(doi:10.1016/j.physa.2013.07.067). -/
noncomputable def R0Formula {n : ℕ} (β μ a lam m₀ : ℝ) (p : Fin n → ℝ) : ℝ :=
  a * β * lam / (μ * meanDeg p) * ∑ k, deg k ^ 2 * p k / (a * lam + deg k * m₀)

/-- **Without baseline coverage** (`m₀ = 0`), `R₀ = β ⟨k²⟩ / (μ ⟨k⟩)`, the classical heterogeneous
mean-field SIS threshold.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392 (2013) 5824–5835, Remark 1
(doi:10.1016/j.physa.2013.07.067). -/
theorem R0Formula_of_m₀_eq_zero {n : ℕ} {β μ a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (p : Fin n → ℝ) : R0Formula β μ a lam 0 p = β * secondMoment p / (μ * meanDeg p) := by
  unfold R0Formula secondMoment
  have h : a * lam ≠ 0 := (mul_pos ha hlam).ne'
  simp only [mul_zero, add_zero]
  rw [← Finset.sum_div]
  by_cases hμ : μ * meanDeg p = 0
  · simp [hμ]
  · field_simp

/-- A term of the sum of `R₀` is dominated by `k p(k) / m₀`, strictly when `p(k) > 0`. -/
theorem term_lt {n : ℕ} {a lam m₀ : ℝ} (ha : 0 < a) (hlam : 0 < lam) (hm : 0 < m₀)
    {p : Fin n → ℝ} (k : Fin n) (hpk : 0 < p k) :
    deg k ^ 2 * p k / (a * lam + deg k * m₀) < deg k * p k / m₀ := by
  have hd := deg_pos k
  have hden : 0 < a * lam + deg k * m₀ := by positivity
  rw [div_lt_div_iff₀ hden hm]
  have : 0 < deg k * p k * (a * lam) := by positivity
  nlinarith

theorem term_le {n : ℕ} {a lam m₀ : ℝ} (ha : 0 < a) (hlam : 0 < lam) (hm : 0 < m₀)
    {p : Fin n → ℝ} (k : Fin n) (hpk : 0 ≤ p k) :
    deg k ^ 2 * p k / (a * lam + deg k * m₀) ≤ deg k * p k / m₀ := by
  rcases hpk.eq_or_lt with h | h
  · simp [← h]
  · exact (term_lt ha hlam hm k h).le

/-- **With baseline coverage** (`m₀ > 0`), `R₀ < a β λ / (μ m₀)` for every degree distribution:
the media-driven reduction of transmission restores a finite epidemic threshold, whatever the
second moment `⟨k²⟩` of the degree distribution.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392 (2013) 5824–5835, Section 3.1, Remark 1
(doi:10.1016/j.physa.2013.07.067); the source does not state this bound. -/
theorem R0Formula_lt_of_pos {n : ℕ} {β μ a lam m₀ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (ha : 0 < a)
    (hlam : 0 < lam) (hm : 0 < m₀) {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) :
    R0Formula β μ a lam m₀ p < a * β * lam / (μ * m₀) := by
  have hmean := meanDeg_pos hp hsum
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_lt_of_sum_lt
    (s := Finset.univ) (f := fun _ : Fin n => (0 : ℝ)) (g := p) (by simp [hsum])
  have hS : ∑ k, deg k ^ 2 * p k / (a * lam + deg k * m₀) < meanDeg p / m₀ := by
    unfold meanDeg
    rw [Finset.sum_div]
    exact Finset.sum_lt_sum (fun k _ => term_le ha hlam hm k (hp k)) ⟨k₀, Finset.mem_univ _,
      term_lt ha hlam hm k₀ hk₀⟩
  unfold R0Formula
  have hc : 0 < a * β * lam / (μ * meanDeg p) := by positivity
  calc a * β * lam / (μ * meanDeg p) * ∑ k, deg k ^ 2 * p k / (a * lam + deg k * m₀)
      < a * β * lam / (μ * meanDeg p) * (meanDeg p / m₀) := mul_lt_mul_of_pos_left hS hc
    _ = a * β * lam / (μ * m₀) := by field_simp

/-- **`R₀` is strictly decreasing in the baseline coverage `m₀ ≥ 0`.**

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392 (2013) 5824–5835, Section 3.1
(doi:10.1016/j.physa.2013.07.067). -/
theorem R0Formula_strictAntiOn {n : ℕ} {β μ a lam : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (ha : 0 < a)
    (hlam : 0 < lam) {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) :
    StrictAntiOn (fun m₀ => R0Formula β μ a lam m₀ p) (Ici 0) := by
  intro m₁ hm₁ m₂ hm₂ hlt
  have hmean := meanDeg_pos hp hsum
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_lt_of_sum_lt
    (s := Finset.univ) (f := fun _ : Fin n => (0 : ℝ)) (g := p) (by simp [hsum])
  have hm₁' : 0 ≤ m₁ := hm₁
  have hterm : ∀ k, 0 ≤ p k → deg k ^ 2 * p k / (a * lam + deg k * m₂) ≤
      deg k ^ 2 * p k / (a * lam + deg k * m₁) := fun k hpk => by
    have hd := deg_pos k
    have h1 : 0 < a * lam + deg k * m₁ := by positivity
    exact div_le_div_of_nonneg_left (by positivity) h1 (by nlinarith)
  have hS : ∑ k, deg k ^ 2 * p k / (a * lam + deg k * m₂) <
      ∑ k, deg k ^ 2 * p k / (a * lam + deg k * m₁) := by
    refine Finset.sum_lt_sum (fun k _ => hterm k (hp k)) ⟨k₀, Finset.mem_univ _, ?_⟩
    have hd := deg_pos k₀
    have h1 : 0 < a * lam + deg k₀ * m₁ := by positivity
    have h2 : 0 < a * lam + deg k₀ * m₂ := by nlinarith
    exact div_lt_div_of_pos_left (by positivity) h1 (by nlinarith)
  unfold R0Formula
  have hc : 0 < a * β * lam / (μ * meanDeg p) := by positivity
  exact mul_lt_mul_of_pos_left hS hc

/-- **Parameters of the model**: a degree distribution `p` on the degrees `1, …, n` (index `k`
stands for degree `k + 1`), the transmission rate `β`, the recovery rate `μ`, the media saturation
constant `a`, the media growth rate `ω`, the media decay rate `λ` (`lam`), the baseline coverage
`m₀ ≥ 0` and the number `N` of nodes.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392 (2013) 5824–5835, Section 2
(doi:10.1016/j.physa.2013.07.067). -/
structure Params (n : ℕ) where
  /-- The degree distribution: `p k` is the probability of the degree `k + 1`. -/
  p : Fin n → ℝ
  /-- The transmission rate. -/
  β : ℝ
  /-- The recovery rate. -/
  μ : ℝ
  /-- The media saturation constant. -/
  a : ℝ
  /-- The media growth rate per infected node. -/
  ω : ℝ
  /-- The media decay rate. -/
  lam : ℝ
  /-- The baseline media coverage. -/
  m₀ : ℝ
  /-- The number of nodes. -/
  N : ℝ
  p_nonneg : ∀ k, 0 ≤ p k
  sum_p : ∑ k, p k = 1
  β_pos : 0 < β
  μ_pos : 0 < μ
  a_pos : 0 < a
  ω_pos : 0 < ω
  lam_pos : 0 < lam
  m₀_nonneg : 0 ≤ m₀
  N_pos : 0 < N

namespace Params

variable {n : ℕ} (P : Params n)

/-- **The probability `Θ`** that a random edge points to an infected node:
`Θ = (1 / ⟨k⟩) ∑_k k p(k) i_k`. -/
noncomputable def Θ (i : Fin n → ℝ) : ℝ := (∑ k, deg k * P.p k * i k) / meanDeg P.p

/-- **The media factor** `P(M, k) = k M / (a + k M)` reducing the transmission of a node of
degree `k`. -/
noncomputable def mediaFactor (M : ℝ) (k : Fin n) : ℝ := deg k * M / (P.a + deg k * M)

/-- **The vector field of the model** on `(i, M)`:
`i_k' = β (1 - P(M, k)) k (1 - i_k) Θ - μ i_k` and `M' = m₀ + ω N ∑_k p(k) i_k - λ M`.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392 (2013) 5824–5835, Section 2
(doi:10.1016/j.physa.2013.07.067). -/
noncomputable def field (x : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  (fun k => P.β * (1 - P.mediaFactor x.2 k) * deg k * (1 - x.1 k) * P.Θ x.1 - P.μ * x.1 k,
    P.m₀ + P.ω * P.N * ∑ k, P.p k * x.1 k - P.lam * x.2)

/-- **The disease-free equilibrium** `E₀ = (0, …, 0, m₀ / λ)`. -/
noncomputable def E₀ : (Fin n → ℝ) × ℝ := (0, P.m₀ / P.lam)

/-- **The box** `[0, 1]^n × [m₀ / λ, (m₀ + ω N) / λ]` that attracts all solutions. -/
noncomputable def box : Set ((Fin n → ℝ) × ℝ) :=
  Icc (0 : Fin n → ℝ) 1 ×ˢ Icc (P.m₀ / P.lam) ((P.m₀ + P.ω * P.N) / P.lam)

/-- **The basic reproduction number** `R₀` of the model. -/
noncomputable def R0 : ℝ := R0Formula P.β P.μ P.a P.lam P.m₀ P.p

/-- **The new-infection matrix at the disease-free equilibrium**:
`F_{kj} = β (a k / (a + k M₀)) (j p(j) / ⟨k⟩)` with `M₀ = m₀ / λ`; the transfer matrix is `μ` times
the identity. Its next-generation matrix has rank one. -/
noncomputable def newInfectionMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j => P.β * (P.a * deg k / (P.a + deg k * (P.m₀ / P.lam))) *
    (deg j * P.p j / meanDeg P.p)

/-- At the disease-free state the vector field reduces to the media variable's equation. -/
theorem field_zero_left (M : ℝ) :
    P.field (0, M) = (0, P.m₀ - P.lam * M) := by
  ext k <;> simp [field, Θ]

/-- **`E₀` is an equilibrium.** -/
theorem field_E₀ : P.field P.E₀ = 0 := by
  have h := P.lam_pos.ne'
  rw [E₀, field_zero_left]
  refine Prod.ext rfl ?_
  change P.m₀ - P.lam * (P.m₀ / P.lam) = 0
  field_simp
  ring

/-- **`E₀` is the unique disease-free equilibrium**: with no infected node the vector field vanishes
exactly when `M = m₀ / λ`. -/
theorem field_zero_iff (M : ℝ) : P.field (0, M) = 0 ↔ (0, M) = P.E₀ := by
  have h := P.lam_pos.ne'
  rw [field_zero_left]
  constructor
  · intro hM
    have h2 : P.m₀ - P.lam * M = 0 := congrArg Prod.snd hM
    have hM' : M = P.m₀ / P.lam := by
      field_simp
      linarith
    exact Prod.ext rfl hM'
  · intro hE
    have hM' : M = P.m₀ / P.lam := congrArg Prod.snd hE
    refine Prod.ext rfl ?_
    change P.m₀ - P.lam * M = 0
    rw [hM']
    field_simp
    ring

end Params

/-- **The biologically relevant region** `[0, 1]^n × [0, ∞)` of the states `(i, M)`. -/
def feasibleSet (n : ℕ) : Set ((Fin n → ℝ) × ℝ) := Icc (0 : Fin n → ℝ) 1 ×ˢ Set.Ici 0

/-- **Attractivity from a set of initial states**: every forward solution that starts in `D`
converges to `xs`. -/
def IsGloballyAttractingOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E)
    (xs : E) (D : Set E) : Prop :=
  ∀ x : ℝ → E, MathlibExt.Analysis.ODE.IsForwardSolution f x → x 0 ∈ D →
    Tendsto x atTop (𝓝 xs)

/-- **Instability for initial states in a set**: there is `ε > 0` such that, for every `r > 0`,
some forward solution starts in `D` within distance `r` of `xs` and reaches distance `ε` from it. -/
def IsUnstableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (xs : E)
    (D : Set E) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → ∃ x : ℝ → E,
    MathlibExt.Analysis.ODE.IsForwardSolution f x ∧ x 0 ∈ D ∧ ‖x 0 - xs‖ < r ∧
      ∃ t, 0 ≤ t ∧ ε ≤ ‖x t - xs‖

end Domains.Biology.Epidemiology.MediaCoverageNetworkSIS
