/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.LinearRecurrence

/-!
# Equilibrium correlations in the one-dimensional stepping-stone model

In the one-dimensional stepping-stone model of Kimura and Weiss, colonies sit at the integers.
In each generation a colony exchanges a proportion $m_1 / 2$ of its individuals with each of its
two neighbors, and a proportion $m_\infty$ with a random sample from the whole population. For
$m_1 > 0$ and $m_\infty > 0$ with $m_1 + m_\infty \le 1$, let $\alpha = 1 - m_1 - m_\infty$
and $\beta = m_1 / 2$, let $R_1 = \sqrt{(1 + \alpha)^2 - (2 \beta)^2}$ and
$R_2 = \sqrt{(1 - \alpha)^2 - (2 \beta)^2}$, and let
$\lambda_2 = ((1 - \alpha) - R_2) / (2 \beta)$ and
$\lambda_4 = -((1 + \alpha) - R_1) / (2 \beta)$.

`stepping_stone_equilibrium` states that $0 < \lambda_2 < 1$ and $-1 < \lambda_4 < 0$. A real
sequence $(r_k)_{k \ge 0}$, standing for the correlation of the gene frequencies of two colonies
$k$ steps apart, with $r_0 = 1$ and $r_k \to 0$ as $k \to \infty$, that satisfies the interior
equilibrium equation
$(\alpha^2 + 2 \beta^2 - 1) r_k + 2 \alpha \beta (r_{k+1} + r_{k-1}) +
\beta^2 (r_{k+2} + r_{k-2}) = 0$ for every $k \ge 2$ and the boundary equation
$(\alpha^2 + 2 \beta^2 - 1) r_1 + 2 \alpha \beta (r_2 + 1) + \beta^2 (r_3 + r_1) = 0$
is $r_k = C_2 \lambda_2^k + C_4 \lambda_4^k$ for every $k$, where
$C_2 = R_1 / (R_1 + R_2)$ and $C_4 = R_2 / (R_1 + R_2)$. For such a sequence, an effective
colony size $N_e > 0$, a mean allele frequency $\bar p \in [0, 1]$ and a variance $V_p$ of the
gene frequency among colonies with
$V_p (1 - \alpha^2 - 4 \alpha \beta r_1 - 2 \beta^2 (1 + r_2) + 1 / (2 N_e)) =
\bar p (1 - \bar p) / (2 N_e)$, the variance is $V_p = \bar p (1 - \bar p) / (1 + 2 N_e C_0)$,
where $C_0 = 2 R_1 R_2 / (R_1 + R_2)$.

`equilibrium_correlations_and_variance` states the same for every real $\bar p$, since the
variance step does not use $\bar p \in [0, 1]$, and `stepping_stone_equilibrium` is proved from
it.

## Implementation notes

The interior equation is a linear recurrence of order four. Its characteristic polynomial is
$(\beta x^2 - (1 - \alpha) x + \beta)(\beta x^2 + (1 + \alpha) x + \beta) / \beta^2$, with the
four distinct roots $\lambda_2$, $\lambda_4$, $1 / \lambda_2 > 1$ and $1 / \lambda_4 < -1$, so
MathlibExt's `LinearRecurrence.exists_unique_eq_sum_pow_of_injective` writes the sequence as a
combination of their powers. Since the sequence tends to $0$, the coefficients of the two growing
powers vanish, and $r_0 = 1$ and the boundary equation give $C_2$ and $C_4$.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.SteppingStoneEquilibrium

open scoped Topology

section Helpers

open Filter

-- A real multiple of the powers of `q`, for `1 < |q|`, tends to zero only when it is zero.
private lemma eq_zero_of_tendsto_mul_pow {x q : ℝ} (hq : 1 < |q|)
    (h : Tendsto (fun n : ℕ => x * q ^ n) atTop (𝓝 0)) : x = 0 := by
  by_contra hx
  have h' : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) := by
    have := h.const_mul x⁻¹
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    field_simp
  have := (tendsto_pow_atTop_nhds_zero_iff).1 h'
  linarith

-- A sequence that tends to zero and solves the stepping-stone recurrence at every `k ≥ 2` is a
-- combination of the powers of the two characteristic roots in `(-1, 1)`.
private lemma decaying_solution {α β l₂ l₄ m₂ m₄ : ℝ} (hβ : 0 < β)
    (hl₂ : 0 < l₂ ∧ l₂ < 1) (hl₄ : -1 < l₄ ∧ l₄ < 0) (hm₂ : 1 < m₂) (hm₄ : m₄ < -1)
    (q₂ : β * l₂ ^ 2 - (1 - α) * l₂ + β = 0) (q₂' : β * m₂ ^ 2 - (1 - α) * m₂ + β = 0)
    (q₄ : β * l₄ ^ 2 + (1 + α) * l₄ + β = 0) (q₄' : β * m₄ ^ 2 + (1 + α) * m₄ + β = 0)
    (r : ℕ → ℝ) (hr_lim : Tendsto r atTop (𝓝 0))
    (hr_rec : ∀ k : ℕ, 2 ≤ k →
      (α ^ 2 + 2 * β ^ 2 - 1) * r k + 2 * α * β * (r (k + 1) + r (k - 1)) +
        β ^ 2 * (r (k + 2) + r (k - 2)) = 0) :
    ∃ a b : ℝ, ∀ n, r n = a * l₂ ^ n + b * l₄ ^ n := by
  have hβne : β ≠ 0 := hβ.ne'
  have quartic : ∀ x : ℝ, (β * x ^ 2 - (1 - α) * x + β = 0 ∨ β * x ^ 2 + (1 + α) * x + β = 0) →
      β ^ 2 * x ^ 4 + 2 * α * β * x ^ 3 + (α ^ 2 + 2 * β ^ 2 - 1) * x ^ 2 + 2 * α * β * x +
        β ^ 2 = 0 := by
    intro x hx
    have hfac : β ^ 2 * x ^ 4 + 2 * α * β * x ^ 3 + (α ^ 2 + 2 * β ^ 2 - 1) * x ^ 2 +
        2 * α * β * x + β ^ 2 =
        (β * x ^ 2 - (1 - α) * x + β) * (β * x ^ 2 + (1 + α) * x + β) := by ring
    rw [hfac]
    rcases hx with h | h <;> simp [h]
  let E : LinearRecurrence ℝ :=
    ⟨4, ![-1, -(2 * α * β) / β ^ 2, -(α ^ 2 + 2 * β ^ 2 - 1) / β ^ 2, -(2 * α * β) / β ^ 2]⟩
  let roots : Fin E.order → ℝ := ![l₂, l₄, m₂, m₄]
  have hinj : Function.Injective roots := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (exfalso; simp [roots] at hij; linarith)
  have hroots : ∀ i, E.charPoly.IsRoot (roots i) := by
    have key : ∀ x : ℝ, (β * x ^ 2 - (1 - α) * x + β = 0 ∨ β * x ^ 2 + (1 + α) * x + β = 0) →
        E.charPoly.IsRoot x := by
      intro x hx
      have h4 := quartic x hx
      simp [LinearRecurrence.charPoly, Polynomial.IsRoot, E, Fin.sum_univ_four]
      field_simp
      linear_combination h4
    intro i
    fin_cases i
    · exact key _ (Or.inl q₂)
    · exact key _ (Or.inr q₄)
    · exact key _ (Or.inl q₂')
    · exact key _ (Or.inr q₄')
  have hsol : E.IsSolution r := by
    intro n
    have h := hr_rec (n + 2) (by omega)
    rw [show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega,
      show n + 2 + 1 = n + 3 by omega, show n + 2 + 2 = n + 4 by omega] at h
    simp [E, Fin.sum_univ_four]
    field_simp
    linear_combination h
  obtain ⟨c, hc, -⟩ := E.exists_unique_eq_sum_pow_of_injective hinj hroots hsol
  have hform (n : ℕ) : r n = c 0 * l₂ ^ n + c 1 * l₄ ^ n + c 2 * m₂ ^ n + c 3 * m₄ ^ n := by
    have := hc n
    simp only [E, roots, Fin.sum_univ_four] at this
    simpa [add_assoc] using this
  have hpow₂ : Tendsto (fun n : ℕ => l₂ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_lt]; constructor <;> linarith)
  have hpow₄ : Tendsto (fun n : ℕ => l₄ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_lt]; constructor <;> linarith)
  -- The part of `r` along the growing roots tends to zero.
  have hg_lim : Tendsto (fun n : ℕ => c 2 * m₂ ^ n + c 3 * m₄ ^ n) atTop (𝓝 0) := by
    have := (hr_lim.sub (hpow₂.const_mul (c 0))).sub (hpow₄.const_mul (c 1))
    simp only [mul_zero, sub_zero] at this
    refine this.congr fun n => ?_
    rw [hform n]; ring
  have hc2' : c 2 * (m₂ - m₄) = 0 := by
    apply eq_zero_of_tendsto_mul_pow (q := m₂) (by rw [abs_of_pos (by linarith)]; exact hm₂)
    have := (hg_lim.comp (tendsto_add_atTop_nat 1)).sub (hg_lim.const_mul m₄)
    simp only [mul_zero, sub_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]; ring
  have hc2 : c 2 = 0 := by
    rcases mul_eq_zero.1 hc2' with h | h
    · exact h
    · exfalso; linarith
  have hc3 : c 3 = 0 := by
    apply eq_zero_of_tendsto_mul_pow (q := m₄) (by rw [abs_of_neg (by linarith)]; linarith)
    refine hg_lim.congr fun n => ?_
    rw [hc2]; ring
  exact ⟨c 0, c 1, fun n => by rw [hform n, hc2, hc3]; ring⟩

end Helpers

/-- **Equilibrium correlations and variance of the stepping-stone model for any real mean.**
Let the nearest-neighbor and long-range migration rates $m_1 > 0$ and $m_\infty > 0$ satisfy
$m_1 + m_\infty \le 1$, and put $\alpha = 1 - m_1 - m_\infty$, $\beta = m_1 / 2$,
$R_1 = \sqrt{(1 + \alpha)^2 - (2 \beta)^2}$, $R_2 = \sqrt{(1 - \alpha)^2 - (2 \beta)^2}$,
$\lambda_2 = ((1 - \alpha) - R_2) / (2 \beta)$ and $\lambda_4 = -((1 + \alpha) - R_1) / (2 \beta)$.
Then $0 < \lambda_2 < 1$ and $-1 < \lambda_4 < 0$. A real correlation sequence $(r_k)_{k \ge 0}$
with $r_0 = 1$ and $r_k \to 0$ as $k \to \infty$ that satisfies the interior equilibrium equation
$(\alpha^2 + 2 \beta^2 - 1) r_k + 2 \alpha \beta (r_{k+1} + r_{k-1}) +
\beta^2 (r_{k+2} + r_{k-2}) = 0$ for every $k \ge 2$ and the boundary equation
$(\alpha^2 + 2 \beta^2 - 1) r_1 + 2 \alpha \beta (r_2 + 1) + \beta^2 (r_3 + r_1) = 0$ is
$r_k = C_2 \lambda_2^k + C_4 \lambda_4^k$ for every $k$, with $C_2 = R_1 / (R_1 + R_2)$ and
$C_4 = R_2 / (R_1 + R_2)$. For such a sequence, an effective population size $N_e > 0$, a mean
allele frequency $\bar p$, here any real number, and a variance $V_p$ that satisfy the variance
equation $V_p (1 - \alpha^2 - 4 \alpha \beta r_1 - 2 \beta^2 (1 + r_2) + 1 / (2 N_e)) =
\bar p (1 - \bar p) / (2 N_e)$ have $V_p = \bar p (1 - \bar p) / (1 + 2 N_e C_0)$, where
$C_0 = 2 R_1 R_2 / (R_1 + R_2)$.

Source: [M. Kimura and G. H. Weiss, *The stepping stone model of population structure and the
decrease of genetic correlation with distance* (Genetics 49 (1964), pp. 563–564, equations
(1.3)–(1.10))][kimura1964stepping]. The proof is derived here. -/
theorem equilibrium_correlations_and_variance (m₁ mInf : ℝ) (hm₁ : 0 < m₁) (hmInf : 0 < mInf)
    (hm : m₁ + mInf ≤ 1) :
    let α : ℝ := 1 - m₁ - mInf
    let β : ℝ := m₁ / 2
    let R₁ : ℝ := Real.sqrt ((1 + α) ^ 2 - (2 * β) ^ 2)
    let R₂ : ℝ := Real.sqrt ((1 - α) ^ 2 - (2 * β) ^ 2)
    let lambda₂ : ℝ := ((1 - α) - R₂) / (2 * β)
    let lambda₄ : ℝ := -((1 + α) - R₁) / (2 * β)
    let C₂ : ℝ := R₁ / (R₁ + R₂)
    let C₄ : ℝ := R₂ / (R₁ + R₂)
    let C₀ : ℝ := 2 * R₁ * R₂ / (R₁ + R₂)
    (0 < lambda₂ ∧ lambda₂ < 1) ∧ (-1 < lambda₄ ∧ lambda₄ < 0) ∧
    ∀ r : ℕ → ℝ, r 0 = 1 → Filter.Tendsto r Filter.atTop (𝓝 0) →
      (∀ k : ℕ, 2 ≤ k →
        (α ^ 2 + 2 * β ^ 2 - 1) * r k +
          2 * α * β * (r (k + 1) + r (k - 1)) +
          β ^ 2 * (r (k + 2) + r (k - 2)) = 0) →
      (α ^ 2 + 2 * β ^ 2 - 1) * r 1 + 2 * α * β * (r 2 + 1) + β ^ 2 * (r 3 + r 1) = 0 →
      (∀ k : ℕ, r k = C₂ * lambda₂ ^ k + C₄ * lambda₄ ^ k) ∧
      ∀ Nₑ pBar Vₚ : ℝ, 0 < Nₑ →
        Vₚ * (1 - α ^ 2 - 4 * α * β * r 1 - 2 * β ^ 2 * (1 + r 2) + 1 / (2 * Nₑ)) =
          pBar * (1 - pBar) / (2 * Nₑ) →
        Vₚ = pBar * (1 - pBar) / (1 + 2 * Nₑ * C₀) := by
  intro α β R₁ R₂ lambda₂ lambda₄ C₂ C₄ C₀
  have hα : α = 1 - m₁ - mInf := rfl
  have hβ' : β = m₁ / 2 := rfl
  have hR₁d : R₁ = Real.sqrt ((1 + α) ^ 2 - (2 * β) ^ 2) := rfl
  have hR₂d : R₂ = Real.sqrt ((1 - α) ^ 2 - (2 * β) ^ 2) := rfl
  have hl₂d : lambda₂ = ((1 - α) - R₂) / (2 * β) := rfl
  have hl₄d : lambda₄ = -((1 + α) - R₁) / (2 * β) := rfl
  have hC₂ : C₂ = R₁ / (R₁ + R₂) := rfl
  have hC₄ : C₄ = R₂ / (R₁ + R₂) := rfl
  have hC₀ : C₀ = 2 * R₁ * R₂ / (R₁ + R₂) := rfl
  clear_value C₀ C₄ C₂ lambda₄ lambda₂ R₂ R₁ β α
  have hβ : 0 < β := by rw [hβ']; positivity
  have hlt₂ : 2 * β < 1 - α := by rw [hα, hβ']; linarith
  have hlt₁ : 2 * β < 1 + α := by rw [hα, hβ']; nlinarith
  have hD₁ : 0 < (1 + α) ^ 2 - (2 * β) ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hlt₁) (show 0 < 1 + α + 2 * β by linarith)]
  have hD₂ : 0 < (1 - α) ^ 2 - (2 * β) ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hlt₂) (show 0 < 1 - α + 2 * β by linarith)]
  have hR₁ : 0 < R₁ := hR₁d ▸ Real.sqrt_pos.2 hD₁
  have hR₂ : 0 < R₂ := hR₂d ▸ Real.sqrt_pos.2 hD₂
  have hR₁sq : R₁ ^ 2 = (1 + α) ^ 2 - (2 * β) ^ 2 := hR₁d ▸ Real.sq_sqrt hD₁.le
  have hR₂sq : R₂ ^ 2 = (1 - α) ^ 2 - (2 * β) ^ 2 := hR₂d ▸ Real.sq_sqrt hD₂.le
  have hR₁lt : R₁ < 1 + α :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [hR₁sq]; nlinarith [hβ])
  have hR₂lt : R₂ < 1 - α :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [hR₂sq]; nlinarith [hβ])
  have hR₁gt : 1 + α - 2 * β < R₁ :=
    lt_of_pow_lt_pow_left₀ 2 hR₁.le (by rw [hR₁sq]; nlinarith [mul_pos hβ (sub_pos.2 hlt₁)])
  have hR₂gt : 1 - α - 2 * β < R₂ :=
    lt_of_pow_lt_pow_left₀ 2 hR₂.le (by rw [hR₂sq]; nlinarith [mul_pos hβ (sub_pos.2 hlt₂)])
  -- The two growing roots, reciprocal to the decaying ones.
  set mu₂ : ℝ := ((1 - α) + R₂) / (2 * β) with hmu₂
  set mu₄ : ℝ := -((1 + α) + R₁) / (2 * β) with hmu₄
  have hl₂ : 0 < lambda₂ ∧ lambda₂ < 1 := by
    rw [hl₂d]
    constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  have hl₄ : -1 < lambda₄ ∧ lambda₄ < 0 := by
    rw [hl₄d]
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hm₂ : 1 < mu₂ := by rw [hmu₂, one_lt_div (by linarith)]; linarith
  have hm₄ : mu₄ < -1 := by rw [hmu₄, div_lt_iff₀ (by linarith)]; linarith
  have e₂ : 2 * β * lambda₂ = (1 - α) - R₂ := by rw [hl₂d]; field_simp
  have e₂' : 2 * β * mu₂ = (1 - α) + R₂ := by rw [hmu₂]; field_simp
  have e₄ : 2 * β * lambda₄ = -(1 + α) + R₁ := by rw [hl₄d]; field_simp; ring
  have e₄' : 2 * β * mu₄ = -(1 + α) - R₁ := by rw [hmu₄]; field_simp; ring
  have h4β : 4 * β ≠ 0 := by positivity
  have q₂ : β * lambda₂ ^ 2 - (1 - α) * lambda₂ + β = 0 := by
    have hR : R₂ = (1 - α) - 2 * β * lambda₂ := by linarith
    have h : 4 * β * (β * lambda₂ ^ 2 - (1 - α) * lambda₂ + β) = 0 := by
      rw [hR] at hR₂sq; linear_combination hR₂sq
    exact (mul_eq_zero.1 h).resolve_left h4β
  have q₂' : β * mu₂ ^ 2 - (1 - α) * mu₂ + β = 0 := by
    have hR : R₂ = 2 * β * mu₂ - (1 - α) := by linarith
    have h : 4 * β * (β * mu₂ ^ 2 - (1 - α) * mu₂ + β) = 0 := by
      rw [hR] at hR₂sq; linear_combination hR₂sq
    exact (mul_eq_zero.1 h).resolve_left h4β
  have q₄ : β * lambda₄ ^ 2 + (1 + α) * lambda₄ + β = 0 := by
    have hR : R₁ = 2 * β * lambda₄ + (1 + α) := by linarith
    have h : 4 * β * (β * lambda₄ ^ 2 + (1 + α) * lambda₄ + β) = 0 := by
      rw [hR] at hR₁sq; linear_combination hR₁sq
    exact (mul_eq_zero.1 h).resolve_left h4β
  have q₄' : β * mu₄ ^ 2 + (1 + α) * mu₄ + β = 0 := by
    have hR : R₁ = -(1 + α) - 2 * β * mu₄ := by linarith
    have h : 4 * β * (β * mu₄ ^ 2 + (1 + α) * mu₄ + β) = 0 := by
      rw [hR] at hR₁sq; linear_combination hR₁sq
    exact (mul_eq_zero.1 h).resolve_left h4β
  refine ⟨hl₂, hl₄, ?_⟩
  intro r hr₀ hr_lim hr_rec hr_boundary
  obtain ⟨a, b, hab⟩ := decaying_solution hβ hl₂ hl₄ hm₂ hm₄ q₂ q₂' q₄ q₄' r hr_lim hr_rec
  have hsum : a + b = 1 := by simpa [hr₀] using (hab 0).symm
  -- At a root `x` of either quadratic, the boundary expression of `x ^ k` is `β ^ 2 (x - 1 / x)`.
  have hRsum : 0 < R₁ + R₂ := by linarith
  have hb : b * R₁ = a * R₂ := by
    rw [hab 1, hab 2, hab 3] at hr_boundary
    have hl₂0 : lambda₂ ≠ 0 := hl₂.1.ne'
    have hl₄0 : lambda₄ ≠ 0 := hl₄.2.ne
    have hp₂ : lambda₂ * mu₂ = 1 := by
      have : (2 * β * lambda₂) * (2 * β * mu₂) = 4 * β ^ 2 := by
        rw [e₂, e₂']; linear_combination -hR₂sq
      have h4 : (4 * β ^ 2) * (lambda₂ * mu₂ - 1) = 0 := by linear_combination this
      have := (mul_eq_zero.1 h4).resolve_left (by positivity)
      linarith
    have hp₄ : lambda₄ * mu₄ = 1 := by
      have : (2 * β * lambda₄) * (2 * β * mu₄) = 4 * β ^ 2 := by
        rw [e₄, e₄']; linear_combination -hR₁sq
      have h4 : (4 * β ^ 2) * (lambda₄ * mu₄ - 1) = 0 := by linear_combination this
      have := (mul_eq_zero.1 h4).resolve_left (by positivity)
      linarith
    -- The boundary expression of `x ^ k` at a root `x` is `β ^ 2 (x - 1 / x)`.
    have f₂ : (α ^ 2 + 2 * β ^ 2 - 1) * lambda₂ + 2 * α * β * (lambda₂ ^ 2 + 1) +
        β ^ 2 * (lambda₂ ^ 3 + lambda₂) = β ^ 2 * (lambda₂ - mu₂) := by
      have h : lambda₂ * ((α ^ 2 + 2 * β ^ 2 - 1) * lambda₂ + 2 * α * β * (lambda₂ ^ 2 + 1) +
          β ^ 2 * (lambda₂ ^ 3 + lambda₂) - β ^ 2 * (lambda₂ - mu₂)) = 0 := by
        linear_combination (β * lambda₂ ^ 2 + (1 + α) * lambda₂ + β) * q₂ + β ^ 2 * hp₂
      have := (mul_eq_zero.1 h).resolve_left hl₂0
      linarith
    have f₄ : (α ^ 2 + 2 * β ^ 2 - 1) * lambda₄ + 2 * α * β * (lambda₄ ^ 2 + 1) +
        β ^ 2 * (lambda₄ ^ 3 + lambda₄) = β ^ 2 * (lambda₄ - mu₄) := by
      have h : lambda₄ * ((α ^ 2 + 2 * β ^ 2 - 1) * lambda₄ + 2 * α * β * (lambda₄ ^ 2 + 1) +
          β ^ 2 * (lambda₄ ^ 3 + lambda₄) - β ^ 2 * (lambda₄ - mu₄)) = 0 := by
        linear_combination (β * lambda₄ ^ 2 - (1 - α) * lambda₄ + β) * q₄ + β ^ 2 * hp₄
      have := (mul_eq_zero.1 h).resolve_left hl₄0
      linarith
    have H : a * (β ^ 2 * (lambda₂ - mu₂)) + b * (β ^ 2 * (lambda₄ - mu₄)) = 0 := by
      rw [← f₂, ← f₄]
      linear_combination hr_boundary + 2 * α * β * hsum
    have hβb : β * (b * R₁ - a * R₂) = 0 := by
      linear_combination H - (β * b / 2) * e₄ + (β * b / 2) * e₄' - (β * a / 2) * e₂ +
        (β * a / 2) * e₂'
    have := (mul_eq_zero.1 hβb).resolve_left hβ.ne'
    linarith
  have ha : a = C₂ := by
    rw [hC₂, eq_div_iff hRsum.ne']
    linear_combination R₁ * hsum - hb
  have hb' : b = C₄ := by
    rw [hC₄, eq_div_iff hRsum.ne']
    linear_combination R₂ * hsum + hb
  have hclosed : ∀ k : ℕ, r k = C₂ * lambda₂ ^ k + C₄ * lambda₄ ^ k := fun k => by
    rw [hab k, ha, hb']
  refine ⟨hclosed, ?_⟩
  intro Nₑ pBar Vₚ hNₑ hvariance
  have hsum' : C₂ + C₄ = 1 := by rw [← ha, ← hb']; exact hsum
  have h1 : 4 * α * β * lambda₂ + 2 * β ^ 2 * lambda₂ ^ 2 =
      2 * β * (1 + α) * lambda₂ - 2 * β ^ 2 := by linear_combination (2 * β) * q₂
  have h2 : 4 * α * β * lambda₄ + 2 * β ^ 2 * lambda₄ ^ 2 =
      -(2 * β * (1 - α) * lambda₄) - 2 * β ^ 2 := by linear_combination (2 * β) * q₄
  have hT : 1 - α ^ 2 - 4 * α * β * r 1 - 2 * β ^ 2 * (1 + r 2) = C₀ := by
    have hmid : 1 - α ^ 2 - 4 * α * β * r 1 - 2 * β ^ 2 * (1 + r 2) =
        (1 + α) * C₂ * R₂ + (1 - α) * C₄ * R₁ := by
      rw [hclosed 1, hclosed 2, pow_one, pow_one]
      linear_combination (-C₂) * h1 + (-C₄) * h2 + (-(1 + α) * C₂) * e₂ + ((1 - α) * C₄) * e₄ +
        (-(1 - α ^ 2 - 2 * β ^ 2)) * hsum'
    rw [hmid, hC₂, hC₄, hC₀]
    field_simp
    ring
  have hC₀pos : 0 < C₀ := by rw [hC₀]; positivity
  rw [hT] at hvariance
  rw [eq_div_iff (by positivity)]
  field_simp at hvariance
  linarith

end Domains.Biology.PopulationGenetics.SteppingStoneEquilibrium

namespace WantedExt.Biology.SteppingStoneEquilibriumWanted

open scoped Topology
open Domains.Biology.PopulationGenetics.SteppingStoneEquilibrium

-- The statement's hypotheses after its colon are binders of the type, which no proof term can
-- name, so the unused-variables linter is off for this declaration. Two of them, `hp₀` and
-- `hp₁`, are also unused: they follow the statement's reading of `pBar` as a mean allele
-- frequency, which the proof does not need, and `equilibrium_correlations_and_variance` drops
-- them.
set_option linter.unusedVariables false in
/-- **Equilibrium correlations in the one-dimensional stepping-stone model.**
For positive nearest-neighbor and long-range migration rates whose sum is at most one,
the two decaying characteristic roots lie in `(0, 1)` and `(-1, 0)`. A real correlation
sequence normalized at zero, vanishing at infinity, and satisfying the interior and
boundary equilibrium equations has the stated two-root closed form at every natural index.
Conditionally on positive effective population size, a mean allele frequency in `[0, 1]`,
and the variance equilibrium equation, the variance has the stated closed form.

Source: M. Kimura and G. H. Weiss, "The stepping stone model of population structure and the
decrease of genetic correlation with distance", Genetics 49 (1964), 561–576, pp. 563–564,
equations (1.3)–(1.10), https://doi.org/10.1093/genetics/49.4.561. -/
theorem stepping_stone_equilibrium (m₁ mInf : ℝ)
    (hm₁ : 0 < m₁) (hmInf : 0 < mInf) (hm : m₁ + mInf ≤ 1) :
    let α : ℝ := 1 - m₁ - mInf
    let β : ℝ := m₁ / 2
    let R₁ : ℝ := Real.sqrt ((1 + α) ^ 2 - (2 * β) ^ 2)
    let R₂ : ℝ := Real.sqrt ((1 - α) ^ 2 - (2 * β) ^ 2)
    let lambda₂ : ℝ := ((1 - α) - R₂) / (2 * β)
    let lambda₄ : ℝ := -((1 + α) - R₁) / (2 * β)
    let C₂ : ℝ := R₁ / (R₁ + R₂)
    let C₄ : ℝ := R₂ / (R₁ + R₂)
    let C₀ : ℝ := 2 * R₁ * R₂ / (R₁ + R₂)
    (0 < lambda₂ ∧ lambda₂ < 1) ∧ (-1 < lambda₄ ∧ lambda₄ < 0) ∧
    ∀ (r : ℕ → ℝ) (hr₀ : r 0 = 1)
      (hr_lim : Filter.Tendsto r Filter.atTop (𝓝 0))
      (hr_rec : ∀ k : ℕ, 2 ≤ k →
        (α ^ 2 + 2 * β ^ 2 - 1) * r k +
          2 * α * β * (r (k + 1) + r (k - 1)) +
          β ^ 2 * (r (k + 2) + r (k - 2)) = 0)
      (hr_boundary : (α ^ 2 + 2 * β ^ 2 - 1) * r 1 +
        2 * α * β * (r 2 + 1) + β ^ 2 * (r 3 + r 1) = 0),
      (∀ k : ℕ, r k = C₂ * lambda₂ ^ k + C₄ * lambda₄ ^ k) ∧
      (∀ (Nₑ pBar Vₚ : ℝ) (hNₑ : 0 < Nₑ) (hp₀ : 0 ≤ pBar) (hp₁ : pBar ≤ 1)
        (hvariance : Vₚ * (1 - α ^ 2 - 4 * α * β * r 1 -
          2 * β ^ 2 * (1 + r 2) + 1 / (2 * Nₑ)) = pBar * (1 - pBar) / (2 * Nₑ)),
        Vₚ = pBar * (1 - pBar) / (1 + 2 * Nₑ * C₀)) := by
  obtain ⟨hl₂, hl₄, h⟩ := equilibrium_correlations_and_variance m₁ mInf hm₁ hmInf hm
  refine ⟨hl₂, hl₄, fun r hr₀ hr_lim hr_rec hr_boundary => ?_⟩
  obtain ⟨hclosed, hvar⟩ := h r hr₀ hr_lim hr_rec hr_boundary
  exact ⟨hclosed, fun Nₑ pBar Vₚ hNₑ _ _ hvariance => hvar Nₑ pBar Vₚ hNₑ hvariance⟩

end WantedExt.Biology.SteppingStoneEquilibriumWanted
