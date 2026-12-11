/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RiemannThetaIdentities

/-!
# The duplication inequality for theta constants

For `τ` in the Siegel upper half space `𝔖_g`, write `θ[c, d](τ) = θ_{(c, d)}(τ, 0)` for the theta
constant with characteristic `(c, d)`, and let
`F(τ) = max_{(m₁, m₂) ∈ {0, 1/2}^{2g}} |θ_{(m₁, m₂)}(τ, 0)|`. This file proves the inequality
`F(2τ) ≤ F(τ)`, its consequence `F(τ) ≥ 1`, and the resulting lower bound for the norm of the
theta function at a point of `(1/r)(ℤ^g + τℤ^g)`, as used in F. Pazuki, *Theta height and Faltings
height*, Bull. Soc. Math. France 140 (2012), 19–49, read in arXiv:0907.1458v2, proof of
Proposition 5.5, §5.2, p. 19. There Pazuki notes that Proposition 5.5 (i) is equivalent to
`F(τ) ≥ 1`, which follows from the duplication formula, showing `F(τ) ≥ F(2τ)`, and from
`θ(2ⁿ τ, 0) → 1`, comparing with S. David, Compositio Math. 78 (1991), §3.3–3.5, as cited by
Pazuki. Here the duplication formula is the classical product formula below, proved directly from
the series.

## Main definitions

* `Siegel.halfChar e`: the half-integral vector `e / 2 ∈ {0, 1/2}^g` for `e ∈ {0, 1}^g`.
* `Siegel.halfCharMax τ`: Pazuki's `F(τ)`, the maximum of `|θ_{(m₁, m₂)}(τ, 0)|` over the
  `2^{2g}` half-integral characteristics.

## Main results

* `Siegel.riemannThetaChar_add_intCast`: `θ[c, d + k](τ) = exp(2iπ ᵗc k) θ[c, d](τ)` for
  `k ∈ ℤ^g`.
* `Siegel.riemannThetaChar_mul_riemannThetaChar`: the duplication formula
  `θ[0, β](τ) θ[0, β'](τ) = ∑_{ε ∈ {0, 1}^g} θ[ε/2, β + β'](2τ) θ[ε/2, β - β'](2τ)`.
* `Siegel.two_pow_mul_riemannThetaChar_two_smul_sq`: its inversion, which writes
  `2^g θ[ε/2, d](2τ)²` as a signed sum of the `2^g` products `θ[0, d + β/2](τ) θ[0, β/2](τ)`.
* `Siegel.norm_riemannThetaChar_two_smul_le`: `|θ[c, d](2τ)| ≤ max_b |θ[0, b](τ)|` for
  half-integral `c, d` and `b`.
* `Siegel.halfCharMax_two_smul_le`: the duplication inequality `F(2τ) ≤ F(τ)`.
* `Siegel.one_le_halfCharMax`: `F(τ) ≥ 1`.
* `Siegel.exists_det_rpow_le_thetaNorm_sq`: for `r > 0` even, some point `e = (1/r)(τa + b)` with
  `a, b ∈ ℤ^g` has `‖θ‖²(τ, e) ≥ det(Im τ)^{1/2}` (Pazuki's Proposition 5.5 (i)).
-/

@[expose] public section

open Complex Matrix Filter Topology
open scoped Real

namespace Siegel

variable {g : ℕ}

/-! ### Half-integral characteristics -/

/-- The half-integral vector `e / 2 ∈ {0, 1/2}^g` attached to `e ∈ {0, 1}^g`, with `{0, 1}`
represented by `Fin 2`. -/
noncomputable def halfChar (e : Fin g → Fin 2) : Fin g → ℝ :=
  fun i ↦ ((e i : ℕ) : ℝ) / 2

/-- `halfChar 0 = 0`. -/
@[simp]
theorem halfChar_zero : halfChar (0 : Fin g → Fin 2) = 0 := by
  ext i
  simp [halfChar]

/-- Each entry of `halfChar e` is `0` or `1/2`. -/
theorem halfChar_apply_eq_zero_or (e : Fin g → Fin 2) (i : Fin g) :
    halfChar e i = 0 ∨ halfChar e i = 1 / 2 := by
  rcases Fin.exists_fin_two.mp ⟨e i, rfl⟩ with h | h <;> simp [halfChar, h]

/-- Every vector of `{0, 1/2}^g` is `halfChar e` for some `e ∈ {0, 1}^g`. -/
theorem exists_halfChar_eq {m : Fin g → ℝ} (hm : ∀ i, m i = 0 ∨ m i = 1 / 2) :
    ∃ e, halfChar e = m := by
  classical
  refine ⟨fun i ↦ if m i = 0 then 0 else 1, funext fun i ↦ ?_⟩
  rcases hm i with h | h <;> simp [halfChar, h]

/-- **Pazuki's $F(\tau)$**: the maximum of $|\theta_{(m_1, m_2)}(\tau, 0)|$ over the $2^{2g}$
half-integral characteristics $(m_1, m_2) \in \{0, 1/2\}^g \times \{0, 1/2\}^g$.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, proof of Proposition 5.5, §5.2, p. 19, where the maximum is
printed over $(m_1, m_1)$. -/
noncomputable def halfCharMax (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ :=
  (Finset.univ : Finset ((Fin g → Fin 2) × (Fin g → Fin 2))).sup' Finset.univ_nonempty
    fun c ↦ ‖riemannThetaChar (halfChar c.1) (halfChar c.2) τ 0‖

/-- `|θ_{(c/2, d/2)}(τ, 0)| ≤ F(τ)` for `c, d ∈ {0, 1}^g`. -/
theorem norm_riemannThetaChar_halfChar_le_halfCharMax (τ : Matrix (Fin g) (Fin g) ℂ)
    (c d : Fin g → Fin 2) :
    ‖riemannThetaChar (halfChar c) (halfChar d) τ 0‖ ≤ halfCharMax τ :=
  Finset.le_sup' (fun c : (Fin g → Fin 2) × (Fin g → Fin 2) ↦
    ‖riemannThetaChar (halfChar c.1) (halfChar c.2) τ 0‖) (Finset.mem_univ (c, d))

/-- `|θ_{(m₁, m₂)}(τ, 0)| ≤ F(τ)` for every half-integral characteristic
`(m₁, m₂) ∈ {0, 1/2}^g × {0, 1/2}^g`. -/
theorem norm_riemannThetaChar_le_halfCharMax (τ : Matrix (Fin g) (Fin g) ℂ) {m₁ m₂ : Fin g → ℝ}
    (hm₁ : ∀ i, m₁ i = 0 ∨ m₁ i = 1 / 2) (hm₂ : ∀ i, m₂ i = 0 ∨ m₂ i = 1 / 2) :
    ‖riemannThetaChar m₁ m₂ τ 0‖ ≤ halfCharMax τ := by
  obtain ⟨c, rfl⟩ := exists_halfChar_eq hm₁
  obtain ⟨d, rfl⟩ := exists_halfChar_eq hm₂
  exact norm_riemannThetaChar_halfChar_le_halfCharMax τ c d

/-- `F(τ)` is attained by some half-integral characteristic. -/
theorem exists_halfCharMax_eq (τ : Matrix (Fin g) (Fin g) ℂ) :
    ∃ c d : Fin g → Fin 2, halfCharMax τ = ‖riemannThetaChar (halfChar c) (halfChar d) τ 0‖ := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty (α := (Fin g → Fin 2) × (Fin g → Fin 2)))
    fun c ↦ ‖riemannThetaChar (halfChar c.1) (halfChar c.2) τ 0‖
  exact ⟨c.1, c.2, hc⟩

/-! ### Integer shifts of the second characteristic -/

/-- **Shifting the second characteristic by an integral vector**: for every `g × g` complex matrix
`τ`, `c, d ∈ ℝ^g` and `k ∈ ℤ^g`, `θ_{(c, d + k)}(τ, 0) = exp(2iπ ᵗc k) θ_{(c, d)}(τ, 0)`. -/
theorem riemannThetaChar_add_intCast (c d : Fin g → ℝ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (k : Fin g → ℤ) :
    riemannThetaChar c (d + fun i ↦ (k i : ℝ)) τ 0 =
      cexp (2 * π * I * ∑ i, (c i : ℂ) * k i) * riemannThetaChar c d τ 0 := by
  unfold riemannThetaChar
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaTerm, thetaTerm, ← Complex.exp_add]
  have key : (ofReal ∘ fun i ↦ (n i : ℝ) + c i) ⬝ᵥ
      (0 + ofReal ∘ (d + fun i ↦ (k i : ℝ))) =
      (ofReal ∘ fun i ↦ (n i : ℝ) + c i) ⬝ᵥ (0 + ofReal ∘ d) + ∑ i, (c i : ℂ) * k i +
        ((∑ i, n i * k i : ℤ) : ℂ) := by
    simp only [dotProduct, Function.comp_apply, Pi.add_apply, Pi.zero_apply, zero_add]
    push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [key]
  have h1 : cexp (((∑ i, n i * k i : ℤ) : ℂ) * (2 * π * I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I _
  calc cexp (π * I * ((ofReal ∘ fun i ↦ (n i : ℝ) + c i) ⬝ᵥ
          τ *ᵥ (ofReal ∘ fun i ↦ (n i : ℝ) + c i)) +
        2 * π * I * ((ofReal ∘ fun i ↦ (n i : ℝ) + c i) ⬝ᵥ (0 + ofReal ∘ d) +
          ∑ i, (c i : ℂ) * k i + ((∑ i, n i * k i : ℤ) : ℂ)))
      = cexp (2 * π * I * ∑ i, (c i : ℂ) * k i + (π * I * ((ofReal ∘ fun i ↦ (n i : ℝ) + c i) ⬝ᵥ
          τ *ᵥ (ofReal ∘ fun i ↦ (n i : ℝ) + c i)) +
          2 * π * I * ((ofReal ∘ fun i ↦ (n i : ℝ) + c i) ⬝ᵥ (0 + ofReal ∘ d)))) *
          cexp (((∑ i, n i * k i : ℤ) : ℂ) * (2 * π * I)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
    _ = _ := by rw [h1, mul_one]

/-- `|θ_{(c, d + k)}(τ, 0)| = |θ_{(c, d)}(τ, 0)|` for `c, d ∈ ℝ^g` and `k ∈ ℤ^g`. -/
theorem norm_riemannThetaChar_add_intCast (c d : Fin g → ℝ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (k : Fin g → ℤ) :
    ‖riemannThetaChar c (d + fun i ↦ (k i : ℝ)) τ 0‖ = ‖riemannThetaChar c d τ 0‖ := by
  rw [riemannThetaChar_add_intCast, norm_mul]
  have : 2 * π * I * ∑ i, (c i : ℂ) * k i = ((2 * π * ∑ i, c i * k i : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### The duplication formula -/

/-- The term of index `n` of the series of `θ_{(m₁, m₂)}(τ, 0)`. -/
private noncomputable def charTerm (τ : Matrix (Fin g) (Fin g) ℂ) (m₁ m₂ : Fin g → ℝ)
    (n : Fin g → ℤ) : ℂ :=
  thetaTerm τ (0 + ofReal ∘ m₂) fun i ↦ (n i : ℝ) + m₁ i

private theorem riemannThetaChar_eq_tsum_charTerm (m₁ m₂ : Fin g → ℝ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    riemannThetaChar m₁ m₂ τ 0 = ∑' n, charTerm τ m₁ m₂ n :=
  rfl

private theorem summable_norm_charTerm {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (m₁ m₂ : Fin g → ℝ) :
    Summable fun n ↦ ‖charTerm τ m₁ m₂ n‖ := by
  simp_rw [charTerm, thetaTerm_add_char τ hτ.1 0 m₁ m₂, norm_mul]
  exact (Javanpeykar.summable_norm_riemannTheta_term τ hτ.2 _).mul_left _

/-- **The duplication identity for the terms**: for a symmetric matrix `τ`, `z, w ∈ ℂ^g` and
`p, q ∈ ℝ^g`, the product of the terms `exp(iπ ᵗv τ v + 2iπ ᵗv z)` at `p + q` (with `z`) and at
`p - q` (with `w`) is the product of the terms of `2τ` at `p` (with `z + w`) and at `q`
(with `z - w`). -/
theorem thetaTerm_add_mul_thetaTerm_sub {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (z w : Fin g → ℂ) (p q : Fin g → ℝ) :
    thetaTerm τ z (p + q) * thetaTerm τ w (p - q) =
      thetaTerm ((2 : ℝ) • τ) (z + w) p * thetaTerm ((2 : ℝ) • τ) (z - w) q := by
  rw [thetaTerm, thetaTerm, thetaTerm, thetaTerm, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  set P : Fin g → ℂ := ofReal ∘ p
  set Q : Fin g → ℂ := ofReal ∘ q
  have hadd : (ofReal ∘ (p + q) : Fin g → ℂ) = P + Q := by
    ext i; simp [P, Q]
  have hsub : (ofReal ∘ (p - q) : Fin g → ℂ) = P - Q := by
    ext i; simp [P, Q]
  have hsym : Q ⬝ᵥ τ *ᵥ P = P ⬝ᵥ τ *ᵥ Q := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  have h2 : ∀ v : Fin g → ℂ, ((2 : ℝ) • τ) *ᵥ v = (2 : ℂ) • (τ *ᵥ v) := fun v ↦ by
    rw [smul_mulVec]
    ext i
    simp
  simp only [hadd, hsub, h2, dotProduct_smul, smul_eq_mul, mulVec_add, mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
  rw [hsym]
  ring

/-- The parity `m mod 2 ∈ {0, 1}` of an integer, in `Fin 2`. -/
private def parity (m : ℤ) : Fin 2 :=
  if m % 2 = 0 then 0 else 1

private theorem parity_cast (m : ℤ) : (((parity m : Fin 2) : ℕ) : ℤ) = m % 2 := by
  unfold parity
  split_ifs with h
  · simp [h]
  · simp only [Fin.isValue, Fin.val_one, Nat.cast_one]
    omega

private theorem parity_two_mul_add (k : ℤ) (e : Fin 2) : parity (2 * k + ((e : ℕ) : ℤ)) = e := by
  have h := parity_cast (2 * k + ((e : ℕ) : ℤ))
  have he : (e : ℕ) < 2 := e.isLt
  apply Fin.ext
  omega

/-- The bijection `{0, 1} × ℤ × ℤ ≃ ℤ × ℤ`, `(ε, k, l) ↦ (k + l + ε, k - l)`, coordinatewise on
`{0, 1}^g × ℤ^g × ℤ^g`: its inverse sends `(m, n)` to `ε = (m + n) mod 2`,
`k = (m + n - ε) / 2`, `l = (m - n - ε) / 2`. -/
private def dupEquiv : (Fin g → Fin 2) × (Fin g → ℤ) × (Fin g → ℤ) ≃
    (Fin g → ℤ) × (Fin g → ℤ) where
  toFun x := (fun i ↦ x.2.1 i + x.2.2 i + ((x.1 i : ℕ) : ℤ), fun i ↦ x.2.1 i - x.2.2 i)
  invFun y := (fun i ↦ parity (y.1 i + y.2 i),
    fun i ↦ (y.1 i + y.2 i - ((parity (y.1 i + y.2 i) : ℕ) : ℤ)) / 2,
    fun i ↦ (y.1 i - y.2 i - ((parity (y.1 i + y.2 i) : ℕ) : ℤ)) / 2)
  left_inv x := by
    obtain ⟨e, k, l⟩ := x
    have hp : ∀ i, parity (k i + l i + ((e i : ℕ) : ℤ) + (k i - l i)) = e i := fun i ↦ by
      rw [show k i + l i + ((e i : ℕ) : ℤ) + (k i - l i) = 2 * k i + ((e i : ℕ) : ℤ) by ring]
      exact parity_two_mul_add _ _
    simp only [hp, Prod.mk.injEq, true_and]
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> omega
  right_inv y := by
    obtain ⟨m, n⟩ := y
    simp only [Prod.mk.injEq]
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
    · have h := parity_cast (m i + n i)
      omega

/-- The term identity behind the duplication formula, at the index `dupEquiv x`. -/
private theorem charTerm_dupEquiv {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (β β' : Fin g → ℝ) (x : (Fin g → Fin 2) × (Fin g → ℤ) × (Fin g → ℤ)) :
    charTerm τ 0 β (dupEquiv x).1 * charTerm τ 0 β' (dupEquiv x).2 =
      charTerm ((2 : ℝ) • τ) (halfChar x.1) (β + β') x.2.1 *
        charTerm ((2 : ℝ) • τ) (halfChar x.1) (β - β') x.2.2 := by
  obtain ⟨e, k, l⟩ := x
  set p : Fin g → ℝ := fun i ↦ (k i : ℝ) + halfChar e i
  set q : Fin g → ℝ := fun i ↦ (l i : ℝ) + halfChar e i
  have h1 : (fun i ↦ ((dupEquiv (e, k, l)).1 i : ℝ) + (0 : Fin g → ℝ) i) = p + q := by
    ext i
    simp only [dupEquiv, Equiv.coe_fn_mk, Pi.zero_apply, add_zero, Pi.add_apply, p, q,
      halfChar]
    push_cast
    ring
  have h2 : (fun i ↦ ((dupEquiv (e, k, l)).2 i : ℝ) + (0 : Fin g → ℝ) i) = p - q := by
    ext i
    simp only [dupEquiv, Equiv.coe_fn_mk, Pi.zero_apply, add_zero, Pi.sub_apply, p, q]
    push_cast
    ring
  rw [charTerm, charTerm, h1, h2, thetaTerm_add_mul_thetaTerm_sub hτ]
  have h3 : (0 + ofReal ∘ β : Fin g → ℂ) + (0 + ofReal ∘ β') = 0 + ofReal ∘ (β + β') := by
    ext i; simp
  have h4 : (0 + ofReal ∘ β : Fin g → ℂ) - (0 + ofReal ∘ β') = 0 + ofReal ∘ (β - β') := by
    ext i; simp
  rw [h3, h4]
  rfl

/-- **The duplication formula for theta constants**: for `τ ∈ 𝔖_g` and `β, β' ∈ ℝ^g`,
`θ[0, β](τ) θ[0, β'](τ) = ∑_{ε ∈ {0, 1}^g} θ[ε/2, β + β'](2τ) θ[ε/2, β - β'](2τ)`, where
`θ[c, d](τ) = θ_{(c, d)}(τ, 0)`. This is the classical duplication formula, proved here directly:
the product of the two series is reindexed by the bijection
`ℤ^g × ℤ^g ≃ {0, 1}^g × ℤ^g × ℤ^g`, `(k + l + ε, k - l) ↤ (ε, k, l)`, and with `p = k + ε/2`,
`q = l + ε/2` one has `ᵗ(p + q) τ (p + q) + ᵗ(p - q) τ (p - q) = 2 ᵗp τ p + 2 ᵗq τ q`.

Pazuki (F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, proof of Proposition 5.5, §5.2, p. 19) uses the duplication
formula to compare `F(τ)` and `F(2τ)`. -/
theorem riemannThetaChar_mul_riemannThetaChar {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (β β' : Fin g → ℝ) :
    riemannThetaChar 0 β τ 0 * riemannThetaChar 0 β' τ 0 =
      ∑ ε : Fin g → Fin 2, riemannThetaChar (halfChar ε) (β + β') ((2 : ℝ) • τ) 0 *
        riemannThetaChar (halfChar ε) (β - β') ((2 : ℝ) • τ) 0 := by
  have h2τ : (2 : ℝ) • τ ∈ upperHalfSpace g := smul_mem_upperHalfSpace hτ two_pos
  simp only [riemannThetaChar_eq_tsum_charTerm]
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_charTerm hτ 0 β)
    (summable_norm_charTerm hτ 0 β')]
  have hsum : Summable fun y : (Fin g → ℤ) × (Fin g → ℤ) ↦
      charTerm τ 0 β y.1 * charTerm τ 0 β' y.2 :=
    summable_mul_of_summable_norm (summable_norm_charTerm hτ 0 β)
      (summable_norm_charTerm hτ 0 β')
  rw [← dupEquiv.tsum_eq]
  simp_rw [charTerm_dupEquiv hτ.1]
  have hsum' : Summable fun x : (Fin g → Fin 2) × (Fin g → ℤ) × (Fin g → ℤ) ↦
      charTerm ((2 : ℝ) • τ) (halfChar x.1) (β + β') x.2.1 *
        charTerm ((2 : ℝ) • τ) (halfChar x.1) (β - β') x.2.2 := by
    refine ((dupEquiv.summable_iff).mpr hsum).congr fun x ↦ ?_
    exact charTerm_dupEquiv hτ.1 β β' x
  rw [hsum'.tsum_prod' hsum'.prod_factor, tsum_fintype]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_charTerm h2τ _ _)
    (summable_norm_charTerm h2τ _ _)]

/-! ### Inversion of the duplication formula -/

/-- The sign `(-1)^{a b}` for `a, b ∈ {0, 1}`. -/
private noncomputable def sgn (a b : Fin 2) : ℂ :=
  (-1) ^ ((a : ℕ) * (b : ℕ))

/-- The character `(-1)^{ᵗε β}` of `{0, 1}^g`. -/
private noncomputable def chi (ε β : Fin g → Fin 2) : ℂ :=
  ∏ i, sgn (ε i) (β i)

private theorem norm_chi (ε β : Fin g → Fin 2) : ‖chi ε β‖ = 1 := by
  simp [chi, sgn, norm_prod]

private theorem exp_eq_chi (ε β : Fin g → Fin 2) :
    cexp (2 * π * I * ∑ i, (halfChar ε i : ℂ) * (((β i : ℕ) : ℤ) : ℂ)) = chi ε β := by
  rw [Finset.mul_sum, Complex.exp_sum, chi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨ε i, rfl⟩ with h | h <;>
    rcases Fin.exists_fin_two.mp ⟨β i, rfl⟩ with h' | h' <;>
    simp only [halfChar, sgn, h, h', Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, zero_div, ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      pow_zero, pow_one, Int.cast_zero, Int.cast_one]
  · rw [show (2 : ℂ) * π * I * (((1 : ℝ) / 2 : ℝ) : ℂ) = π * I by push_cast; ring,
      Complex.exp_pi_mul_I]

/-- **Orthogonality of the characters of `{0, 1}^g`**:
`∑_β (-1)^{ᵗε' β} (-1)^{ᵗε β} = 2^g` if `ε' = ε`, and `0` otherwise. -/
private theorem sum_chi_mul_chi (ε' ε : Fin g → Fin 2) :
    ∑ β, chi ε' β * chi ε β = if ε' = ε then (2 : ℂ) ^ g else 0 := by
  classical
  have h1 : ∀ a a' : Fin 2, ∑ b, sgn a' b * sgn a b = if a' = a then 2 else 0 := by
    intro a a'
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with h | h <;>
      rcases Fin.exists_fin_two.mp ⟨a', rfl⟩ with h' | h' <;>
      simp [h, h', sgn, Fin.sum_univ_two]
    norm_num
  simp only [chi, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b ↦ sgn (ε' i) b * sgn (ε i) b)]
  simp only [h1]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

/-- `e / 2 + e' / 2 = (e + e' mod 2) / 2 + k` with `k ∈ ℤ^g`, for `e, e' ∈ {0, 1}^g`. -/
private theorem halfChar_add_halfChar (e e' : Fin g → Fin 2) :
    halfChar e + halfChar e' =
      halfChar (e + e') + fun i ↦ ((if e i = 1 ∧ e' i = 1 then 1 else 0 : ℤ) : ℝ) := by
  ext i
  simp only [Pi.add_apply, halfChar]
  rcases Fin.exists_fin_two.mp ⟨e i, rfl⟩ with h | h <;>
    rcases Fin.exists_fin_two.mp ⟨e' i, rfl⟩ with h' | h' <;>
    simp [h, h']
  norm_num

/-- **The inversion of the duplication formula**: for `τ ∈ 𝔖_g` and `ε, δ ∈ {0, 1}^g`, with
`d = δ/2`, `2^g θ[ε/2, d](2τ)² = ∑_{β ∈ {0, 1}^g} (-1)^{ᵗε β} θ[0, d + β/2](τ) θ[0, β/2](τ)`.
It follows from `Siegel.riemannThetaChar_mul_riemannThetaChar` with `(d + β/2, β/2)`,
`θ[ε/2, d + β](2τ) = (-1)^{ᵗε β} θ[ε/2, d](2τ)` and the orthogonality of the characters
`β ↦ (-1)^{ᵗε β}` of `{0, 1}^g`. -/
theorem two_pow_mul_riemannThetaChar_two_smul_sq {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (ε δ : Fin g → Fin 2) :
    (2 : ℂ) ^ g * riemannThetaChar (halfChar ε) (halfChar δ) ((2 : ℝ) • τ) 0 ^ 2 =
      ∑ β : Fin g → Fin 2, (∏ i, (-1 : ℂ) ^ ((ε i : ℕ) * (β i : ℕ))) *
        (riemannThetaChar 0 (halfChar δ + halfChar β) τ 0 *
          riemannThetaChar 0 (halfChar β) τ 0) := by
  set X : (Fin g → Fin 2) → ℂ := fun e ↦
    riemannThetaChar (halfChar e) (halfChar δ) ((2 : ℝ) • τ) 0 ^ 2
  have hP : ∀ β : Fin g → Fin 2, riemannThetaChar 0 (halfChar δ + halfChar β) τ 0 *
      riemannThetaChar 0 (halfChar β) τ 0 = ∑ e, chi e β * X e := fun β ↦ by
    rw [riemannThetaChar_mul_riemannThetaChar hτ]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hd : halfChar δ + halfChar β + halfChar β =
        halfChar δ + fun i ↦ ((((β i : ℕ) : ℤ)) : ℝ) := by
      ext i
      simp only [Pi.add_apply, halfChar]
      push_cast
      ring
    rw [hd, add_sub_cancel_right, riemannThetaChar_add_intCast, exp_eq_chi]
    simp only [X]
    ring
  change (2 : ℂ) ^ g * X ε = ∑ β, chi ε β * _
  simp only [hP, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, sum_chi_mul_chi, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ### The duplication inequality -/

/-- **The theta constants of $2\tau$ are bounded by the theta constants of $\tau$ with first
characteristic $0$**: for $\tau \in \mathfrak S_g$, if $|\theta_{(0, b)}(\tau, 0)| \le M$ for all
$b \in \{0, 1/2\}^g$, then $|\theta_{(c, d)}(2\tau, 0)| \le M$ for all $c, d \in \{0, 1/2\}^g$. By
`Siegel.two_pow_mul_riemannThetaChar_two_smul_sq`, $2^g |\theta_{(c, d)}(2\tau, 0)|^2$ is at most a
sum of $2^g$ products $|\theta_{(0, d + \beta/2)}(\tau, 0)| |\theta_{(0, \beta/2)}(\tau, 0)|$, and
$d + \beta/2$ is a half-integral vector modulo $\mathbb Z^g$.

Pazuki states the resulting inequality $F(\tau) \ge F(2\tau)$ in F. Pazuki, *Theta height and
Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, read in arXiv:0907.1458v2, proof of
Proposition 5.5, §5.2, p. 19. -/
theorem norm_riemannThetaChar_two_smul_le {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) {M : ℝ}
    (hM : ∀ b : Fin g → Fin 2, ‖riemannThetaChar 0 (halfChar b) τ 0‖ ≤ M)
    (c d : Fin g → Fin 2) :
    ‖riemannThetaChar (halfChar c) (halfChar d) ((2 : ℝ) • τ) 0‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hP : ∀ β : Fin g → Fin 2, ‖riemannThetaChar 0 (halfChar d + halfChar β) τ 0 *
      riemannThetaChar 0 (halfChar β) τ 0‖ ≤ M * M := fun β ↦ by
    rw [norm_mul, halfChar_add_halfChar, norm_riemannThetaChar_add_intCast]
    exact mul_le_mul (hM _) (hM _) (norm_nonneg _) hM0
  have h := congrArg norm (two_pow_mul_riemannThetaChar_two_smul_sq hτ c d)
  have hle : (2 : ℝ) ^ g * ‖riemannThetaChar (halfChar c) (halfChar d) ((2 : ℝ) • τ) 0‖ ^ 2 ≤
      (2 : ℝ) ^ g * M ^ 2 := by
    calc (2 : ℝ) ^ g * ‖riemannThetaChar (halfChar c) (halfChar d) ((2 : ℝ) • τ) 0‖ ^ 2
        = ‖∑ β : Fin g → Fin 2, (∏ i, (-1 : ℂ) ^ ((c i : ℕ) * (β i : ℕ))) *
            (riemannThetaChar 0 (halfChar d + halfChar β) τ 0 *
              riemannThetaChar 0 (halfChar β) τ 0)‖ := by
          rw [← h, norm_mul, norm_pow, norm_pow]
          simp
      _ ≤ ∑ β : Fin g → Fin 2, ‖(∏ i, (-1 : ℂ) ^ ((c i : ℕ) * (β i : ℕ))) *
            (riemannThetaChar 0 (halfChar d + halfChar β) τ 0 *
              riemannThetaChar 0 (halfChar β) τ 0)‖ := norm_sum_le _ _
      _ ≤ ∑ _β : Fin g → Fin 2, M * M := by
          refine Finset.sum_le_sum fun β _ ↦ ?_
          rw [norm_mul]
          have := norm_chi c β
          simp only [chi, sgn] at this
          rw [this, one_mul]
          exact hP β
      _ = (2 : ℝ) ^ g * M ^ 2 := by
          simp [Finset.card_univ, sq]
  have hle' := le_of_mul_le_mul_left hle (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM0 two_ne_zero).mp hle'

/-- **The duplication inequality for theta constants**: for `τ ∈ 𝔖_g`, `F(2τ) ≤ F(τ)`, where
`F(τ) = max_{(m₁, m₂) ∈ {0, 1/2}^{2g}} |θ_{(m₁, m₂)}(τ, 0)|` (`Siegel.halfCharMax`).

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, proof of Proposition 5.5, §5.2, p. 19 ("the duplication formula
… shows that `F(τ) ≥ F(2τ)`", comparing with S. David, Compositio Math. 78 (1991), §3.3–3.5, as
cited by Pazuki). The proof here goes through the duplication formula
`Siegel.riemannThetaChar_mul_riemannThetaChar` and `Siegel.norm_riemannThetaChar_two_smul_le`. -/
theorem halfCharMax_two_smul_le {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g) :
    halfCharMax ((2 : ℝ) • τ) ≤ halfCharMax τ := by
  refine Finset.sup'_le _ _ fun c _ ↦ norm_riemannThetaChar_two_smul_le hτ (fun b ↦ ?_) c.1 c.2
  simpa using norm_riemannThetaChar_halfChar_le_halfCharMax τ 0 b

/-- Iterating the duplication inequality: `F(2ⁿ τ) ≤ F(τ)` for `τ ∈ 𝔖_g` and `n ∈ ℕ`. -/
theorem halfCharMax_two_pow_smul_le {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (n : ℕ) : halfCharMax ((2 : ℝ) ^ n • τ) ≤ halfCharMax τ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul]
    exact (halfCharMax_two_smul_le (smul_mem_upperHalfSpace hτ (by positivity))).trans ih

/-- **Lower bound for the theta constants with half-integral characteristics**: for `τ ∈ 𝔖_g`,
`F(τ) ≥ 1`, where `F(τ) = max_{(m₁, m₂) ∈ {0, 1/2}^{2g}} |θ_{(m₁, m₂)}(τ, 0)|`
(`Siegel.halfCharMax`). Indeed `F(τ) ≥ F(2ⁿ τ) ≥ |θ(2ⁿ τ, 0)|`, which tends to `1`
(`Siegel.tendsto_riemannTheta_two_pow_smul`).

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, proof of Proposition 5.5, §5.2, p. 19. -/
theorem one_le_halfCharMax {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g) :
    1 ≤ halfCharMax τ := by
  have h := (tendsto_riemannTheta_two_pow_smul hτ).norm
  rw [norm_one] at h
  refine le_of_tendsto' h fun n ↦ ?_
  refine le_trans ?_ (halfCharMax_two_pow_smul_le hτ n)
  simpa [riemannThetaChar_zero] using
    norm_riemannThetaChar_halfChar_le_halfCharMax ((2 : ℝ) ^ n • τ) 0 0

/-! ### A lower bound for the norm of the theta function at torsion points -/

/-- **A lower bound for the norm of the theta function at an $r$-torsion point**: let
$\tau \in \mathfrak S_g$ and let $r > 0$ be even. There are $a, b \in \mathbb Z^g$, with all entries
in $[0, r)$, such that $\|\theta\|^2(\tau, e) \ge \det(\operatorname{Im} \tau)^{1/2}$ at
$e = (1/r)(\tau a + b)$. This is
$\max_{e \in Z_r(\tau)} \|\theta\|^2(\tau, e) \ge (\det \operatorname{Im} \tau)^{1/2}$, with
$Z_r(\tau) = (1/r)(\mathbb Z^g + \tau\mathbb Z^g) / (\mathbb Z^g + \tau\mathbb Z^g)$, whose classes
the points $(1/r)(\tau a + b)$ with the entries of $a, b$ in $[0, r)$ represent: it follows from
`Siegel.exists_forall_halfChar_le_thetaNorm_sq` and `Siegel.one_le_halfCharMax`.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, Proposition 5.5 (i), §5.2, p. 18, and its proof, p. 19. -/
theorem exists_det_rpow_le_thetaNorm_sq {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) {r : ℕ} (hr : Even r) (hr0 : 0 < r) :
    ∃ a b : Fin g → ℤ, (∀ i, 0 ≤ a i ∧ a i < r) ∧ (∀ i, 0 ≤ b i ∧ b i < r) ∧
      (τ.map im).det ^ (1 / 2 : ℝ) ≤
        thetaNorm τ ((1 / r : ℂ) • (τ *ᵥ (fun i ↦ (a i : ℂ)) + fun i ↦ (b i : ℂ))) ^ 2 := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_forall_halfChar_le_thetaNorm_sq hτ hr hr0
  obtain ⟨c, d, hcd⟩ := exists_halfCharMax_eq τ
  refine ⟨a, b, ha, hb, le_trans ?_ (h (halfChar c) (halfChar d)
    (halfChar_apply_eq_zero_or c) (halfChar_apply_eq_zero_or d))⟩
  have h1 : 1 ≤ ‖riemannThetaChar (halfChar c) (halfChar d) τ 0‖ := hcd ▸ one_le_halfCharMax hτ
  exact le_mul_of_one_le_right (Real.rpow_nonneg hτ.2.det_pos.le _) (one_le_pow₀ h1)

end Siegel
