/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Lorentzian.Defs
public import MathlibExt.Combinatorics.Matroid.MConvexExchange

/-!
# The operators `1 + θ wᵢ ∂ⱼ` preserve M-convex supports

The operator `shiftOp θ i j = 1 + θ wᵢ ∂ⱼ` on homogeneous polynomials, following Brändén and Huh,
*Lorentzian polynomials*, Ann. of Math. 192 (2020), Lemma 2.8. Write `e_i` for the unit vector
`Finsupp.single i 1`.

* `coeff_shiftOp`: the coefficients of `shiftOp θ i j f`;
* `shiftOpH`: the operator `shiftOp θ i j` as a linear endomorphism of `H n d`;
* `support_shiftOp`: for `θ > 0` and nonnegative coefficients, the support of `shiftOp θ i j f`
  is the support `J` of `f` together with the vectors `α - e_j + e_i` for `α ∈ J` with `α j > 0`;
* `shiftOpH_mem_M`: Lemma 2.8, `shiftOp θ i j` maps `M n d` into itself for `θ ≥ 0`, by the
  combinatorial core `MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex.union_shift`.
-/

@[expose] public section

set_option autoImplicit false

/-- Closes a goal about finitely supported vectors built from unit vectors by evaluating at every
coordinate and splitting on the coincidences of indices. -/
local syntax "pointwise_omega" (Lean.Parser.Tactic.location)? : tactic

local macro_rules
  | `(tactic| pointwise_omega $[$loc]?) => `(tactic|
      all_goals
        subst_vars
        try simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply, gt_iff_lt] $[$loc]?
        all_goals
          (try split_ifs $[$loc]?) <;> subst_vars <;> first | omega | contradiction | rfl)

namespace MathlibExt.Combinatorics.Lorentzian

open Finsupp MvPolynomial
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

variable {σ : Type*}

/-- **Coefficients of `(1 + θ wᵢ ∂ⱼ) f`.** The coefficient of `γ` in `shiftOp θ i j f` is the
coefficient of `γ` in `f`, plus, when `γ i > 0`, `θ ((γ - e_i) j + 1)` times the coefficient
of `γ - e_i + e_j` in `f`. Note `(γ - e_i) j + 1 = γ j + 1 - [i = j]`. -/
theorem coeff_shiftOp (θ : ℝ) (i j : σ) (f : MvPolynomial σ ℝ) (γ : σ →₀ ℕ) :
    (shiftOp θ i j f).coeff γ = f.coeff γ +
      if γ i = 0 then 0
      else θ * ((((γ - single i 1 : σ →₀ ℕ) j : ℕ) : ℝ) + 1) *
        f.coeff (γ - single i 1 + single j 1) := by
  classical
  simp only [shiftOp, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul, coe_add, coe_smul,
    Pi.add_apply, Pi.smul_apply, coeff_X_mul', Finsupp.mem_support_iff, ne_eq, coeff_pderiv,
    ite_not, smul_eq_mul, mul_ite, mul_zero, add_right_inj]
  split_ifs <;> ring

/-- `wᵢ ∂ⱼ f` is homogeneous of the same degree as `f`. -/
private theorem isHomogeneous_X_mul_pderiv {f : MvPolynomial σ ℝ} {d : ℕ} (hf : f.IsHomogeneous d)
    (i j : σ) : (X i * pderiv j f).IsHomogeneous d := by
  rcases d with _ | d
  · rw [pderiv_eq_zero_of_isHomogeneous_zero hf, mul_zero]
    exact isHomogeneous_zero _ _ _
  · simpa [add_comm] using (isHomogeneous_X ℝ i).mul hf.pderiv

/-- `(1 + θ wᵢ ∂ⱼ) f` is homogeneous of the same degree as `f`. -/
theorem isHomogeneous_shiftOp {f : MvPolynomial σ ℝ} {d : ℕ} (hf : f.IsHomogeneous d) (θ : ℝ)
    (i j : σ) : (shiftOp θ i j f).IsHomogeneous d := by
  rw [Lorentzian.shiftOp, smul_eq_C_mul]
  exact hf.add ((isHomogeneous_X_mul_pderiv hf i j).C_mul θ)

/-- The operator `1 + θ wᵢ ∂ⱼ` as a linear endomorphism of `H n d` (Brändén and Huh,
*Lorentzian polynomials*, Ann. of Math. 192 (2020), Lemma 2.8 and Proposition 2.7). -/
noncomputable def shiftOpH {n d : ℕ} (θ : ℝ) (i j : Fin n) : H n d →ₗ[ℝ] H n d where
  toFun f := ⟨shiftOp θ i j f.1, isHomogeneous_shiftOp f.2 θ i j⟩
  map_add' f g := Subtype.ext <| by
    change shiftOp θ i j (f.1 + g.1) = shiftOp θ i j f.1 + shiftOp θ i j g.1
    simp only [shiftOp, map_add, mul_add, smul_add]
    abel
  map_smul' c f := Subtype.ext <| by
    change shiftOp θ i j (c • f.1) = c • shiftOp θ i j f.1
    simp only [shiftOp, Derivation.map_smul, mul_smul_comm, smul_add]
    rw [smul_comm c θ]

@[simp]
theorem shiftOpH_apply_val {n d : ℕ} (θ : ℝ) (i j : Fin n) (f : H n d) :
    (shiftOpH θ i j f).1 = shiftOp θ i j f.1 :=
  rfl

/-- For `θ > 0` and `f` with nonnegative coefficients, the support of `(1 + θ wᵢ ∂ⱼ) f` is the
support `J` of `f` together with all `α - e_j + e_i` for `α ∈ J` with `α j > 0`. -/
theorem support_shiftOp {f : MvPolynomial σ ℝ} (hf : ∀ m, 0 ≤ f.coeff m) {θ : ℝ} (hθ : 0 < θ)
    (i j : σ) :
    ((shiftOp θ i j f).support : Set (σ →₀ ℕ)) = (f.support : Set (σ →₀ ℕ)) ∪
      {γ | ∃ α ∈ (f.support : Set (σ →₀ ℕ)), 0 < α j ∧ γ = α - single j 1 + single i 1} := by
  classical
  ext γ
  simp only [Finset.mem_coe, MvPolynomial.mem_support_iff, coeff_shiftOp, Set.mem_union,
    Set.mem_ofPred_eq]
  split_ifs with hγ
  · simp only [add_zero, ne_eq, iff_self_or]
    rintro ⟨α, -, hαj, rfl⟩
    pointwise_omega at hγ hαj
  · have h1 := hf γ
    have h2 := hf (γ - single i 1 + single j 1)
    have h3 : (0 : ℝ) < (((γ - single i 1 : σ →₀ ℕ) j : ℕ) : ℝ) + 1 := by positivity
    constructor
    · intro h
      by_contra hc
      rw [not_or, not_exists] at hc
      refine h ?_
      have h4 : f.coeff (γ - single i 1 + single j 1) = 0 := by
        by_contra h5
        exact hc.2 _ ⟨h5, by pointwise_omega at hγ ⊢, by ext m; pointwise_omega at hγ ⊢⟩
      rw [not_not.1 hc.1, h4]
      simp
    · rintro (h | ⟨α, hα, hαj, rfl⟩)
      · intro h'
        have : 0 ≤ θ * ((((γ - single i 1 : σ →₀ ℕ) j : ℕ) : ℝ) + 1) *
            f.coeff (γ - single i 1 + single j 1) := by positivity
        exact h (by linarith)
      · intro h'
        have h6 : α - single j 1 + single i 1 - single i 1 + single j 1 = α := by
          ext m
          pointwise_omega at hαj ⊢
        rw [h6] at h' h2
        have : 0 < θ * ((((α - single j 1 + single i 1 - single i 1 : σ →₀ ℕ) j : ℕ) : ℝ) + 1) *
            f.coeff α :=
          mul_pos (mul_pos hθ h3) (lt_of_le_of_ne h2 (Ne.symm hα))
        linarith

/-- **Lemma 2.8** (Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020)). If
`f ∈ M n d`, then `(1 + θ wᵢ ∂ⱼ) f ∈ M n d` for every `θ ≥ 0`. -/
theorem shiftOpH_mem_M {n d : ℕ} {f : H n d} (hf : f ∈ M n d) {θ : ℝ} (hθ : 0 ≤ θ)
    (i j : Fin n) : shiftOpH θ i j f ∈ M n d := by
  refine ⟨?_, fun m => ?_⟩
  · rcases hθ.eq_or_lt with rfl | hθ
    · simpa [shiftOp] using hf.1
    · rw [shiftOpH_apply_val, support_shiftOp hf.2 hθ]
      exact Matroid.MConvex.IsMConvex.union_shift hf.1 i j
  · rw [shiftOpH_apply_val, coeff_shiftOp]
    have := hf.2 m
    have := hf.2 (m - single i 1 + single j 1)
    split_ifs <;> positivity

end MathlibExt.Combinatorics.Lorentzian
