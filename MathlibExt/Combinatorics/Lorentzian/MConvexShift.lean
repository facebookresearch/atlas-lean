/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Lorentzian.Defs

/-!
# The operators `1 + θ wᵢ ∂ⱼ` preserve M-convex supports

Combinatorics of M-convex sets and the operator `shiftOp θ i j = 1 + θ wᵢ ∂ⱼ` on homogeneous
polynomials, following Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020),
Lemma 2.8. Write `e_i` for the unit vector `Finsupp.single i 1`.

* `IsMConvex.symm_exchange`: the symmetric exchange property of M-convex sets (Murota,
  *Discrete Convex Analysis*, SIAM 2003, Theorem 4.3): for `α, β ∈ J` and `β i < α i` there is
  `j` with `α j < β j` such that both `α - e_i + e_j` and `β - e_j + e_i` lie in `J`;
* `IsMConvex.union_shift`: the combinatorial core of Lemma 2.8: adding to an M-convex set `J`
  all the vectors `α - e_j + e_i` with `α ∈ J` and `α j > 0` keeps it M-convex;
* `coeff_shiftOp`: the coefficients of `shiftOp θ i j f`;
* `shiftOpH`: the operator `shiftOp θ i j` as a linear endomorphism of `H n d`;
* `shiftOpH_mem_M`: Lemma 2.8, `shiftOp θ i j` maps `M n d` into itself for `θ ≥ 0`.

The paper derives the combinatorial core from the elementary splitting, box intersection and
elementary aggregation lemmas of Kashiwabara, Murota and Tanaka (2007); here it is proved by a
direct case analysis on the exchange property.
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

namespace MathlibExt.Combinatorics.Matroid.MConvex

open Finsupp

variable {σ : Type*}

/-- **Symmetric exchange for M-convex sets** (Murota, *Discrete Convex Analysis*, SIAM 2003,
Theorem 4.3; used in Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020),
Proposition 2.7). If `J` is M-convex, `α, β ∈ J` and `β i < α i`, then there is an index `j`
with `α j < β j` such that `α - e_i + e_j ∈ J` and `β - e_j + e_i ∈ J`. -/
theorem IsMConvex.symm_exchange [Finite σ] {J : Set (σ →₀ ℕ)} (hJ : IsMConvex J)
    {α β : σ →₀ ℕ} (hα : α ∈ J) (hβ : β ∈ J) {i : σ} (hi : β i < α i) :
    ∃ j, α j < β j ∧ α - single i 1 + single j 1 ∈ J ∧ β - single j 1 + single i 1 ∈ J := by
  classical
  have := Fintype.ofFinite σ
  suffices H : ∀ n, ∀ β ∈ J, β i < α i → ∑ k, ((α k - β k) + (β k - α k)) = n →
      ∃ j, α j < β j ∧ α - single i 1 + single j 1 ∈ J ∧ β - single j 1 + single i 1 ∈ J from
    H _ β hβ hi rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β hβ hi hn
  obtain ⟨b, hb, hAb⟩ := hJ α hα β hβ i hi
  obtain ⟨s, hs, hβ'⟩ := hJ β hβ α hα b hb
  by_cases hsi : s = i
  · subst hsi
    exact ⟨b, hb, hAb, hβ'⟩
  have hbs : b ≠ s := by rintro rfl; omega
  -- Move `β` one step towards `α` and use the induction hypothesis.
  have hlt : ∑ k, ((α k - (β - single b 1 + single s 1 : σ →₀ ℕ) k) +
      ((β - single b 1 + single s 1 : σ →₀ ℕ) k - α k)) < n := by
    rw [← hn]
    exact Finset.sum_lt_sum (fun k _ => by pointwise_omega)
      ⟨b, Finset.mem_univ _, by pointwise_omega⟩
  obtain ⟨v, hv, hAv, hw⟩ := ih _ hlt _ hβ' (by pointwise_omega) rfl
  obtain ⟨r, hr, hwr⟩ := hJ _ hw β hβ s (by pointwise_omega at hv ⊢)
  by_cases hrb : r = b
  · subst hrb
    refine ⟨v, by pointwise_omega at hv ⊢, hAv, ?_⟩
    convert hwr using 1
    ext m
    pointwise_omega at hb hs hv ⊢
  · have hrv : r = v := by pointwise_omega at hr hb hs hv
    subst hrv
    refine ⟨b, hb, hAb, ?_⟩
    convert hwr using 1
    ext m
    pointwise_omega at hb hs hv ⊢

/-! ### The combinatorial core of Lemma 2.8 -/

section UnionShift

variable {J K : Set (σ →₀ ℕ)} {i j : σ}

/-- The exchange conclusion for the vectors `x, y` and the index `k`, in the union `J ∪ K`. -/
private def ExchangeIn (J K : Set (σ →₀ ℕ)) (x y : σ →₀ ℕ) (k : σ) : Prop :=
  ∃ l, x l < y l ∧ (x - single k 1 + single l 1 ∈ J ∨ x - single k 1 + single l 1 ∈ K)

private theorem exchangeIn_left_eq_left (hJ : IsMConvex J) (hij : i ≠ j)
    (hK : ∀ α ∈ J, 0 < α j → ∀ γ, γ = α - single j 1 + single i 1 → γ ∈ K)
    {x y β : σ →₀ ℕ} (hx : x ∈ J) (hβ : β ∈ J) (hβj : 0 < β j)
    (hy : y = β - single j 1 + single i 1) {k : σ} (hk : y k < x k) (hki : k = i) :
    ExchangeIn J K x y k := by
  classical
  obtain ⟨l, hl, h1⟩ := hJ x hx β hβ k (by pointwise_omega at *)
  by_cases hlj : l = j
  · by_cases hle : x l + 1 < β l
    · exact ⟨l, by pointwise_omega at *, Or.inl h1⟩
    · obtain ⟨l', hl', h2⟩ := hJ _ h1 β hβ k (by pointwise_omega at *)
      exact ⟨l', by pointwise_omega at *,
        Or.inr (hK _ h2 (by pointwise_omega at *) _ (by ext m; pointwise_omega at *))⟩
  · exact ⟨l, by pointwise_omega at *, Or.inl h1⟩

private theorem exchangeIn_left_eq_right (hJ : IsMConvex J) (hij : i ≠ j)
    (hK : ∀ α ∈ J, 0 < α j → ∀ γ, γ = α - single j 1 + single i 1 → γ ∈ K)
    {x y β : σ →₀ ℕ} (hx : x ∈ J) (hβ : β ∈ J) (hβj : 0 < β j)
    (hy : y = β - single j 1 + single i 1) {k : σ} (hk : y k < x k) (hkj : k = j) :
    ExchangeIn J K x y k := by
  classical
  by_cases hxi : x i ≤ β i
  · exact ⟨i, by pointwise_omega at *,
      Or.inr (hK x hx (by pointwise_omega at *) _ (by ext m; pointwise_omega at *))⟩
  by_cases hxj : β j < x j
  · obtain ⟨l, hl, h1⟩ := hJ x hx β hβ k (by pointwise_omega at *)
    exact ⟨l, by pointwise_omega at *, Or.inl h1⟩
  · obtain ⟨l, hl, h1⟩ := hJ x hx β hβ i (by pointwise_omega at *)
    exact ⟨l, by pointwise_omega at *,
      Or.inr (hK _ h1 (by pointwise_omega at *) _ (by ext m; pointwise_omega at *))⟩

private theorem exchangeIn_left_ne (hJ : IsMConvex J) (hij : i ≠ j)
    (hK : ∀ α ∈ J, 0 < α j → ∀ γ, γ = α - single j 1 + single i 1 → γ ∈ K)
    {x y β : σ →₀ ℕ} (hx : x ∈ J) (hβ : β ∈ J) (hβj : 0 < β j)
    (hy : y = β - single j 1 + single i 1) {k : σ} (hk : y k < x k) (hki : k ≠ i)
    (hkj : k ≠ j) : ExchangeIn J K x y k := by
  classical
  obtain ⟨l, hl, h1⟩ := hJ x hx β hβ k (by pointwise_omega at *)
  by_cases hlj : l = j
  · by_cases hle : x l + 1 < β l
    · exact ⟨l, by pointwise_omega at *, Or.inl h1⟩
    by_cases hxi : x i ≤ β i
    · exact ⟨i, by pointwise_omega at *,
        Or.inr (hK _ h1 (by pointwise_omega at *) _ (by ext m; pointwise_omega at *))⟩
    · obtain ⟨l', hl', h2⟩ := hJ _ h1 β hβ i (by pointwise_omega at *)
      exact ⟨l', by pointwise_omega at *,
        Or.inr (hK _ h2 (by pointwise_omega at *) _ (by ext m; pointwise_omega at *))⟩
  · exact ⟨l, by pointwise_omega at *, Or.inl h1⟩

private theorem exchangeIn_right_eq_left (hJ : IsMConvex J) (hij : i ≠ j) {x y α : σ →₀ ℕ}
    (hα : α ∈ J) (hαj : 0 < α j) (hx : x = α - single j 1 + single i 1) (hy : y ∈ J) {k : σ}
    (hk : y k < x k) (hki : k = i) : ExchangeIn J K x y k := by
  classical
  by_cases hαj' : α j ≤ y j
  · exact ⟨j, by pointwise_omega at *,
      Or.inl (by convert hα using 1; ext m; pointwise_omega at *)⟩
  · obtain ⟨l, hl, h1⟩ := hJ α hα y hy j (by pointwise_omega at *)
    exact ⟨l, by pointwise_omega at *,
      Or.inl (by convert h1 using 1; ext m; pointwise_omega at *)⟩

private theorem exchangeIn_right_eq_right (hJ : IsMConvex J) (hij : i ≠ j)
    (hK : ∀ α ∈ J, 0 < α j → ∀ γ, γ = α - single j 1 + single i 1 → γ ∈ K)
    {x y α : σ →₀ ℕ} (hα : α ∈ J) (hαj : 0 < α j)
    (hx : x = α - single j 1 + single i 1) (hy : y ∈ J) {k : σ} (hk : y k < x k)
    (hkj : k = j) : ExchangeIn J K x y k := by
  classical
  obtain ⟨l, hl, h1⟩ := hJ α hα y hy j (by pointwise_omega at *)
  by_cases hli : l = i
  · by_cases hle : α l + 1 < y l
    · exact ⟨l, by pointwise_omega at *,
        Or.inr (hK _ h1 (by pointwise_omega at *) _ (by ext m; pointwise_omega at *))⟩
    · obtain ⟨l', hl', h2⟩ := hJ _ h1 y hy j (by pointwise_omega at *)
      exact ⟨l', by pointwise_omega at *,
        Or.inl (by convert h2 using 1; ext m; pointwise_omega at *)⟩
  · exact ⟨l, by pointwise_omega at *,
      Or.inr (hK _ h1 (by pointwise_omega at *) _ (by ext m; pointwise_omega at *))⟩

private theorem exchangeIn_right_ne (hJ : IsMConvex J) (hij : i ≠ j)
    (hK : ∀ α ∈ J, 0 < α j → ∀ γ, γ = α - single j 1 + single i 1 → γ ∈ K)
    {x y α : σ →₀ ℕ} (hα : α ∈ J) (hαj : 0 < α j)
    (hx : x = α - single j 1 + single i 1) (hy : y ∈ J) {k : σ} (hk : y k < x k)
    (hki : k ≠ i) (hkj : k ≠ j) : ExchangeIn J K x y k := by
  classical
  obtain ⟨l, hl, h1⟩ := hJ α hα y hy k (by pointwise_omega at *)
  by_cases hli : l = i
  · by_cases hle : α l + 1 < y l
    · exact ⟨l, by pointwise_omega at *,
        Or.inr (hK _ h1 (by pointwise_omega at *) _ (by ext m; pointwise_omega at *))⟩
    by_cases hαj' : α j ≤ y j
    · exact ⟨j, by pointwise_omega at *,
        Or.inl (by convert h1 using 1; ext m; pointwise_omega at *)⟩
    · obtain ⟨l', hl', h2⟩ := hJ _ h1 y hy j (by pointwise_omega at *)
      exact ⟨l', by pointwise_omega at *,
        Or.inl (by convert h2 using 1; ext m; pointwise_omega at *)⟩
  · exact ⟨l, by pointwise_omega at *,
      Or.inr (hK _ h1 (by pointwise_omega at *) _ (by ext m; pointwise_omega at *))⟩

private theorem exchangeIn_both (hJ : IsMConvex J)
    (hK : ∀ α ∈ J, 0 < α j → ∀ γ, γ = α - single j 1 + single i 1 → γ ∈ K)
    {x y α β : σ →₀ ℕ} (hα : α ∈ J) (hαj : 0 < α j) (hβ : β ∈ J) (hβj : 0 < β j)
    (hx : x = α - single j 1 + single i 1) (hy : y = β - single j 1 + single i 1) {k : σ}
    (hk : y k < x k) : ExchangeIn J K x y k := by
  classical
  obtain ⟨l, hl, h1⟩ := hJ α hα β hβ k (by pointwise_omega at *)
  exact ⟨l, by pointwise_omega at *,
    Or.inr (hK _ h1 (by pointwise_omega at *) _ (by ext m; pointwise_omega at *))⟩

/-- **The combinatorial core of Lemma 2.8** (Brändén and Huh, *Lorentzian polynomials*,
Ann. of Math. 192 (2020), Lemma 2.8, proof). If `J` is M-convex, then so is the union of `J`
with all the vectors `α - e_j + e_i` for `α ∈ J` with `α j > 0`; this union is the support of
`(1 + θ wᵢ ∂ⱼ) f` for `θ > 0` and `f` with nonnegative coefficients and support `J`. -/
theorem IsMConvex.union_shift (hJ : IsMConvex J) (i j : σ) :
    IsMConvex (J ∪ {γ | ∃ α ∈ J, 0 < α j ∧ γ = α - single j 1 + single i 1}) := by
  classical
  set K := {γ | ∃ α ∈ J, 0 < α j ∧ γ = α - single j 1 + single i 1}
  have hK : ∀ α ∈ J, 0 < α j → ∀ γ, γ = α - single j 1 + single i 1 → γ ∈ K :=
    fun α hα hαj γ hγ => ⟨α, hα, hαj, hγ⟩
  by_cases hij : i = j
  · subst hij
    have : J ∪ K = J := by
      refine Set.union_eq_left.2 ?_
      rintro _ ⟨α, hα, hαi, rfl⟩
      convert hα using 1
      ext m
      pointwise_omega at *
    rw [this]
    exact hJ
  intro x hx y hy k hk
  suffices h : ExchangeIn J K x y k from h
  rcases hx with hx | ⟨α, hα, hαj, rfl⟩ <;> rcases hy with hy | ⟨β, hβ, hβj, rfl⟩
  · obtain ⟨l, hl, h1⟩ := hJ x hx y hy k hk
    exact ⟨l, hl, Or.inl h1⟩
  · by_cases hki : k = i
    · exact exchangeIn_left_eq_left hJ hij hK hx hβ hβj rfl hk hki
    by_cases hkj : k = j
    · exact exchangeIn_left_eq_right hJ hij hK hx hβ hβj rfl hk hkj
    · exact exchangeIn_left_ne hJ hij hK hx hβ hβj rfl hk hki hkj
  · by_cases hki : k = i
    · exact exchangeIn_right_eq_left hJ hij hα hαj rfl hy hk hki
    by_cases hkj : k = j
    · exact exchangeIn_right_eq_right hJ hij hK hα hαj rfl hy hk hkj
    · exact exchangeIn_right_ne hJ hij hK hα hαj rfl hy hk hki hkj
  · exact exchangeIn_both hJ hK hα hαj hβ hβj rfl rfl hk

end UnionShift

end MathlibExt.Combinatorics.Matroid.MConvex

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
theorem isHomogeneous_X_mul_pderiv {f : MvPolynomial σ ℝ} {d : ℕ} (hf : f.IsHomogeneous d)
    (i j : σ) : (X i * pderiv j f).IsHomogeneous d := by
  rcases d with _ | d
  · rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous σ).2 hf), pderiv_C,
      mul_zero]
    exact isHomogeneous_zero _ _ _
  · simpa [add_comm] using (isHomogeneous_X ℝ i).mul hf.pderiv

/-- `(1 + θ wᵢ ∂ⱼ) f` is homogeneous of the same degree as `f`. -/
theorem isHomogeneous_shiftOp {f : MvPolynomial σ ℝ} {d : ℕ} (hf : f.IsHomogeneous d) (θ : ℝ)
    (i j : σ) : (shiftOp θ i j f).IsHomogeneous d := by
  rw [Lorentzian.shiftOp, smul_eq_C_mul]
  exact hf.add ((isHomogeneous_X_mul_pderiv hf i j).C_mul θ)

/-- The additive group structure of `H n d`, inherited from the homogeneous submodule. -/
noncomputable instance H.instAddCommGroup (n d : ℕ) : AddCommGroup (H n d) :=
  inferInstanceAs (AddCommGroup (homogeneousSubmodule (Fin n) ℝ d))

/-- The real vector space structure of `H n d`, inherited from the homogeneous submodule. -/
noncomputable instance H.instModule (n d : ℕ) : Module ℝ (H n d) :=
  inferInstanceAs (Module ℝ (homogeneousSubmodule (Fin n) ℝ d))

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
