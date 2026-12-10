/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Matroid.MConvex
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exchange properties of M-convex sets

Write `e_i` for the unit vector `Finsupp.single i 1`.

* `IsMConvex.symm_exchange`: the symmetric exchange property of M-convex sets (Murota,
  *Discrete Convex Analysis*, SIAM 2003, Theorem 4.3): for `α, β ∈ J` and `β i < α i` there is
  `j` with `α j < β j` such that both `α - e_i + e_j` and `β - e_j + e_i` lie in `J`;
  `HasSymmExchange` names this property and `IsMConvex.hasSymmExchange` restates the theorem;
* `IsMConvex.contract`, `HasSymmExchange.contract`: both properties pass from `J` to its
  contraction `{α | α + γ ∈ J}`;
* `IsMConvex.union_shift`: adding to an M-convex set `J` all the vectors `α - e_j + e_i` with
  `α ∈ J` and `α j > 0` keeps it M-convex. This is the combinatorial core of Brändén and Huh,
  *Lorentzian polynomials*, Ann. of Math. 192 (2020), Lemma 2.8, which derives it from the
  elementary splitting, box intersection and elementary aggregation lemmas of Kashiwabara,
  Murota and Tanaka (2007); here it is proved by a direct case analysis on the exchange property.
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

/-! ### Symmetric exchange -/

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

/-- The **symmetric exchange property** of a set `J ⊆ ℕ^σ` (Brändén and Huh, *Lorentzian
polynomials*, Ann. of Math. 192 (2020), Section 2.1): for `α, β ∈ J` and `i` with `βᵢ < αᵢ` there
is `j` with `αⱼ < βⱼ`, `α - eᵢ + eⱼ ∈ J` and `β - eⱼ + eᵢ ∈ J`. -/
def HasSymmExchange (J : Set (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ J, ∀ β ∈ J, ∀ i, β i < α i →
    ∃ j, α j < β j ∧ α - single i 1 + single j 1 ∈ J ∧ β - single j 1 + single i 1 ∈ J

/-- M-convex sets on a finite type have the symmetric exchange property. -/
theorem IsMConvex.hasSymmExchange [Finite σ] {J : Set (σ →₀ ℕ)} (hJ : IsMConvex J) :
    HasSymmExchange J :=
  fun _ hα _ hβ _ hi => hJ.symm_exchange hα hβ hi

/-! ### Contraction -/

private theorem exchange_add_comm {α γ : σ →₀ ℕ} {i j : σ} (hi : 1 ≤ α i) :
    α - single i 1 + single j 1 + γ = α + γ - single i 1 + single j 1 := by
  classical
  ext k
  simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, single_apply]
  split_ifs with h1 h2 h2 <;> subst_vars <;> omega

/-- The contraction `{α | α + γ ∈ J}` of an M-convex set is M-convex. -/
theorem IsMConvex.contract {J : Set (σ →₀ ℕ)} (h : IsMConvex J) (γ : σ →₀ ℕ) :
    IsMConvex {α | α + γ ∈ J} := by
  intro α hα β hβ i hi
  obtain ⟨j, hj, h1⟩ := h _ hα _ hβ i (by simpa using hi)
  simp only [Finsupp.coe_add, Pi.add_apply, add_lt_add_iff_right] at hj
  refine ⟨j, hj, ?_⟩
  simpa only [Set.mem_ofPred_eq, exchange_add_comm (by omega : 1 ≤ α i)] using h1

/-- The contraction `{α | α + γ ∈ J}` of a set with the symmetric exchange property has it. -/
theorem HasSymmExchange.contract {J : Set (σ →₀ ℕ)} (h : HasSymmExchange J) (γ : σ →₀ ℕ) :
    HasSymmExchange {α | α + γ ∈ J} := by
  classical
  intro α hα β hβ i hi
  obtain ⟨j, hj, h1, h2⟩ := h _ hα _ hβ i (by simpa using hi)
  simp only [Finsupp.coe_add, Pi.add_apply, add_lt_add_iff_right] at hj
  refine ⟨j, hj, ?_, ?_⟩
  · simpa only [Set.mem_ofPred_eq, exchange_add_comm (by omega : 1 ≤ α i)] using h1
  · simpa only [Set.mem_ofPred_eq, exchange_add_comm (by omega : 1 ≤ β j)] using h2

/-! ### Adding shifted vectors -/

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
