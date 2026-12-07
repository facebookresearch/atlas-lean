/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ChowLiu

/-!
# Laws of a dependence forest with prescribed pair tables

A dependence forest `τ` on finitely many variables `X_i`, `i ∈ ι`, with values in finite types
`α i`, gives each variable at most one parent (`InformationTheory.DependenceForest`). Given a law
`μ i` of each variable and, for each edge from a parent `j` to its child `i`, a table `q j i` of
the pair `(X_j, X_i)`, the Bayesian-network product
`P(x) = ∏_i P(x_i | x_{j(i)})`, with `P(x_i | x_j) = q j i x_j x_i / μ j x_j` and `μ i x_i` for a
parentless `i`, is `DependenceForest.tableLaw`, defined for any real `μ` and `q`. A quotient by
`0` is `0`; where `μ j x_j = 0`, the row `x_j` of a nonnegative table with marginal `μ j`
vanishes, and so does the product.

## Main results

Let each `μ i` sum to `1`, and let the table of each edge from `j` to `i` be nonnegative with
marginals `μ j` and `μ i`:

* `DependenceForest.sum_tableLaw`: the product sums to `1`;
* `DependenceForest.sum_mul_tableLaw`: its sum over the `x` with `x k = a` is `μ k a`, for every
  variable `k` (in the form `∑_x ψ (x k) * P(x) = ∑_a ψ a * μ k a` for every `ψ`);
* `DependenceForest.sum_mul_tableLaw_of_parent`: its sum over the `x` with `x j = a` and
  `x i = b`, for `j` the parent of `i`, is `q j i a b` (in the same form);
* `DependenceForest.tableLaw_nonneg`: it is nonnegative when the `μ i` are.

So when the `μ i` are probability vectors, the product is a probability law whose marginals are
the `μ i` and whose law on each edge is its table: locally consistent pair tables along a
dependence forest are the pair laws of one joint law. The proof adds the variables one at a time
in order of rank, with a factor `μ i (x i)` for each variable not yet added.

## References

* C. K. Chow and C. N. Liu, "Approximating discrete probability distributions with dependence
  trees", *IEEE Trans. Inform. Theory* 14 (1968), 462–467.
* M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric metabolite
  identification via molecular fingerprints", *Bioinformatics* 34 (2018), i333–i340, Eq. (3).
-/

@[expose] public section

namespace InformationTheory.DependenceForest

open Finset

variable {ι : Type*} {α : ι → Type*}

/-- **Product of pair tables along a dependence forest.** Let `τ` be a dependence forest on a
finite type `ι`, let `α i` be types, and let `μ i : α i → ℝ` and `q j i : α j → α i → ℝ` be real
functions for `i j : ι`. Then `tableLaw τ μ q` is the function `x ↦ ∏_i f_i(x)` of
`x : ∀ i, α i`, where `f_i(x) = μ i (x i)` when `i` has no parent and
`f_i(x) = q j i (x j) (x i) / μ j (x j)` when `j` is the parent of `i`, a quotient by `0` being
`0`.

Source: C. K. Chow and C. N. Liu, "Approximating discrete probability distributions with
dependence trees", IEEE Trans. Inform. Theory 14 (1968), 462–467, whose product of second-order
conditional laws along a dependence tree has this form; M. Ludwig, K. Dührkop and S. Böcker,
"Bayesian networks for mass spectrometric metabolite identification via molecular fingerprints",
Bioinformatics 34 (2018), i333–i340, Eq. (3), which forms it from pair tables given directly. -/
noncomputable def tableLaw [Fintype ι] (τ : DependenceForest ι) (μ : ∀ i, α i → ℝ)
    (q : ∀ j i, α j → α i → ℝ) (x : ∀ i, α i) : ℝ :=
  ∏ i, match τ.parent i with
    | none => μ i (x i)
    | some j => q j i (x j) (x i) / μ j (x j)

-- The factor of variable `i` in `tableLaw`.
private noncomputable def factor (τ : DependenceForest ι) (μ : ∀ i, α i → ℝ)
    (q : ∀ j i, α j → α i → ℝ) (i : ι) (x : ∀ i, α i) : ℝ :=
  match τ.parent i with
    | none => μ i (x i)
    | some j => q j i (x j) (x i) / μ j (x j)

private theorem tableLaw_eq_prod [Fintype ι] (τ : DependenceForest ι) (μ : ∀ i, α i → ℝ)
    (q : ∀ j i, α j → α i → ℝ) (x : ∀ i, α i) :
    τ.tableLaw μ q x = ∏ i, factor τ μ q i x := rfl

private theorem factor_of_none {τ : DependenceForest ι} {μ : ∀ i, α i → ℝ}
    {q : ∀ j i, α j → α i → ℝ} {i : ι} (h : τ.parent i = none) (x : ∀ i, α i) :
    factor τ μ q i x = μ i (x i) := by
  simp [factor, h]

private theorem factor_of_some {τ : DependenceForest ι} {μ : ∀ i, α i → ℝ}
    {q : ∀ j i, α j → α i → ℝ} {i j : ι} (h : τ.parent i = some j) (x : ∀ i, α i) :
    factor τ μ q i x = q j i (x j) (x i) / μ j (x j) := by
  simp [factor, h]

private theorem parent_ne_self {τ : DependenceForest ι} {i j : ι} (h : τ.parent i = some j) :
    j ≠ i := by
  rintro rfl
  exact lt_irrefl _ (τ.rank_lt _ _ h)

section Consistent

variable {τ : DependenceForest ι} {μ : ∀ i, α i → ℝ} {q : ∀ j i, α j → α i → ℝ}

-- The factor of `k` depends on `x` only through `x k` and the coordinate of the parent of `k`.
private theorem factor_update_of_ne [DecidableEq ι] {i k : ι} (hki : k ≠ i)
    (hpk : τ.parent k ≠ some i) (x : ∀ i, α i) (a : α i) :
    factor τ μ q k (Function.update x i a) = factor τ μ q k x := by
  rcases h : τ.parent k with _ | j
  · rw [factor_of_none h, factor_of_none h, Function.update_of_ne hki]
  · have hji : j ≠ i := fun hji ↦ hpk (h.trans (congrArg some hji))
    rw [factor_of_some h, factor_of_some h, Function.update_of_ne hki,
      Function.update_of_ne hji]

-- An edge table vanishes on a row where `μ` of the parent vanishes.
private theorem table_eq_zero_of_left [∀ i, Fintype (α i)]
    (hq0 : ∀ i j, τ.parent i = some j → ∀ a b, 0 ≤ q j i a b)
    (hql : ∀ i j, τ.parent i = some j → ∀ a, ∑ b, q j i a b = μ j a)
    {i j : ι} (h : τ.parent i = some j) {a : α j} (ha : μ j a = 0) (b : α i) :
    q j i a b = 0 :=
  le_antisymm ((single_le_sum (fun b _ ↦ hq0 i j h a b) (mem_univ b)).trans
    ((hql i j h a).trans ha).le) (hq0 i j h a b)

-- The factor of `i` vanishes where `μ i (x i)` does.
private theorem factor_eq_zero_of_eq_zero [∀ i, Fintype (α i)]
    (hq0 : ∀ i j, τ.parent i = some j → ∀ a b, 0 ≤ q j i a b)
    (hqr : ∀ i j, τ.parent i = some j → ∀ b, ∑ a, q j i a b = μ i b)
    {i : ι} {x : ∀ i, α i} (hx : μ i (x i) = 0) : factor τ μ q i x = 0 := by
  rcases h : τ.parent i with _ | j
  · rw [factor_of_none h, hx]
  · have hzero : q j i (x j) (x i) = 0 :=
      le_antisymm ((single_le_sum (fun a _ ↦ hq0 i j h a (x i)) (mem_univ (x j))).trans
        ((hqr i j h (x i)).trans hx).le) (hq0 i j h _ _)
    rw [factor_of_some h, hzero, zero_div]

-- `q j i a b / μ j a * μ j a = q j i a b`, also where `μ j a = 0`.
private theorem table_div_mul [∀ i, Fintype (α i)]
    (hq0 : ∀ i j, τ.parent i = some j → ∀ a b, 0 ≤ q j i a b)
    (hql : ∀ i j, τ.parent i = some j → ∀ a, ∑ b, q j i a b = μ j a)
    {i j : ι} (h : τ.parent i = some j) (a : α j) (b : α i) :
    q j i a b / μ j a * μ j a = q j i a b := by
  by_cases ha : μ j a = 0
  · rw [table_eq_zero_of_left hq0 hql h ha b, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ ha

-- Summing out the coordinate `w`: two sums agree when the first factor ignores `x w` and, wherever
-- it does not vanish, the second factors have the same sum over the values of `x w`.
private theorem sum_mul_eq_sum_mul [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)] (w : ι)
    {R H₁ H₂ : (∀ i, α i) → ℝ} (hR : ∀ x a, R (Function.update x w a) = R x)
    (hH : ∀ x, R x ≠ 0 →
      ∑ a, H₁ (Function.update x w a) = ∑ a, H₂ (Function.update x w a)) :
    ∑ x, R x * H₁ x = ∑ x, R x * H₂ x := by
  set e := Equiv.piSplitAt w α
  have hsplit : ∀ H : (∀ i, α i) → ℝ,
      ∑ x, R x * H x = ∑ z, ∑ a, R (e.symm (a, z)) * H (e.symm (a, z)) := by
    intro H
    rw [← Fintype.sum_equiv e.symm (fun y ↦ R (e.symm y) * H (e.symm y)) _ (fun _ ↦ rfl),
      Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsplit H₁, hsplit H₂]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rcases isEmpty_or_nonempty (α w) with hw | ⟨⟨a₀⟩⟩
  · simp [Finset.univ_eq_empty]
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀, e.symm (a₀, z) = x₀ := ⟨_, rfl⟩
    have hupd : ∀ a, e.symm (a, z) = Function.update x₀ w a := by
      intro a
      apply e.injective
      rw [e.apply_symm_apply]
      refine Prod.ext (by simp [e]) (funext fun j ↦ ?_)
      have hz := congrFun (congrArg Prod.snd (e.apply_symm_apply (a₀, z))) j
      rw [hx₀] at hz
      simp only [e, Equiv.piSplitAt_apply] at hz ⊢
      rw [Function.update_of_ne j.2, hz]
    simp only [hupd, hR, ← Finset.mul_sum]
    by_cases h0 : R x₀ = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [hH _ h0]

-- The product of the factors of the variables in `S` and of `μ i (x i)` for the other variables.
private noncomputable def padded [DecidableEq ι] [Fintype ι] (τ : DependenceForest ι)
    (μ : ∀ i, α i → ℝ) (q : ∀ j i, α j → α i → ℝ) (S : Finset ι) (x : ∀ i, α i) : ℝ :=
  (∏ i ∈ S, factor τ μ q i x) * ∏ i ∈ Sᶜ, μ i (x i)

-- Adding a variable `w` to a parent-closed set `S`: a sum against `padded` of `insert w S` is a
-- sum against `padded` of `S`, with the factor of `w` summed over the values of `x w`.
private theorem sum_padded_insert [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)]
    (hμ1 : ∀ i, ∑ a, μ i a = 1) {S : Finset ι} (hS : ∀ k ∈ S, ∀ j, τ.parent k = some j → j ∈ S)
    {w : ι} (hwS : w ∉ S) (Φ : (∀ i, α i) → α w → ℝ)
    (hΦ : ∀ x a, Φ (Function.update x w a) = Φ x) :
    ∑ x, Φ x (x w) * padded τ μ q (insert w S) x =
      ∑ x, (∑ b, Φ x b * factor τ μ q w (Function.update x w b)) * padded τ μ q S x := by
  set R : (∀ i, α i) → ℝ := fun x ↦ (∏ i ∈ S, factor τ μ q i x) * ∏ i ∈ (insert w S)ᶜ, μ i (x i)
  have hins : ∀ x, padded τ μ q (insert w S) x = factor τ μ q w x * R x := by
    intro x
    simp only [padded, R, prod_insert hwS]
    ring
  have hold : ∀ x, padded τ μ q S x = μ w (x w) * R x := by
    intro x
    simp only [padded, R, compl_insert]
    rw [← mul_prod_erase Sᶜ (fun i ↦ μ i (x i)) (mem_compl.2 hwS)]
    ring
  have hR : ∀ x a, R (Function.update x w a) = R x := by
    intro x a
    simp only [R]
    congr 1
    · refine prod_congr rfl fun i hi ↦
        factor_update_of_ne (fun h : i = w ↦ hwS (h ▸ hi)) (fun h ↦ hwS (hS i hi w h)) x a
    · refine prod_congr rfl fun i hi ↦ ?_
      have hiw : i ≠ w := fun h ↦ by simp [h] at hi
      rw [Function.update_of_ne hiw]
  set γ : (∀ i, α i) → ℝ := fun x ↦ ∑ b, Φ x b * factor τ μ q w (Function.update x w b)
  have hγ : ∀ x a, γ (Function.update x w a) = γ x := by
    intro x a
    simp only [γ, hΦ, Function.update_idem]
  calc ∑ x, Φ x (x w) * padded τ μ q (insert w S) x
      = ∑ x, R x * (Φ x (x w) * factor τ μ q w x) :=
        sum_congr rfl fun x _ ↦ by rw [hins]; ring
    _ = ∑ x, R x * (μ w (x w) * γ x) := by
        refine sum_mul_eq_sum_mul w hR fun x _ ↦ ?_
        simp only [Function.update_self, hΦ, hγ, ← sum_mul, hμ1, one_mul, γ]
    _ = ∑ x, γ x * padded τ μ q S x := sum_congr rfl fun x _ ↦ by rw [hold]; ring

-- The sums of `padded` over a parent-closed set `S`: it sums to `1`, its sums over the values of
-- `x k`, for `k ∈ S`, are given by `μ k`, and those over the pair of an edge into `S` by its table.
private theorem padded_spec [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)]
    (hμ1 : ∀ i, ∑ a, μ i a = 1) (hq0 : ∀ i j, τ.parent i = some j → ∀ a b, 0 ≤ q j i a b)
    (hql : ∀ i j, τ.parent i = some j → ∀ a, ∑ b, q j i a b = μ j a)
    (hqr : ∀ i j, τ.parent i = some j → ∀ b, ∑ a, q j i a b = μ i b) :
    ∀ (n : ℕ) (S : Finset ι), S.card = n → (∀ k ∈ S, ∀ j, τ.parent k = some j → j ∈ S) →
      ∑ x, padded τ μ q S x = 1 ∧
      (∀ k ∈ S, ∀ ψ : α k → ℝ, ∑ x, ψ (x k) * padded τ μ q S x = ∑ a, ψ a * μ k a) ∧
      (∀ k ∈ S, ∀ j, τ.parent k = some j → ∀ ψ : α j → α k → ℝ,
        ∑ x, ψ (x j) (x k) * padded τ μ q S x = ∑ a, ∑ b, ψ a b * q j k a b) := by
  intro n
  induction n with
  | zero =>
    intro S hS _
    obtain rfl := Finset.card_eq_zero.mp hS
    refine ⟨?_, by simp, by simp⟩
    simp only [padded, prod_empty, one_mul, compl_empty]
    rw [← Fintype.prod_sum (fun i a ↦ μ i a)]
    exact prod_eq_one fun i _ ↦ hμ1 i
  | succ n ih =>
    intro S hS hclosed
    obtain ⟨w, hwS, hwmax⟩ :=
      Finset.exists_max_image S τ.rank (Finset.card_pos.mp (hS ▸ Nat.succ_pos n))
    have hwT : w ∉ S.erase w := Finset.notMem_erase w S
    have hchild : ∀ k ∈ S, τ.parent k ≠ some w := fun k hk h ↦
      absurd (hwmax k hk) (not_le.mpr (τ.rank_lt k w h))
    have hTclosed : ∀ k ∈ S.erase w, ∀ j, τ.parent k = some j → j ∈ S.erase w := by
      intro k hk j hj
      refine Finset.mem_erase.mpr ⟨?_, hclosed k (Finset.mem_of_mem_erase hk) j hj⟩
      rintro rfl
      exact hchild k (Finset.mem_of_mem_erase hk) hj
    have hpw : ∀ j, τ.parent w = some j → j ∈ S.erase w := fun j hj ↦
      Finset.mem_erase.mpr ⟨parent_ne_self hj, hclosed w hwS j hj⟩
    obtain ⟨ih0, ih1, ih2⟩ :=
      ih (S.erase w) (by rw [Finset.card_erase_of_mem hwS, hS]; rfl) hTclosed
    have hinsert : ∀ Φ : (∀ i, α i) → α w → ℝ, (∀ x a, Φ (Function.update x w a) = Φ x) →
        ∑ x, Φ x (x w) * padded τ μ q S x = ∑ x, (∑ b, Φ x b * factor τ μ q w
          (Function.update x w b)) * padded τ μ q (S.erase w) x := by
      intro Φ hΦ
      have := sum_padded_insert (q := q) hμ1 hTclosed hwT Φ hΦ
      rwa [Finset.insert_erase hwS] at this
    -- The factor of `w` sums to `1` over the values of `x w` wherever `padded` of `S.erase w` does
    -- not vanish.
    have hmass : ∀ x, (∑ b, factor τ μ q w (Function.update x w b)) * padded τ μ q (S.erase w) x =
        padded τ μ q (S.erase w) x := by
      intro x
      rcases h : τ.parent w with _ | j
      · simp only [factor_of_none h, Function.update_self, hμ1, one_mul]
      · simp only [factor_of_some h, Function.update_self,
          Function.update_of_ne (parent_ne_self h), ← sum_div, hql w j h]
        by_cases h0 : μ j (x j) = 0
        · have hzero : padded τ μ q (S.erase w) x = 0 := by
            rw [padded, prod_eq_zero (hpw j h) (factor_eq_zero_of_eq_zero hq0 hqr h0), zero_mul]
          rw [hzero, mul_zero]
        · rw [div_self h0, one_mul]
    -- Sums against functions that ignore `x w` do not change.
    have htransfer : ∀ F : (∀ i, α i) → ℝ, (∀ x a, F (Function.update x w a) = F x) →
        ∑ x, F x * padded τ μ q S x = ∑ x, F x * padded τ μ q (S.erase w) x := by
      intro F hF
      rw [hinsert (fun x _ ↦ F x) fun x a ↦ funext fun _ ↦ hF x a]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← mul_sum, mul_assoc, hmass]
    -- The sums over the values of `x w`, and over those of the edge into `w`, come from the sums
    -- over the values of the parent of `w`.
    have hw1 : ∀ ψ : α w → ℝ, ∑ x, ψ (x w) * padded τ μ q S x = ∑ a, ψ a * μ w a := by
      intro ψ
      rw [hinsert (fun _ b ↦ ψ b) fun _ _ ↦ rfl]
      rcases h : τ.parent w with _ | j
      · simp only [factor_of_none h, Function.update_self]
        rw [← mul_sum, ih0, mul_one]
      · have hjw := parent_ne_self h
        simp only [factor_of_some h, Function.update_self, Function.update_of_ne hjw]
        rw [ih1 j (hpw j h) fun a ↦ ∑ b, ψ b * (q j w a b / μ j a)]
        simp only [sum_mul, mul_assoc, table_div_mul hq0 hql h]
        rw [sum_comm]
        simp only [← mul_sum, hqr w j h]
    have hw2 : ∀ j, τ.parent w = some j → ∀ ψ : α j → α w → ℝ,
        ∑ x, ψ (x j) (x w) * padded τ μ q S x = ∑ a, ∑ b, ψ a b * q j w a b := by
      intro j h ψ
      have hjw := parent_ne_self h
      rw [hinsert (fun x b ↦ ψ (x j) b) fun x a ↦ by rw [Function.update_of_ne hjw]]
      simp only [factor_of_some h, Function.update_self, Function.update_of_ne hjw]
      rw [ih1 j (hpw j h) fun a ↦ ∑ b, ψ a b * (q j w a b / μ j a)]
      simp only [sum_mul, mul_assoc, table_div_mul hq0 hql h]
    refine ⟨?_, fun k hk ψ ↦ ?_, fun k hk j hj ψ ↦ ?_⟩
    · simpa [ih0] using htransfer (fun _ ↦ 1) fun _ _ ↦ rfl
    · by_cases hkw : k = w
      · subst hkw
        exact hw1 ψ
      · have hkT : k ∈ S.erase w := Finset.mem_erase.mpr ⟨hkw, hk⟩
        rw [htransfer _ fun x a ↦ by rw [Function.update_of_ne hkw], ih1 k hkT]
    · by_cases hkw : k = w
      · subst hkw
        exact hw2 j hj ψ
      · have hkT : k ∈ S.erase w := Finset.mem_erase.mpr ⟨hkw, hk⟩
        have hjw : j ≠ w := Finset.ne_of_mem_erase (hTclosed k hkT j hj)
        rw [htransfer _ fun x a ↦ by rw [Function.update_of_ne hkw, Function.update_of_ne hjw],
          ih2 k hkT j hj]

private theorem padded_univ [DecidableEq ι] [Fintype ι] (x : ∀ i, α i) :
    padded τ μ q univ x = τ.tableLaw μ q x := by
  simp [padded, tableLaw_eq_prod]

end Consistent

section Marginals

variable [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)] {τ : DependenceForest ι}
  {μ : ∀ i, α i → ℝ} {q : ∀ j i, α j → α i → ℝ}

omit [DecidableEq ι] [∀ i, Fintype (α i)] in
/-- **Nonnegativity of the product of pair tables along a dependence forest.** Let `τ` be a
dependence forest on a finite type `ι`, let `α i` be types, and let `μ i : α i → ℝ` and
`q j i : α j → α i → ℝ` be real functions with `0 ≤ μ i a` for all `i` and `a`, and
`0 ≤ q j i a b` for all `a` and `b` whenever `j` is the parent of `i`. Then
`0 ≤ τ.tableLaw μ q x` for every `x : ∀ i, α i`.

Source: C. K. Chow and C. N. Liu, "Approximating discrete probability distributions with
dependence trees", IEEE Trans. Inform. Theory 14 (1968), 462–467, form this product along a
dependence tree from the second-order marginals of a joint law, as an approximating
distribution; M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric
metabolite identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340,
Eq. (3), form it from pair tables given directly. Neither states this bound for arbitrary
nonnegative functions. -/
theorem tableLaw_nonneg (hμ0 : ∀ i a, 0 ≤ μ i a)
    (hq0 : ∀ i j, τ.parent i = some j → ∀ a b, 0 ≤ q j i a b) (x : ∀ i, α i) :
    0 ≤ τ.tableLaw μ q x := by
  refine prod_nonneg fun i _ ↦ ?_
  rcases h : τ.parent i with _ | j
  · simpa [h] using hμ0 i (x i)
  · simpa [h] using div_nonneg (hq0 i j h (x j) (x i)) (hμ0 j (x j))

/-- **Total mass of the product of pair tables along a dependence forest.** Let `τ` be a dependence
forest on a finite type `ι`, let `α i` be finite types, and let `μ i : α i → ℝ` and
`q j i : α j → α i → ℝ` be real functions such that `∑_a μ i a = 1` for every `i` and, whenever `j`
is the parent of `i`, `0 ≤ q j i a b` for all `a` and `b`, `∑_b q j i a b = μ j a` for every `a` and
`∑_a q j i a b = μ i b` for every `b`. Then `∑_x τ.tableLaw μ q x = 1`, the sum over `x : ∀ i, α i`.
The `μ i` need not be nonnegative.

Source: C. K. Chow and C. N. Liu, "Approximating discrete probability distributions with
dependence trees", IEEE Trans. Inform. Theory 14 (1968), 462–467, form this product along a
dependence tree from the second-order marginals of a joint law, as an approximating
distribution; M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric
metabolite identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340,
Eq. (3), form it from pair tables given directly and use it as the joint law of a tree network.
Neither states this result for arbitrary tables with consistent marginals. -/
theorem sum_tableLaw (hμ1 : ∀ i, ∑ a, μ i a = 1)
    (hq0 : ∀ i j, τ.parent i = some j → ∀ a b, 0 ≤ q j i a b)
    (hql : ∀ i j, τ.parent i = some j → ∀ a, ∑ b, q j i a b = μ j a)
    (hqr : ∀ i j, τ.parent i = some j → ∀ b, ∑ a, q j i a b = μ i b) :
    ∑ x, τ.tableLaw μ q x = 1 := by
  simpa [padded_univ] using
    (padded_spec hμ1 hq0 hql hqr _ univ rfl fun _ _ _ _ ↦ mem_univ _).1

/-- **Marginals of the product of pair tables along a dependence forest.** Let `τ` be a dependence
forest on a finite type `ι`, let `α i` be finite types, and let `μ i : α i → ℝ` and
`q j i : α j → α i → ℝ` be real functions such that `∑_a μ i a = 1` for every `i` and, whenever `j`
is the parent of `i`, `0 ≤ q j i a b` for all `a` and `b`, `∑_b q j i a b = μ j a` for every `a` and
`∑_a q j i a b = μ i b` for every `b`. Then for every `k : ι` and every `ψ : α k → ℝ`,
`∑_x ψ (x k) * τ.tableLaw μ q x = ∑_a ψ a * μ k a`, the sum over `x : ∀ i, α i`. For `ψ` the
indicator of a value `a`, the sum of `τ.tableLaw μ q x` over the `x` with `x k = a` is `μ k a`.

Source: C. K. Chow and C. N. Liu, "Approximating discrete probability distributions with
dependence trees", IEEE Trans. Inform. Theory 14 (1968), 462–467, form this product along a
dependence tree from the second-order marginals of a joint law, as an approximating
distribution; M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric
metabolite identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340,
Eq. (3), form it from pair tables given directly and use it as the joint law of a tree network.
Neither states this result for arbitrary tables with consistent marginals. -/
theorem sum_mul_tableLaw (hμ1 : ∀ i, ∑ a, μ i a = 1)
    (hq0 : ∀ i j, τ.parent i = some j → ∀ a b, 0 ≤ q j i a b)
    (hql : ∀ i j, τ.parent i = some j → ∀ a, ∑ b, q j i a b = μ j a)
    (hqr : ∀ i j, τ.parent i = some j → ∀ b, ∑ a, q j i a b = μ i b) (k : ι) (ψ : α k → ℝ) :
    ∑ x, ψ (x k) * τ.tableLaw μ q x = ∑ a, ψ a * μ k a := by
  simpa [padded_univ] using
    (padded_spec hμ1 hq0 hql hqr _ univ rfl fun _ _ _ _ ↦ mem_univ _).2.1 k (mem_univ k) ψ

/-- **Edge marginals of the product of pair tables along a dependence forest.** Let `τ` be a
dependence forest on a finite type `ι`, let `α i` be finite types, and let `μ i : α i → ℝ` and
`q j i : α j → α i → ℝ` be real functions such that `∑_a μ i a = 1` for every `i` and, whenever `j`
is the parent of `i`, `0 ≤ q j i a b` for all `a` and `b`, `∑_b q j i a b = μ j a` for every `a` and
`∑_a q j i a b = μ i b` for every `b`. Then for `j` the parent of `i` and every `ψ : α j → α i → ℝ`,
`∑_x ψ (x j) (x i) * τ.tableLaw μ q x = ∑_a ∑_b ψ a b * q j i a b`, the sum over `x : ∀ i, α i`. For
`ψ` the indicator of a pair of values `(a, b)`, the sum of `τ.tableLaw μ q x` over the `x` with
`x j = a` and `x i = b` is `q j i a b`.

Source: C. K. Chow and C. N. Liu, "Approximating discrete probability distributions with
dependence trees", IEEE Trans. Inform. Theory 14 (1968), 462–467, form this product along a
dependence tree from the second-order marginals of a joint law, as an approximating
distribution; M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric
metabolite identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340,
Eq. (3), form it from pair tables given directly and use it as the joint law of a tree network.
Neither states this result for arbitrary tables with consistent marginals. -/
theorem sum_mul_tableLaw_of_parent (hμ1 : ∀ i, ∑ a, μ i a = 1)
    (hq0 : ∀ i j, τ.parent i = some j → ∀ a b, 0 ≤ q j i a b)
    (hql : ∀ i j, τ.parent i = some j → ∀ a, ∑ b, q j i a b = μ j a)
    (hqr : ∀ i j, τ.parent i = some j → ∀ b, ∑ a, q j i a b = μ i b) {i j : ι}
    (h : τ.parent i = some j) (ψ : α j → α i → ℝ) :
    ∑ x, ψ (x j) (x i) * τ.tableLaw μ q x = ∑ a, ∑ b, ψ a b * q j i a b := by
  simpa [padded_univ] using
    (padded_spec hμ1 hq0 hql hqr _ univ rfl fun _ _ _ _ ↦ mem_univ _).2.2 i (mem_univ i) j h ψ

end Marginals

end InformationTheory.DependenceForest
