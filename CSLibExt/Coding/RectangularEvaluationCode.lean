/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
import Mathlib.Tactic

/-!
# Rectangular bivariate Reed–Solomon evaluation

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§14.4, Exercise 14.1(2)(a), p. 298; the exercise asks for length, dimension and distance of
bivariate evaluations on S₁×S₂ over F_q; here the coefficient-array code is analyzed over any
field with distinct grid nodes and the same separate degree bounds. -/

namespace Cslib.CodingTheory.RectangularEvaluation

open Module Polynomial Finset

variable {F : Type*} [Field F] {n₁ n₂ k₁ k₂ : ℕ}

private noncomputable def axis {n : ℕ} (x : Fin n → F) (k : ℕ) : (Fin k → F) →ₗ[F] Fin n → F :=
  ((ReedSolomon.encodeLin x).comp (degreeLT F k).subtype).comp (degreeLTEquiv F k).symm.toLinearMap

private lemma axis_apply {n k : ℕ} (x : Fin n → F) (u : Fin k → F) (i : Fin n) :
    axis x k u i = ∑ a, u a * x i ^ a.val := by
  let p := (degreeLTEquiv F k).symm u
  change p.val.eval (x i) = _
  have h := eval_eq_sum_degreeLTEquiv p.property (x i)
  change p.val.eval (x i) = ∑ a, (degreeLTEquiv F k p) a * x i ^ a.val at h
  simpa only [p, LinearEquiv.apply_symm_apply] using h

/-- **Rectangular evaluation encoder.** Let $F$ be a field with $n_1$ first-coordinate and
$n_2$ second-coordinate evaluation points. For natural bounds $k_1,k_2$, a message consists
of coefficients $c_{ab}$ for $0≤a≤k_1$ and $0≤b<k_2$. Evaluate $\sum c_{ab}X^aY^b$ at
each ordered pair of grid points. The encoder is linear over $F$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§14.4, Exercise 14.1(2)(a), p. 298; the exercise asks for length, dimension and distance of
bivariate evaluations on S₁×S₂ over F_q; here the linear encoder sums monomials with X-exponents
0,…,k₁ and Y-exponents 0,…,k₂−1. -/
public noncomputable def encode (x : Fin n₁ → F) (y : Fin n₂ → F) (k₁ k₂ : ℕ) :
    (Fin (k₁ + 1) → Fin k₂ → F) →ₗ[F] (Fin n₁ × Fin n₂ → F) where
  toFun c z := axis x (k₁ + 1) (fun a ↦ axis y k₂ (c a) z.2) z.1
  map_add' c d := by
    funext z
    change axis x _ (fun a ↦ axis y _ (c a + d a) z.2) z.1 = _
    simp only [map_add, Pi.add_apply]
    exact congrFun ((axis x _).map_add (fun a ↦ axis y _ (c a) z.2) (fun a ↦ axis y _ (d a) z.2)) _
  map_smul' t c := by
    funext z
    change axis x _ (fun a ↦ axis y _ (t • c a) z.2) z.1 = _
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    exact congrFun ((axis x _).map_smul t (fun a ↦ axis y _ (c a) z.2)) _

/-- **Evaluation of a coefficient array.** Over a field, with any two lists of grid points,
the symbol at $(i,j)$ is the sum of $c_{ab}x_i^a y_j^b$ for $a≤k_1$ and $b<k_2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§14.4, Exercise 14.1(2)(a), p. 298; the exercise asks for length, dimension and distance of
bivariate evaluations on S₁×S₂ over F_q; here the symbol formula is proved for any two node
lists; it does not require distinctness for evaluation itself. -/
public theorem encode_apply (x : Fin n₁ → F) (y : Fin n₂ → F)
    (c : Fin (k₁ + 1) → Fin k₂ → F) (i : Fin n₁) (j : Fin n₂) :
    encode x y k₁ k₂ c (i,j) = ∑ a, ∑ b, c a b * x i ^ a.val * y j ^ b.val := by
  change axis x _ _ _ = _
  simp only [axis_apply, sum_mul]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

private lemma axis_weight [DecidableEq F] {n k : ℕ} (x : Fin n → F) (hx : Function.Injective x)
    (hk : k ≤ n) (v : Fin k → F) (hv : v ≠ 0) : n - k + 1 ≤ hammingNorm (axis x k v) := by
  let p := (degreeLTEquiv F k).symm v
  have hn : p.val ≠ 0 := fun h ↦ (degreeLTEquiv F k).symm.map_ne_zero_iff.mpr hv (Subtype.ext h)
  exact ReedSolomon.le_hammingNorm_encode hx hk hn (mem_degreeLT.mp p.property)

private lemma encode_weight [DecidableEq F] {x : Fin n₁ → F} {y : Fin n₂ → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hk : k₁ < n₁) (hl : k₂ ≤ n₂)
    {c : Fin (k₁ + 1) → Fin k₂ → F} (hc : c ≠ 0) :
    (n₁ - k₁) * (n₂ - k₂ + 1) ≤ hammingNorm (encode x y k₁ k₂ c) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hc
  let V (j : Fin n₂) (b : Fin (k₁+1)) := axis y k₂ (c b) j
  let S := univ.filter fun j ↦ V j a ≠ 0
  have hs : n₂ - k₂ + 1 ≤ S.card := axis_weight y hy hl (c a) ha
  have hw (j : Fin n₂) (hj : j ∈ S) : n₁ - k₁ ≤ hammingNorm (axis x (k₁+1) (V j)) := by
    have hv : V j ≠ 0 := fun he ↦ (mem_filter.mp hj).2 (congrFun he a)
    exact (show n₁ - k₁ = n₁ - (k₁+1) + 1 by omega) ▸ axis_weight x hx hk _ hv
  have he : hammingNorm (encode x y k₁ k₂ c) = ∑ j, hammingNorm (axis x (k₁+1) (V j)) := by
    simp only [hammingNorm, card_filter, Fintype.sum_prod_type]
    rw [sum_comm]; rfl
  calc
    _ ≤ (n₁ - k₁) * S.card := Nat.mul_le_mul_left _ hs
    _ = ∑ _j ∈ S, (n₁ - k₁) := by simp [Nat.mul_comm]
    _ ≤ ∑ j ∈ S, hammingNorm (axis x (k₁+1) (V j)) := sum_le_sum hw
    _ ≤ _ := he ▸ sum_le_sum_of_subset_of_nonneg (subset_univ S) (by simp)

/-- **Minimum word from prescribed root rows and columns.** Over a field with decidable
equality let $x_i$ and $y_j$ be two lists of distinct nodes. Choose $k_1<n_1$ rows $I$ and
$k_2-1$ columns $J$ with $1≤k_2≤n_2$. The product of the linear factors at the selected
first-coordinate roots times the product at the selected second-coordinate roots gives a
word in the rectangular code, of weight exactly $(n_1-k_1)(n_2-k_2+1)$. All differences
here are nonnegative.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§14.4, Exercise 14.1(2)(a), p. 298; the exercise asks for length, dimension and distance of
bivariate evaluations on S₁×S₂ over F_q; here products of prescribed row and column factors
attain weight (n₁−k₁)(n₂−k₂+1) on distinct nodes. -/
public theorem product_word {x : Fin n₁ → F} {y : Fin n₂ → F} [DecidableEq F]
    (hx : Function.Injective x) (hy : Function.Injective y) (hk : k₁ < n₁) (hl₀ : 0 < k₂)
    (hl : k₂ ≤ n₂) (I : Finset (Fin n₁)) (J : Finset (Fin n₂)) (hI : I.card = k₁)
    (hJ : J.card = k₂ - 1) :
    let w := fun z : Fin n₁ × Fin n₂ ↦
      (∏ i ∈ I, (x z.1 - x i)) * ∏ j ∈ J, (y z.2 - y j)
    w ∈ (encode x y k₁ k₂).range ∧ hammingNorm w = (n₁ - k₁) * (n₂ - k₂ + 1) := by
  intro w
  let f := ∏ i ∈ I, (X - C (x i))
  let g := ∏ j ∈ J, (X - C (y j))
  have degroot {ι : Type} (S : Finset ι) (z : ι → F) :
      (∏ i ∈ S, (X - C (z i))).degree = (↑S.card : WithBot ℕ) := by
    rw [degree_eq_natDegree (monic_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (z i))).ne_zero,
      natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (z i))]; simp
  have hf : f ∈ degreeLT F (k₁+1) := mem_degreeLT.mpr (by
    dsimp only [f]; rw [degroot I x, hI]; exact_mod_cast Nat.lt_succ_self k₁)
  have hg : g ∈ degreeLT F k₂ := mem_degreeLT.mpr (by
    dsimp only [g]; rw [degroot J y, hJ]; exact_mod_cast Nat.sub_lt hl₀ (by decide : 0 < 1))
  let u := degreeLTEquiv F _ ⟨f, hf⟩
  let v := degreeLTEquiv F _ ⟨g, hg⟩
  constructor
  · refine ⟨fun a ↦ u a • v, ?_⟩
    funext z
    change axis x _ (fun a ↦ axis y _ (u a • v) z.2) z.1 = _
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm (u _) _]
    change axis x _ ((axis y k₂ v z.2) • u) z.1 = _
    rw [map_smul]; change axis y k₂ v z.2 * axis x (k₁+1) u z.1 = _
    have ax : axis x (k₁+1) u z.1 = f.eval (x z.1) := by
      simp [axis, u, ReedSolomon.encodeLin, ReedSolomon.encode]
    have ay : axis y k₂ v z.2 = g.eval (y z.2) := by
      simp [axis, v, ReedSolomon.encodeLin, ReedSolomon.encode]
    rw [ax, ay, mul_comm]; simp [f, g, w, eval_prod]
  · have hset : (univ.filter fun z ↦ w z ≠ 0) = Iᶜ ×ˢ Jᶜ := by
      ext z
      simp only [w, mem_filter, mem_univ, true_and, mul_ne_zero_iff, prod_ne_zero_iff,
        sub_ne_zero, hx.ne_iff, hy.ne_iff, mem_product, mem_compl]
      aesop
    change (univ.filter fun z ↦ w z ≠ 0).card = _
    rw [hset, card_product, card_compl, card_compl, Fintype.card_fin, Fintype.card_fin, hI, hJ]
    congr 1; omega

/-- **Exact rectangular evaluation parameters.** Let $F$ be a field with decidable equality.
Take $n_1$ distinct first-coordinate nodes and $n_2$ distinct second-coordinate nodes, with
$k_1<n_1$ and $0<k_2≤n_2$. Allow degree at most $k_1$ in $X$ but strictly below $k_2$ in $Y$.
Evaluation is injective; the length is $n_1n_2$, the image dimension is $(k_1+1)k_2$, and the
minimum Hamming distance is $(n_1-k_1)(n_2-k_2+1)$. Both subtractions are nonnegative.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§14.4, Exercise 14.1(2)(a), p. 298; the exercise asks for length, dimension and distance of
bivariate evaluations on S₁×S₂ over F_q; here k₁<n₁ and 1≤k₂≤n₂ give length n₁n₂, injectivity,
dimension (k₁+1)k₂ and distance (n₁−k₁)(n₂−k₂+1). -/
public theorem parameters {x : Fin n₁ → F} {y : Fin n₂ → F} [DecidableEq F]
    (hx : Function.Injective x) (hy : Function.Injective y) (hk : k₁ < n₁) (hl₀ : 0 < k₂)
    (hl : k₂ ≤ n₂) :
    let E := encode x y k₁ k₂
    Fintype.card (Fin n₁ × Fin n₂) = n₁ * n₂ ∧ Function.Injective E ∧
      finrank F E.range = (k₁ + 1) * k₂ ∧
      LinearCode.minDist E.range = ((n₁ - k₁) * (n₂ - k₂ + 1) : ℕ) := by
  intro E
  let d := (n₁ - k₁) * (n₂ - k₂ + 1)
  have hd : 0 < d := Nat.mul_pos (Nat.sub_pos_of_lt hk) (Nat.succ_pos _)
  have hw (c) (hc : c ≠ 0) : d ≤ hammingNorm (E c) := encode_weight hx hy hk hl hc
  have hi : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra hn
    have h := hw c hn
    rw [hc, hammingNorm_zero] at h; omega
  refine ⟨by simp, hi, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi_fintype]; simp
  · rw [LinearCode.minDist_eq_minWeight]
    apply le_antisymm
    · obtain ⟨I, _, hI⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n₁))) (n := k₁)
        (by simpa using hk.le)
      obtain ⟨J, _, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n₂))) (n := k₂ - 1)
        (by simp; omega)
      obtain ⟨hc, hwt⟩ := product_word hx hy hk hl₀ hl I J hI hJ
      have hn := hammingNorm_pos_iff.mp (lt_of_lt_of_le hd hwt.ge)
      exact (LinearCode.minWeight_le hc hn).trans_eq (congrArg ((↑) : ℕ → ℕ∞) hwt)
    · apply LinearCode.le_minWeight_iff.mpr
      rintro _ ⟨c, rfl⟩ hn
      exact_mod_cast hw c (fun he ↦ hn (he ▸ map_zero _))

end Cslib.CodingTheory.RectangularEvaluation
