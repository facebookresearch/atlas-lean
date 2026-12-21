/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.GuruswamiSudan
import CSLibExt.Coding.BivariateInterpolation
import Mathlib.Data.Nat.Sqrt

/-!
# Interpolation with soft symbol weights for Reed–Solomon words

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.3, Eq. (12.18) and Theorem 12.3.1, p. 260. The theorem states
an algorithm for positive integer symbol weights, with runtime polynomial in length and total
weight. Here interpolation and an exact finite list are proved for nonnegative weights at
distinct nodes, without a time bound.
-/

public section

namespace Cslib.CodingTheory.GuruswamiSudan

open Polynomial Finset

variable {F : Type*} [Field F] {n w D k : ℕ}

private noncomputable def assemble (T : Finset (ℕ × ℕ)) : (T → F) →ₗ[F] F[X][X] where
  toFun c := ∑ u : T, monomial u.val.2 (monomial u.val.1 (c u))
  map_add' c d := by simp [sum_add_distrib]
  map_smul' r c := by simp only [Pi.smul_apply, smul_sum, smul_monomial, RingHom.id_apply]

private lemma assembled_coeff {T : Finset (ℕ × ℕ)} (c : T → F) (i j : ℕ) :
    ((assemble T c).coeff j).coeff i = ∑ u : T, if u.val = (i,j) then c u else 0 := by
  change ((∑ u : T, monomial u.val.2 (monomial u.val.1 (c u))).coeff j).coeff i = _
  rw [finsetSum_coeff, finsetSum_coeff]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases hx : u.val.1 = i <;> by_cases hy : u.val.2 = j <;>
    simp [coeff_monomial, Prod.ext_iff, hx, hy]

private lemma score_forces_root {α : Fin n → F} (hα : Function.Injective α) (M : Fin n → F → ℕ)
    {Q : F[X][X]} (hd : WeightedDegLE w D Q) (hm : ∀ i b, HasRootMult Q (α i) b (M i b))
    {P : F[X]} (hP : P.natDegree ≤ w) (hS : D < ∑ i, M i (P.eval (α i))) : Q.eval P = 0 := by
  by_contra hne
  let r (i : Fin n) := M i (P.eval (α i))
  have hdiv : (∏ i, (X - C (α i)) ^ r i) ∣ Q.eval P := prod_dvd_of_coprime
    (fun i _ j _ hij ↦ ((pairwise_coprime_X_sub_C hα) hij).pow)
    (fun i _ ↦ pow_dvd_eval_of_hasRootMult (hm i _) rfl)
  have hle := (natDegree_le_of_dvd hdiv hne).trans (natDegree_eval_le hd hP)
  rw [natDegree_prod_of_monic _ _ (fun i _ ↦ (monic_X_sub_C (α i)).pow _)] at hle
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, r] at hle
  exact (not_lt_of_ge hle) hS

/-- **Interpolation with individual multiplicities.** Let $F$ be a finite field, let
$\alpha_1,\ldots,\alpha_n$ be distinct field elements, and assign each index–symbol pair $(i,b)$
a natural multiplicity $M_{i,b}$. Fix natural numbers $w,D$. Count the pairs $0\le u,v\le D$
with $u+wv\le D$. If this count exceeds $\sum_{i,b}\binom{M_{i,b}+1}{2}$, there is a nonzero
$Q(X,Y)$ supported on monomials of weight at most $D$, where $X^uY^v$ has weight $u+wv$.
At $(\alpha_i,b)$ it lies in the $M_{i,b}$-th power of the point ideal. Furthermore, $Y-P(X)$
divides $Q$ whenever $P\in F[X]$ has natural degree at most $w$ and its score
$\sum_i M_{i,P(\alpha_i)}$ exceeds $D$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.3, (12.18) and Theorem 12.3.1, p. 260. This is the
finite-count interpolation step, allowing zero multiplicities. -/
theorem exists_soft_interpolant [Fintype F] {α : Fin n → F} (hα : Function.Injective α)
    (M : Fin n → F → ℕ) (w D : ℕ) (hcost : (∑ i, ∑ b, (M i b + 1).choose 2) <
      ((range (D + 1) ×ˢ range (D + 1)).filter fun z : ℕ × ℕ ↦ z.1 + w * z.2 ≤ D).card) :
    ∃ Q : F[X][X], Q ≠ 0 ∧ WeightedDegLE w D Q ∧ (∀ i b, HasRootMult Q (α i) b (M i b)) ∧
      ∀ P : F[X], P.natDegree ≤ w → D < ∑ i, M i (P.eval (α i)) → X - C P ∣ Q := by
  classical
  let T := ((range (D+1) ×ˢ range (D+1)).filter fun z : ℕ × ℕ ↦ z.1 + w * z.2 ≤ D)
  let I := (z : Fin n × F) × ↥(lowMonomials (M z.1 z.2))
  let L : (T → F) →ₗ[F] (I → F) := LinearMap.pi fun u ↦ (lcoeff F u.2.val.2.1) ∘ₗ
    ((lcoeff F[X] u.2.val.2.2).restrictScalars F) ∘ₗ
    (shift (α u.1.1) u.1.2).toLinearMap ∘ₗ assemble T
  have hlt : Module.finrank F (I → F) < Module.finrank F (T → F) := by
    simp only [I, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Fintype.card_coe,
      Fintype.sum_prod_type, card_lowMonomials]
    simpa only [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (M _ _ + 1)] using hcost
  obtain ⟨c, hc, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt)
  have hQ : assemble T c ≠ 0 := by
    intro hzero
    apply hn
    funext z
    have h := assembled_coeff c z.val.1 z.val.2
    rw [hzero] at h
    simpa only [Prod.mk.eta, Subtype.val_inj, sum_ite_eq', mem_univ, ite_true, coeff_zero,
      Pi.zero_apply] using h.symm
  have hd : WeightedDegLE w D (assemble T c) := by
    intro j i hne
    rw [assembled_coeff] at hne
    obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hz with heq
    · have hh := (mem_filter.mp z.property).2
      simpa only [heq] using hh
    · exact (hz rfl).elim
  have hm (i : Fin n) (b : F) : HasRootMult (assemble T c) (α i) b (M i b) := by
    apply hasRootMult_of_coeff
    intro u v huv
    let z : I := ⟨(i,b), ⟨⟨u+v, (u,v)⟩, by simp [lowMonomials, mem_sigma, mem_antidiagonal, huv]⟩⟩
    exact congrFun (LinearMap.mem_ker.mp hc) z
  exact ⟨_, hQ, hd, hm, fun P hP hS ↦ dvd_iff_isRoot.mpr (score_forces_root hα M hd hm hP hS)⟩

omit [Field F] in
private lemma twice_scaled_cost [Fintype F] (M : Fin n → F → ℕ) (a : ℕ) :
    2 * (∑ i, ∑ b, (a*M i b + 1).choose 2) =
      a^2 * (∑ i, ∑ b, (M i b)^2) + a * (∑ i, ∑ b, M i b) := by
  have h (v : ℕ) : 2 * (v+1).choose 2 = v * (v+1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (v+1)]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self v).two_dvd
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [h]; ring

private lemma scaled_gap (w U V : ℕ) :
    let a := w*U + 2
    let t := (w*V).sqrt + 1
    let D := a*t - 1
    w*(a^2*V + a*U) < D*(D+2) := by
  intro a t D
  have ht : w*V + 1 ≤ t^2 := Nat.lt_succ_sqrt' (w*V)
  have hgap := Nat.mul_le_mul_left (a^2) ht
  have h₁ : 2 ≤ a := by dsimp [a]; omega
  have h₂ : a*(w*U) + 2*a = a^2 := by dsimp [a]; ring
  have hd : D + 1 = a*t := Nat.sub_add_cancel (show 0 < a*t by dsimp [a,t]; positivity)
  have hh := congrArg (fun v : ℕ ↦ v*v) hd
  nlinarith only [hgap, h₁, h₂, hh]

/-- **Soft-decision Reed–Solomon candidate list.** Let $F$ be a finite field, choose $n$ distinct
nodes $\alpha_i\in F$, and fix a positive message dimension parameter $k$. For each index $i$ and
symbol $b\in F$, let $M_{i,b}$ be a nonnegative integer weight. Set $w=\max\{k-1,0\}$,
$U=\sum_{i,b} M_{i,b}$ and $V=\sum_{i,b}M_{i,b}^2$. A polynomial $P\in F[X]$ has score
$S(P)=\sum_i M_{i,P(\alpha_i)}$. There exists a finite list containing exactly the polynomials of
degree below $k$ with $S(P)^2>wV$. For $k=1$ its size is at most $|F|$. Otherwise its size is at
most $\lfloor D/w\rfloor$, with $D=\max\{(wU+2)(\lfloor\sqrt{wV}\rfloor+1)-1,0\}$.
The parameter restrictions ensure neither subtraction changes under truncation.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.3, Theorem 12.3.1, p. 260, states polynomial-time listing above
the strict score threshold for positive integer weights. Here the exact list of polynomials of
degree below $k$ with $S(P)^2>wV$ is proved to exist for nonnegative weights, with an explicit
cardinality bound (including $k=1$), not a runtime estimate. -/
theorem exists_soft_decision_list [Fintype F] {α : Fin n → F} (hα : Function.Injective α)
    (M : Fin n → F → ℕ) (hk : 1 ≤ k) :
    let w := k-1
    let U := ∑ i, ∑ b, M i b
    let V := ∑ i, ∑ b, (M i b)^2
    let D := (w*U + 2) * ((w*V).sqrt + 1) - 1
    ∃ L : Finset F[X], (∀ P, P ∈ L ↔ P.degree < k ∧ w*V < (∑ i, M i (P.eval (α i)))^2) ∧
      L.card ≤ if k = 1 then Fintype.card F else D / w := by
  classical
  intro w U V D
  let ok (P : F[X]) := P.degree < k ∧ w*V < (∑ i, M i (P.eval (α i)))^2
  by_cases h1 : k = 1
  · let allC := univ.image (C : F → F[X])
    refine ⟨allC.filter ok, fun P ↦ ?_, ?_⟩
    · rw [mem_filter, and_iff_right_iff_imp]
      intro hp
      apply mem_image.mpr
      refine ⟨P.coeff 0, mem_univ _, ?_⟩
      by_cases hz : P = 0
      · simp [hz]
      · apply (eq_C_of_natDegree_eq_zero _).symm
        have := (natDegree_lt_iff_degree_lt hz).mpr hp.1
        omega
    · simp only [h1, ite_true]
      exact (card_filter_le ..).trans ((card_image_le).trans_eq (card_univ))
  · have hw : 0 < w := by dsimp [w]; omega
    let a := w*U + 2
    let t := (w*V).sqrt + 1
    let μ i b := a*M i b
    have hcost : (∑ i, ∑ b, (μ i b + 1).choose 2) <
        ((range (D+1) ×ˢ range (D+1)).filter fun z : ℕ × ℕ ↦ z.1 + w*z.2 ≤ D).card := by
      have ht := scaled_gap w U V
      change w * (a^2*V + a*U) < D*(D+2) at ht
      have he := twice_scaled_cost M a
      change 2*(∑ i, ∑ b, (μ i b + 1).choose 2) = a^2*V + a*U at he
      have harea := BivariateInterpolation.two_mul_card_weighted_monomials_ge w D hw
      rw [← he, ← Nat.mul_assoc, Nat.mul_comm w 2] at ht
      exact Nat.lt_of_mul_lt_mul_left (ht.trans_le harea)
    obtain ⟨Q, hQ, hdeg, _, hcap⟩ := exists_soft_interpolant hα μ w D hcost
    have cap (P : F[X]) (hp : ok P) : X - C P ∣ Q := by
      apply hcap
      · by_cases hz : P = 0
        · simp [hz]
        · exact Nat.le_pred_of_lt ((natDegree_lt_iff_degree_lt hz).mpr hp.1)
      · simp only [μ, ← mul_sum]
        have hts : t ≤ ∑ i, M i (P.eval (α i)) := Nat.sqrt_lt'.mpr hp.2
        have hpos : 0 < a*t := by dsimp [a,t]; positivity
        change a*t-1 < _
        exact (Nat.sub_lt hpos (by decide : 0 < 1)).trans_le (Nat.mul_le_mul_left a hts)
    let L := Q.roots.toFinset.filter ok
    refine ⟨L, fun P ↦ ?_, ?_⟩
    · change P ∈ Q.roots.toFinset.filter ok ↔ ok P
      rw [mem_filter, and_iff_right_iff_imp]
      exact fun hp ↦ Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr (dvd_iff_isRoot.mp (cap P hp)))
    · rw [ite_eq_right h1]
      exact card_le_div_of_dvd hw hQ hdeg L (fun P hP ↦ cap _ (mem_filter.mp hP).2)

end Cslib.CodingTheory.GuruswamiSudan
