/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon

/-!
# Number of roots of the affine folded polynomial equation

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.3.2, Lemma 17.3.4, equation (17.8), pp. 357–359, states and
proves this bound for $\gamma$ a generator of $\mathbb F_q$ with $k\le q-1$. Its proof uses the
generator only to make $1,\gamma,\dots,\gamma^{k-1}$ distinct, which is the hypothesis here. The
book's $A_0,\dots,A_s$ (here $a$ and $A_0,\dots,A_{s-1}$) are the coefficients of the non-zero
interpolation polynomial $Q$ of Step 1 of Algorithm 17.3.1, p. 354 (not read; unverified), so
they are not all zero; this is the hypothesis $a\ne 0$ or some $A_j\ne 0$ here. The book takes
$1\le s\le m$, with $m$ its folding parameter, p. 353 (not read; unverified); the case $s=0$ is
added here.
-/

public section

namespace Cslib.CodingTheory.FoldedReedSolomon

open Polynomial Finset

variable {F : Type*} [Field F] {s k : ℕ}

private noncomputable abbrev pack {n : ℕ} (x : Fin n → F) : F[X] :=
  ∑ i : Fin n, monomial i.val (x i)

private lemma coeff_pack {n : ℕ} (x : Fin n → F) (i : Fin n) : (pack x).coeff i.val = x i := by
  rw [pack, finsetSum_coeff, sum_eq_single i]
  · simp
  · intro j _ hji
    exact Finsupp.single_eq_of_ne (fun h ↦ hji (Fin.ext h.symm))
  · simp

private lemma first_product_coeff (p f : F[X]) {d t : ℕ} (hp : ∀ l < d, p.coeff l = 0)
    (hf : ∀ l < t, f.coeff l = 0) : (p * f).coeff (d + t) = p.coeff d * f.coeff t := by
  rw [coeff_mul, sum_eq_single_of_mem (d, t) (mem_antidiagonal.mpr rfl)]
  intro ⟨u, v⟩ huv hne
  have h : u + v = d + t := mem_antidiagonal.mp huv
  by_cases hu : u < d
  · simp [hp u hu]
  · have hv : v < t := by contrapose! hne; ext <;> dsimp <;> omega
    simp [hf v hv]

private lemma root_of_first_difference (A : Fin s → F[X]) (γ : F) {d : ℕ}
    (hd : ∀ l < d, ∀ j, (A j).coeff l = 0) {f : F[X]} (hf : f ≠ 0)
    (heq : (∑ j, A j * f.comp (C (γ ^ j.val) * X)) = 0) :
    (pack (fun j ↦ (A j).coeff d)).eval (γ ^ f.natTrailingDegree) = 0 := by
  let t := f.natTrailingDegree
  have hlow (j : Fin s) (l : ℕ) (hl : l < t) : (f.comp (C (γ ^ j.val) * X)).coeff l = 0 := by
    rw [comp_C_mul_X_coeff, coeff_eq_zero_of_lt_natTrailingDegree hl, zero_mul]
  have h := congrArg (fun P : F[X] ↦ P.coeff (d + t)) heq
  simp only [finsetSum_coeff, coeff_zero] at h
  apply eq_zero_of_ne_zero_of_mul_right_eq_zero (coeff_natTrailingDegree_ne_zero.mpr hf)
  rw [pack, eval_finsetSum, sum_mul]
  refine (sum_congr rfl fun j _ ↦ ?_).trans h
  rw [first_product_coeff _ _ (fun l hl ↦ hd l hl j) (hlow j), comp_C_mul_X_coeff, eval_monomial,
    pow_right_comm γ j.val t]
  ring

/-- **List size for the folded root equation.** Over a finite field $F$ of size $q$, take $s,k$
to be natural numbers. Choose $\gamma\in F$ such that the powers $\gamma^i$, $0\le i<k$, are
distinct. Fix an affine term $a\in F[X]$ and polynomials $A_j\in F[X]$ for $0\le j<s$, not
all zero together with $a$. A candidate vector $v\in F^k$ specifies the polynomial
$f(X)=\sum_{i<k}v_iX^i$. The number of candidates satisfying the polynomial identity
$a(X)+\sum_{j<s} A_j(X) f(\gamma^j X)=0$ is at most $q^{\max\{s-1,0\}}$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.3.2, Lemma 17.3.4, equation (17.8), pp. 357–359, states and
proves this bound for $\gamma$ a generator of $\mathbb F_q$ with $k\le q-1$. Its proof uses the
generator only to make $1,\gamma,\dots,\gamma^{k-1}$ distinct, which is the hypothesis here. The
book's $A_0,\dots,A_s$ (here $a$ and $A_0,\dots,A_{s-1}$) are the coefficients of the non-zero
interpolation polynomial $Q$ of Step 1 of Algorithm 17.3.1, p. 354 (not read; unverified), so
they are not all zero; this is the hypothesis $a\ne 0$ or some $A_j\ne 0$ here. The book takes
$1\le s\le m$, with $m$ its folding parameter, p. 353 (not read; unverified); the case $s=0$ is
added here. -/
theorem card_rootEquation_le [Finite F] (γ : F)
    (hγ : Function.Injective (fun i : Fin k ↦ γ ^ i.val))
    (a : F[X]) (A : Fin s → F[X]) (hA : a ≠ 0 ∨ ∃ j, A j ≠ 0) :
    Nat.card {v : Fin k → F // let f := ∑ i : Fin k, monomial i.val (v i)
      a + ∑ j : Fin s, A j * f.comp (C (γ ^ j.val) * X) = 0} ≤ (Nat.card F) ^ (s - 1) := by
  classical
  let S := {v : Fin k → F // a + ∑ j, A j * (pack v).comp (C (γ ^ j.val) * X) = 0}
  change Nat.card S ≤ _
  by_cases h : ∃ l : ℕ, ∃ j, (A j).coeff l ≠ 0
  · let d := Nat.find h
    have hd : ∀ l < d, ∀ j, (A j).coeff l = 0 := fun l hl j ↦
      not_not.mp fun hn ↦ Nat.find_min h hl ⟨j, hn⟩
    let B := pack fun j ↦ (A j).coeff d
    have hB : B ≠ 0 := by
      obtain ⟨j, hj⟩ := Nat.find_spec h
      intro h0
      apply hj
      have hc := congrArg (fun P : F[X] ↦ P.coeff j.val) h0
      simpa only [B, coeff_pack, coeff_zero] using hc
    let T := univ.filter (fun i : Fin k ↦ B.eval (γ ^ i.val) = 0)
    have hcard : T.card ≤ s - 1 := by
      apply (ReedSolomon.card_eval_eq_zero_le hγ hB).trans
      apply natDegree_sum_le_of_forall_le
      intro j _
      exact (natDegree_monomial_le _).trans (Nat.le_pred_of_lt j.isLt)
    let restrict (u : S) (i : T) : F := u.val i.val
    have hinj : Function.Injective restrict := by
      intro u v huv
      apply Subtype.ext
      by_contra hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      let f := pack u.val - pack v.val
      have hc (i : Fin k) : f.coeff i.val = u.val i - v.val i := by
        simp only [f, coeff_sub, coeff_pack]
      have hi' : f.coeff i.val ≠ 0 := (hc i) ▸ sub_ne_zero.mpr hi
      have hf : f ≠ 0 := fun h0 ↦ hi' (by rw [h0, coeff_zero])
      let t : Fin k := ⟨f.natTrailingDegree, (natTrailingDegree_le_of_ne_zero hi').trans_lt i.isLt⟩
      have hz := add_left_cancel (u.property.trans v.property.symm)
      have heq : (∑ j, A j * f.comp (C (γ ^ j.val) * X)) = 0 := by
        simpa only [f, sub_comp, mul_sub, sum_sub_distrib, sub_eq_zero] using hz
      have ht : t ∈ T := mem_filter.mpr ⟨mem_univ _, root_of_first_difference A γ hd hf heq⟩
      have he : u.val t = v.val t := congrFun huv ⟨t, ht⟩
      exact (coeff_natTrailingDegree_ne_zero.mpr hf) ((hc t).trans (sub_eq_zero.mpr he))
    refine (Nat.card_le_card_of_injective restrict hinj).trans ?_
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥T), Fintype.card_coe]
    exact Nat.pow_le_pow_right Nat.card_pos hcard
  · push Not at h
    have hzero (j : Fin s) : A j = 0 := by
      ext l
      exact (h l j).trans (coeff_zero _).symm
    have ha := hA.resolve_right (fun ⟨j, hj⟩ ↦ hj (hzero j))
    have : IsEmpty S := ⟨fun v ↦ ha (by simpa [hzero] using v.property)⟩
    simp

end Cslib.CodingTheory.FoldedReedSolomon
