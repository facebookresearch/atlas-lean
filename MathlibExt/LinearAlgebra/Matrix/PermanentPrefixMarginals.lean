/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Prefix sums of squared permanents for matrices with orthonormal columns

Separate the columns used on a fixed prefix of rows from the columns used on its suffix.
Summing over all ordered suffixes makes the complementary permanents orthogonal.
-/

open Equiv Finset
open scoped ComplexConjugate

namespace Matrix.PermanentMarginal

variable {m k l : ℕ}

private abbrev N (k l : ℕ) := Fin (k + l)
private abbrev Part (k l : ℕ) := {s : Finset (N k l) // s.card = k}
private abbrev Idx (k l : ℕ) := Part k l × Perm (Fin k) × Perm (Fin l)

private lemma ccard (p : Part k l) : p.valᶜ.card = l := by
  rw [card_compl, p.2, Fintype.card_fin]; omega

private abbrev leftC (p : Part k l) := p.val.orderEmbOfFin p.2
private abbrev rightC (p : Part k l) := p.valᶜ.orderEmbOfFin (ccard p)

-- A permutation consists of a choice of prefix columns and one ordering on either part.
private def glue (p : Idx k l) : Perm (N k l) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr p.2.1 p.2.2).trans
    (finSumEquivOfFinset p.1.2 (ccard p.1)))

private lemma gl (p : Idx k l) (i : Fin k) : glue p (Fin.castAdd l i) = leftC p.1 (p.2.1 i) := by
  simp [glue, leftC]

private lemma gr (p : Idx k l) (j : Fin l) : glue p (Fin.natAdd k j) = rightC p.1 (p.2.2 j) := by
  simp [glue, rightC]

private lemma lrange (p : Part k l) (σ : Perm (Fin k)) :
    Set.range (fun i ↦ leftC p (σ i)) = p.val := by
  change Set.range ((leftC p) ∘ σ) = _
  rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ, range_orderEmbOfFin]

private lemma glue_bij : Function.Bijective (glue (k := k) (l := l)) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨p, σ, τ⟩ ⟨q, α, β⟩ he
    have h (i : Fin k) := congrArg (fun f : Perm (N k l) ↦ f (Fin.castAdd l i)) he
    simp only [gl] at h
    have e : p = q := Subtype.ext (Finset.coe_injective (by
      rw [← lrange p σ, ← lrange q α]; exact congrArg Set.range (funext h)))
    subst q; have f : σ = α := Equiv.ext fun i ↦ (leftC p).injective (h i)
    have g : τ = β := Equiv.ext fun i ↦ (rightC p).injective (by
      simpa only [gr] using congrArg (fun f : Perm (N k l) ↦ f (Fin.natAdd k i)) he)
    rw [f, g]
  · simp only [Idx, Part, Fintype.card_prod, Fintype.card_finset_len, Fintype.card_perm,
      Fintype.card_fin]
    rw [← mul_assoc]; simpa using Nat.choose_mul_factorial_mul_factorial (show k ≤ k + l by omega)

private lemma per_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.permanent = ∑ σ : Perm (Fin n), ∏ i, A i (σ i) := by rw [← permanent_transpose]; rfl

private abbrev headP (A : Matrix (Fin m) (N k l) ℂ) (r : Fin k → Fin m) (p : Part k l) :=
  (A.submatrix r (leftC p)).permanent

private abbrev tailP (A : Matrix (Fin m) (N k l) ℂ) (s : Fin l → Fin m) (p : Part k l) :=
  (A.submatrix s (rightC p)).permanent

private lemma split_perm (A : Matrix (Fin m) (N k l) ℂ) (r : Fin k → Fin m) (s : Fin l → Fin m) :
    (A.submatrix (Fin.append r s) id).permanent = ∑ p : Part k l, headP A r p * tailP A s p := by
  rw [per_rows, ← glue_bij.sum_comp (fun σ ↦ ∏ i, (A.submatrix (Fin.append r s) id) i (σ i))]
  rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro p _; rw [Fintype.sum_prod_type]
  dsimp only [headP, tailP]; rw [per_rows, per_rows, sum_mul]; apply sum_congr rfl; intro σ _
  rw [mul_sum]; apply sum_congr rfl; intro τ _
  rw [Fin.prod_univ_add]; simp only [submatrix_apply, id_eq, Fin.append_left, Fin.append_right,
    gl, gr]

private lemma match_cols (p q : Part k l) (σ τ : Perm (Fin l)) :
    (∀ i, rightC p (σ i) = rightC q (τ i)) ↔ p = q ∧ σ = τ := by
  constructor
  · intro h
    have r (u : Part k l) (v : Perm (Fin l)) : Set.range (fun i ↦ rightC u (v i)) = u.valᶜ := by
      change Set.range ((rightC u) ∘ v) = _
      rw [Set.range_comp, v.surjective.range_eq, Set.image_univ, range_orderEmbOfFin, coe_compl]
    have cp : p.valᶜ = q.valᶜ := Finset.coe_injective (by
      rw [← r p σ, ← r q τ]; exact congrArg Set.range (funext h))
    have e : p = q := Subtype.ext (compl_injective cp); subst q
    exact ⟨rfl, Equiv.ext fun i ↦ (rightC p).injective (h i)⟩
  · rintro ⟨rfl, rfl⟩; intro i; rfl

private abbrev mon (A : Matrix (Fin m) (N k l) ℂ) (p : Part k l) (σ : Perm (Fin l))
    (s : Fin l → Fin m) := ∏ i, A (s i) (rightC p (σ i))

-- Summing over a tuple of independent row labels produces one column inner product per slot.
private lemma orth_prod {n b : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (h : Aᴴ * A = 1)
    (f g : Fin b → Fin n) :
    (∑ s : Fin b → Fin m, conj (∏ i, A (s i) (f i)) * (∏ i, A (s i) (g i))) =
      if f = g then 1 else 0 := by
  classical
  have col (a b : Fin n) : ∑ j, conj (A j a) * A j b = if a = b then 1 else 0 := by
    simpa only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, Matrix.one_apply]
      using congrArg (fun T : Matrix (Fin n) (Fin n) ℂ ↦ T a b) h
  calc _ = ∏ i, ∑ j, conj (A j (f i)) * A j (g i) := by
             rw [Fintype.prod_sum]; apply sum_congr rfl; intro s _
             simp only [map_prod, prod_mul_distrib]
       _ = _ := by
         simp_rw [col]; split_ifs with eq
         · subst g; simp
         · obtain ⟨i, ne⟩ := Function.ne_iff.mp eq
           exact prod_eq_zero (mem_univ i) (ite_eq_right ne)

private lemma scalar_orth (A : Matrix (Fin m) (N k l) ℂ) (h : Aᴴ * A = 1) (p q : Part k l)
    (σ τ : Perm (Fin l)) :
    ∑ s, conj (mon A p σ s) * mon A q τ s = if p = q ∧ σ = τ then 1 else 0 := by
  classical
  simpa only [funext_iff, match_cols] using
    orth_prod A h (fun i ↦ rightC p (σ i)) (fun i ↦ rightC q (τ i))

private lemma sum_cross {I S : Type*} [Fintype I] [Fintype S] (f g : I → S → ℂ) :
    (∑ s, conj (∑ i, f i s) * (∑ j, g j s)) = ∑ i, ∑ j, ∑ s, conj (f i s) * g j s := by
  simp_rw [map_sum, sum_mul, mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]

private lemma tail_orth (A : Matrix (Fin m) (N k l) ℂ) (h : Aᴴ * A = 1) (p q : Part k l) :
    (∑ s, conj (tailP A s p) * tailP A s q) = if p = q then (l.factorial : ℂ) else 0 := by
  classical
  have ex (s u) : tailP A s u = ∑ σ, mon A u σ s := per_rows _
  simp_rw [ex]; rw [sum_cross (mon A p) (mon A q)]; simp_rw [scalar_orth A h]; by_cases eq : p = q
  · subst q; simp [Fintype.card_perm]
  · simp [eq]

private lemma margin (A : Matrix (Fin m) (N k l) ℂ) (h : Aᴴ * A = 1) (r : Fin k → Fin m) :
    (∑ s : Fin l → Fin m, ‖(A.submatrix (Fin.append r s) id).permanent‖ ^ 2) =
      (l.factorial : ℝ) * ∑ p : Part k l, ‖headP A r p‖ ^ 2 := by
  classical
  let u : Part k l → ℂ := fun p ↦ headP A r p
  let f : Part k l → (Fin l → Fin m) → ℂ := fun p s ↦ u p * tailP A s p
  have inner (p q : Part k l) : (∑ s : Fin l → Fin m, conj (f p s) * f q s) =
      conj (u p) * u q * (if p = q then (l.factorial : ℂ) else 0) := by
    rw [← tail_orth A h p q, mul_sum]; apply sum_congr rfl; intro s _; dsimp only [f]
    rw [map_mul]; ring
  have ee : (∑ s, conj (∑ p, f p s) * (∑ p, f p s)) =
      (l.factorial : ℂ) * ∑ p, conj (u p) * u p := by
    rw [sum_cross f f]; simp_rw [inner]; rw [mul_sum]; apply sum_congr rfl; intro p _
    rw [sum_eq_single p]
    · simp [mul_comm]
    · intro q _ ne; simp [Ne.symm ne]
    · simp
  have ex s : (A.submatrix (Fin.append r s) id).permanent = ∑ p, f p s := split_perm A r s
  have cv (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  apply Complex.ofReal_injective; rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  simpa only [cv, ex, Complex.ofReal_natCast, u] using ee

private lemma total {n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (h : Aᴴ * A = 1) :
    (∑ s : Fin n → Fin m, ‖(A.submatrix s id).permanent‖ ^ 2) = n.factorial := by
  classical
  let f := fun (σ : Perm (Fin n)) (s : Fin n → Fin m) ↦ ∏ i, A (s i) (σ i)
  have ex s : (A.submatrix s id).permanent = ∑ σ, f σ s := per_rows _
  have o (σ τ : Perm (Fin n)) : (∑ s, conj (f σ s) * f τ s) = if σ = τ then 1 else 0 := by
    have coe_eq : (⇑σ = ⇑τ) ↔ σ = τ := ⟨fun e ↦ Equiv.ext (congrFun e), fun e ↦ e ▸ rfl⟩
    simpa only [f, coe_eq] using orth_prod A h σ τ
  have ee : (∑ s, conj (∑ σ, f σ s) * (∑ σ, f σ s)) = (n.factorial : ℂ) := by
    rw [sum_cross f f]; simp_rw [o]; simp [Fintype.card_perm]
  apply Complex.ofReal_injective; rw [Complex.ofReal_sum]
  simpa only [ex, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_natCast] using ee

/-- **Ordered row-prefix marginals are sums of squared permanents of the prefix minors.**

Let $A$ have $n=k+\ell$ orthonormal complex columns. For any ordered prefix $r$ of $k$ row
labels, repetitions allowed, append every possible ordered suffix $s$ of length $\ell$.
For $J$ a set of columns, write $A[r,J]$ for the submatrix with those rows and columns.
Then

$$\sum_s |\operatorname{per} A[(r,s),:]|^2
  =\ell!\sum_{|J|=k}|\operatorname{per} A[r,J]|^2.$$

The sum on the right takes each column set once, not each ordering. For $k=0$ the total
weight is $n!$; for $k=n$ there is one empty suffix and one full column set. Dividing by
$n!$ gives the ordered-output probabilities of boson sampling. No random choice of $A$
is needed for the identity.

Source: P. Clifford and R. Clifford, *The Classical Complexity of Boson Sampling*, Proceedings
of the Twenty-Ninth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2018), 146–155,
[DOI](https://doi.org/10.1137/1.9781611975031.10),
read in [arXiv:1706.01260v1](https://arxiv.org/pdf/1706.01260v1#page=5), §3, (3) and Lemma 1,
pp. 5–7. The formula here is multiplied by $n!$, and includes the empty prefix, whose
normalization is verified in the proof of the lemma on p. 6. -/
public theorem prefix_marginal_and_total (A : Matrix (Fin m) (Fin (k + l)) ℂ) (h : Aᴴ * A = 1)
    (r : Fin k → Fin m) :
    (∑ s : Fin l → Fin m, ‖(A.submatrix (Fin.append r s) id).permanent‖ ^ 2) =
      (l.factorial : ℝ) * ∑ J : {s : Finset (Fin (k + l)) // s.card = k},
        ‖(A.submatrix r (J.val.orderEmbOfFin J.2)).permanent‖ ^ 2 ∧
    (∑ z : Fin (k + l) → Fin m, ‖(A.submatrix z id).permanent‖ ^ 2) = (k + l).factorial := by
  exact ⟨margin A h r, total A h⟩

end Matrix.PermanentMarginal
