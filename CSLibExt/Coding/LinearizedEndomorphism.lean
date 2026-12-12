/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Linearized polynomial coordinates for finite-field endomorphisms

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.2, pp. 281–282, and §13.4, Exercise 13.13,
p. 288. The source describes trace coordinates of a linear identification with a base-field
vector space and asks about linearized bijections. Here normalized extension-valued polynomials
instead represent all base-linear endomorphisms of the extension.
-/

namespace Cslib.CodingTheory.LinearizedEndomorphism

open Finset Module Polynomial

variable {K : Type*} [Field K] {m : ℕ}

/-- **Linearized polynomial from coefficients.** For a field $K$, a base size $q$ and an
$m$-tuple of coefficients in $K$, form $\sum_{j<m}a_jX^{q^j}$ as a formal polynomial in $K[X]$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.2, pp. 281–282, and §13.4, Exercise 13.13,
p. 288. The proposition writes each base-field coordinate as a trace polynomial in powers q^j.
Here arbitrary extension-field coefficients are used to define a formal polynomial, without
requiring trace-coordinate relations. -/
@[expose] public noncomputable def form (q : ℕ) (a : Fin m → K) : K[X] :=
  ∑ j, C (a j) * X ^ (q ^ j.val)

private lemma coeff_form {q : ℕ} (hq : 2 ≤ q) (a : Fin m → K) (j : Fin m) :
    (form q a).coeff (q ^ j.val) = a j := by
  have h (i : Fin m) : q ^ j.val = q ^ i.val ↔ i = j :=
    (Nat.pow_right_injective hq).eq_iff.trans (Fin.val_inj.trans eq_comm)
  simp only [form, finsetSum_coeff, coeff_C_mul_X_pow, h, sum_ite_eq', mem_univ, ite_true]

/-- **Degree bound for the normalized form.** For a field $K$, $q≥2$ and $m$ coefficients in
$K$, the natural degree of the polynomial with exponents $q^j$ for $j<m$ is at most
$q^{\max(0,m-1)}$, with natural degree zero for the zero polynomial.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.2, pp. 281–282, and §13.4, Exercise 13.13,
p. 288. The exact degree in the proposition concerns its nonzero trace coordinates. Here
q^(m−1) is only an upper bound on the normalized extension-valued form for m>0, with the zero
polynomial and empty tuple included by convention.
-/
public theorem natDegree_form_le {q : ℕ} (hq : 2 ≤ q) (a : Fin m → K) :
    (form q a).natDegree ≤ q ^ (m - 1) := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow ..).le.trans
    (Nat.pow_le_pow_right (by omega) (by have := i.isLt; omega)))

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] [Finite K]

private noncomputable def toEnd : (Fin (finrank F K) → K) →ₗ[K] (K →ₗ[F] K) where
  toFun a := ∑ j, a j • ((FiniteField.frobeniusAlgHom F K) ^ j.val).toLinearMap
  map_add' a b := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    smul_smul]

omit [Finite K] in
private lemma toEnd_eq (a : Fin (finrank F K) → K) (x : K) :
    toEnd F K a x = (form (Fintype.card F) a).eval x := by
  simp only [toEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
    smul_eq_mul, form, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

private lemma form_degree_lt (a : Fin (finrank F K) → K) :
    (form (Fintype.card F) a).natDegree < Nat.card K := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := F)]
  exact (natDegree_form_le Fintype.one_lt_card a).trans_lt
    (Nat.pow_lt_pow_right Fintype.one_lt_card (Nat.sub_lt finrank_pos (by decide)))

private lemma toEnd_injective : Function.Injective (toEnd F K) := by
  let := Fintype.ofFinite K
  intro a b h
  have he (x : K) : (form (Fintype.card F) a).eval x = (form (Fintype.card F) b).eval x := by
    rw [← toEnd_eq, ← toEnd_eq, h]
  have hz : form (Fintype.card F) a - form (Fintype.card F) b = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := id) Function.injective_id
    · intro x; rw [eval_sub, sub_eq_zero]; exact he x
    · rw [Fintype.card_eq_nat_card (α := K)]
      exact (natDegree_sub_le ..).trans_lt (max_lt (form_degree_lt F K a) (form_degree_lt F K b))
  funext j
  simpa only [coeff_form Fintype.one_lt_card] using
    congrArg (fun f : K[X] ↦ f.coeff (Fintype.card F ^ j.val)) (sub_eq_zero.mp hz)

/-- **Linearized coordinates for all endomorphisms.** Let $F$ be a field of size $q$ and
$K$ a finite extension of dimension $m$ over $F$. The map from coefficient vectors in $K^m$
to $F$-linear endomorphisms of $K$ given by $a↦(x↦\sum_j a_j x^{q^j})$ is a $K$-linear
bijection, with $K$ acting on the outputs of endomorphisms.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.2, pp. 281–282, and §13.4, Exercise 13.13,
p. 288. The proposition concerns the individual trace coordinates of an identification with
F_q^m. Here evaluation gives a K-linear equivalence from K^m to the space of F-linear maps K→K,
including nonbijective maps; their degrees need not be maximal. -/
public noncomputable def linearizedEquiv : (Fin (finrank F K) → K) ≃ₗ[K] (K →ₗ[F] K) :=
  LinearEquiv.ofBijective (toEnd F K) ⟨toEnd_injective F K,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fin_fun, Module.finrank_linearMap_self])).mp (toEnd_injective F K)⟩

/-- **Unique representative and finite family size.** For a finite extension $K/F$ of finite
fields, let $q=|F|$ and $m=[K:F]$. Evaluation of the normalized polynomial agrees with the
coordinate equivalence at every point of $K$. Each $F$-linear endomorphism is represented
by precisely one such coefficient tuple. The endomorphism space has dimension $m^2$ over
$F$ and cardinality $q^{m^2}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.2, pp. 281–282, and §13.4, Exercise 13.13,
p. 288. The book discusses linearized representations in finite-field coordinates. Here
uniqueness of the normalized coefficient tuple for every extension-valued endomorphism yields
base-field dimension m² and cardinality q^(m²). -/
public theorem representation :
    let q := Fintype.card F
    let m := finrank F K
    (∀ a x, linearizedEquiv F K a x = (form q a).eval x) ∧
      (∀ L : K →ₗ[F] K, ∃! a : Fin m → K, ∀ x, (form q a).eval x = L x) ∧
      finrank F (K →ₗ[F] K) = m ^ 2 ∧ Nat.card (K →ₗ[F] K) = q ^ (m ^ 2) := by
  intro q m
  have h (a : Fin m → K) (x : K) : linearizedEquiv F K a x = (form q a).eval x := toEnd_eq F K a x
  have hd : finrank F (K →ₗ[F] K) = m ^ 2 := by rw [Module.finrank_linearMap F F, sq]
  refine ⟨h, ?_, hd, ?_⟩
  · intro L
    obtain ⟨a, ha⟩ := (linearizedEquiv F K).surjective L
    refine ⟨a, fun x ↦ (h a x).symm.trans (LinearMap.congr_fun ha x), fun b hb ↦ ?_⟩
    exact (linearizedEquiv F K).injective (LinearMap.ext fun x ↦ (h b x).trans ((hb x).trans
      ((LinearMap.congr_fun ha x).symm)))
  · rw [Module.natCard_eq_pow_finrank (K := F), hd, Nat.card_eq_fintype_card]

/-- **Criterion for a linearized polynomial to permute the extension.** For finite fields
$F⊆K$ of extension degree $m$ and any normalized coefficient vector $a∈K^m$, the associated
map on $K$ is bijective exactly when its polynomial has no nonzero root in $K$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.2, pp. 281–282, and §13.4, Exercise 13.13,
p. 288. The exercise asks about linearized bijections in the coordinate setting. For the
normalized K-valued endomorphism polynomial, the equivalence of bijectivity with having no
nonzero root in K is deduced here. -/
public theorem bijective_iff (a : Fin (finrank F K) → K) :
    Function.Bijective ((form (Fintype.card F) a).eval ·) ↔
      ∀ x : K, (form (Fintype.card F) a).eval x = 0 → x = 0 := by
  let L := linearizedEquiv F K a
  change Function.Bijective (fun x ↦ (form (Fintype.card F) a).eval x) ↔ _
  simp_rw [← (representation F K).1]
  change Function.Bijective L ↔ ∀ x, L x = 0 → x = 0
  rw [← Finite.injective_iff_bijective, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']

/-- **Single Frobenius powers and sharp degrees.** Let $K/F$ be a finite extension of finite
fields with $q=|F|$ and $m=[K:F]$. For each $j<m$, the coefficient vector with just a one at
$j$ represents the bijection $x↦x^{q^j}$ by the formal polynomial $X^{q^j}$, of degree $q^j$.
Thus the last power attains the degree bound, while the zeroth power represents the identity.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.2, pp. 281–282, and §13.4, Exercise 13.13,
p. 288. The proposition gives exact degrees for trace coordinates, not for every K-valued
bijection. Here individual Frobenius monomials show both attainment of the endomorphism degree
bound and the smaller-degree identity when m>1. -/
public theorem frobenius_coordinate (j : Fin (finrank F K)) :
    let q := Fintype.card F
    let a := Pi.single (M := fun _ : Fin (finrank F K) ↦ K) j 1
    form q a = X ^ (q ^ j.val) ∧ (form q a).natDegree = q ^ j.val ∧
      Function.Bijective (linearizedEquiv F K a) := by
  intro q a
  have he : form q a = X ^ (q ^ j.val) := by
    unfold form
    rw [sum_eq_single j]
    · simp [a]
    · intro i _ hi; simp [a, Pi.single_eq_of_ne hi]
    · simp
  refine ⟨he, he ▸ natDegree_X_pow _, ?_⟩
  have h := (bijective_iff F K a).mpr (fun x hx ↦ by
    rw [he, eval_pow, eval_X] at hx
    exact (pow_eq_zero_iff (pow_ne_zero _ Fintype.card_ne_zero)).mp hx)
  simpa only [← (representation F K).1] using h

/-- **Composition modulo the field polynomial.** Let $K/F$ be a finite extension of finite
fields and $q=|F|$. For coefficient vectors $a,b$ of normalized linearized polynomials, the
unique representative of their endomorphism composition (apply $b$ first) is the remainder
of the formal composition modulo $X^{|K|}-X$. Thus polynomial equality after reduction,
not merely equality of the resulting functions, determines the new representative.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.2, pp. 281–282, and §13.4, Exercise 13.13,
p. 288. The source concerns a linearized-polynomial representation, not a composition algorithm
for all endomorphisms. Here ordinary polynomial composition reduced modulo X^|K|−X gives the
normalized composite. -/
public theorem form_comp (a b : Fin (finrank F K) → K) :
    let q := Fintype.card F
    let e := linearizedEquiv F K
    form q (e.symm ((e a).comp (e b))) = ((form q a).comp (form q b)) %ₘ (X ^ Nat.card K - X) := by
  intro q e
  let := Fintype.ofFinite K
  let D : K[X] := X ^ Nat.card K - X
  have hN : 1 < Nat.card K := by simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card
  have hm : D.Monic := by
    change (X ^ Nat.card K - X : K[X]).Monic
    rw [sub_eq_add_neg]
    apply monic_X_pow_add
    rw [degree_neg, degree_X]; exact_mod_cast hN
  have hD : D.degree = (Nat.card K : ℕ) := degree_X_pow_sub_X hN
  let P := form q (e.symm ((e a).comp (e b)))
  let Q := (form q a).comp (form q b) %ₘ D
  change P = Q
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := id) Function.injective_id
  · intro x
    have hP : P.eval x = (e a) ((e b) x) := by
      rw [show P = _ from rfl, ← (representation F K).1]
      exact LinearMap.congr_fun (e.apply_symm_apply _) x
    have hvan : D.eval x = 0 := by
      simp only [D, eval_sub, eval_pow, eval_X, Nat.card_eq_fintype_card,
        FiniteField.pow_card, sub_self]
    simp only [id_eq, eval_sub, sub_eq_zero, Q, modByMonic_eq_sub_mul_div, eval_mul, hvan,
      zero_mul, sub_zero, eval_comp, hP, ← (representation F K).1, e, q]
  · rw [Fintype.card_eq_nat_card (α := K)]
    have hQ : Q.natDegree < Nat.card K := by
      by_cases hz : Q = 0
      · simpa only [hz, natDegree_zero] using Nat.zero_lt_one.trans hN
      · apply (natDegree_lt_iff_degree_lt hz).mpr
        exact (degree_modByMonic_lt _ hm).trans_eq hD
    exact (natDegree_sub_le P Q).trans_lt (max_lt (form_degree_lt F K _) hQ)

end Cslib.CodingTheory.LinearizedEndomorphism
