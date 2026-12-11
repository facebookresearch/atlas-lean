/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

/-!
# Root counts for uniformly sampled polynomials of exact total degree

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.5, Exercise 9.4, p. 185.
-/

namespace MathlibExt.Combinatorics.Coding.RandomPolynomial

open MvPolynomial Finset

variable {F : Type*} [Field F] {m r : ℕ}

/-- **Exact-degree ensemble.** Over a finite field $F$, take all formal polynomials in $m$
variables of total degree exactly $r$, with each polynomial occurring once. For $r>0$ this
allows all lower-degree coefficients while requiring a nonzero degree-$r$ part.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.5, Exercise 9.4, p. 185 (uniform sample space). -/
public noncomputable def ensemble (F : Type*) [Field F] [Finite F] (m r : ℕ) :
    Finset (MvPolynomial (Fin m) F) := by
  classical
  let B := restrictTotalDegree (Fin m) F r
  let := Module.finite_of_finite F (M := B)
  let := Fintype.ofFinite B
  exact (univ.image fun p : B ↦ p.val).filter fun p ↦ p.totalDegree = r

/-- **Membership uses formal degree.** For a finite field $F$ and natural $m,r$, an
$m$-variable polynomial belongs to the uniform sample space exactly when its total degree
is $r$. Distinct polynomials are not identified when they have the same evaluations.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.5, Exercise 9.4, p. 185 (degree convention). -/
public theorem mem_ensemble [Finite F] (f : MvPolynomial (Fin m) F) :
    f ∈ ensemble F m r ↔ f.totalDegree = r := by
  classical
  simp only [ensemble, mem_filter, mem_image, mem_univ, true_and, Subtype.exists, exists_prop]
  exact and_iff_right_of_imp fun h ↦ ⟨f, (mem_restrictTotalDegree ..).mpr h.le, rfl⟩

/-- **Number of field roots.** For a polynomial $f$ in $m$ variables over a finite field with
decidable equality, count the points of $F^m$ where its evaluation is zero.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.5, Exercise 9.4, p. 185 (root-count statistic). -/
@[expose] public noncomputable def rootCount [Fintype F] [DecidableEq F]
    (f : MvPolynomial (Fin m) F) : ℕ := (univ.filter fun x ↦ eval x f = 0).card

private lemma balanced {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype B] [DecidableEq B]
    (S : Finset A) (f : A →+ B) (shift : ∀ b, ∃ a, f a = b ∧ ∀ x ∈ S, x + a ∈ S) (b : B) :
    (S.filter (f · = b)).card * Fintype.card B = S.card := by
  classical
  have le (u v : B) : (S.filter (f · = u)).card ≤ (S.filter (f · = v)).card := by
    obtain ⟨a, ha, h⟩ := shift (v - u)
    apply card_le_card_of_injOn (· + a) _ (add_left_injective a).injOn
    intro x hx
    obtain ⟨hx, hu⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h _ hx, by rw [map_add, hu, ha]; abel⟩
  calc
    _ = ∑ _v : B, (S.filter (f · = b)).card := by simp [Nat.mul_comm]
    _ = ∑ v : B, (S.filter (f · = v)).card := sum_congr rfl fun v _ ↦ le_antisymm (le b v) (le v b)
    _ = _ := (card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)).symm

variable [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
private lemma shift_mem [Finite F] {a : MvPolynomial (Fin m) F} (h : a.totalDegree < r) :
    ∀ f ∈ ensemble F m r, f + a ∈ ensemble F m r := by
  intro f hf
  rw [mem_ensemble] at hf ⊢
  exact (totalDegree_add_eq_left_of_totalDegree_lt (hf ▸ h)).trans hf

private lemma one_count (hr : 0 < r) (x : Fin m → F) (b : F) :
    ((ensemble F m r).filter (fun f ↦ eval x f = b)).card * Fintype.card F =
      (ensemble F m r).card := by
  apply balanced _ (eval x).toAddMonoidHom _ b
  intro c
  exact ⟨C c, eval_C c, shift_mem (by simpa only [totalDegree_C] using hr)⟩

/-- **Joint uniformity of two evaluations.** Over a finite field $F$ with decidable equality,
let $S$ consist of all $m$-variable polynomials of exact total degree $r≥2$. At distinct
points $x,y∈F^m$, every ordered pair of prescribed values occurs for exactly $|S|/|F|^2$
polynomials. This is independence of two evaluations, not of the whole value table.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.5, Exercise 9.4, p. 185 (pair-count refinement of the mean). -/
public theorem pair_count (hr : 2 ≤ r) {x y : Fin m → F} (hxy : x ≠ y) (b c : F) :
    ((ensemble F m r).filter (fun f ↦ (eval x f, eval y f) = (b,c))).card * Fintype.card F ^ 2 =
      (ensemble F m r).card := by
  classical
  let L := (eval x).toAddMonoidHom.prod (eval y).toAddMonoidHom
  have h := balanced (ensemble F m r) L (b := (b,c)) (fun z ↦ by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
    let s := (z.2 - z.1) / (y j - x j)
    let g : MvPolynomial (Fin m) F := C z.1 + C s * (X j - C (x j))
    refine ⟨g, Prod.ext ?_ ?_, shift_mem ?_⟩
    · change eval x g = z.1
      simp [g]
    · change eval y g = z.2
      simp only [g, map_add, eval_C, map_mul, map_sub, eval_X, s,
        div_mul_cancel₀ _ (sub_ne_zero.mpr hj.symm)]; abel
    · apply (totalDegree_add ..).trans_lt (max_lt ?_ ?_)
      · rw [totalDegree_C]; omega
      · apply (totalDegree_mul ..).trans_lt
        rw [totalDegree_C, zero_add]
        exact (totalDegree_sub ..).trans_lt (by rw [totalDegree_X, totalDegree_C]; omega))
  change ((ensemble F m r).filter (fun f ↦ (eval x f, eval y f) = (b,c))).card *
    Fintype.card (F × F) = _ at h
  simpa only [Fintype.card_prod, sq] using h

private def hit (f : MvPolynomial (Fin m) F) (x : Fin m → F) : ℚ := if eval x f = 0 then 1 else 0

private lemma sum_hit (f : MvPolynomial (Fin m) F) : ∑ x, hit f x = (rootCount f : ℚ) :=
  sum_boole ..

private lemma avg_at (hr : 0 < r) (x : Fin m → F) :
    ∑ f ∈ ensemble F m r, hit f x = ((ensemble F m r).card : ℚ) / Fintype.card F := by
  simp only [hit, sum_boole]
  apply (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card F : ℚ) ≠ 0)).mpr
  exact_mod_cast one_count hr x 0

private lemma sum_roots (hr : 0 < r) :
    ∑ f ∈ ensemble F m r, (rootCount f : ℚ) =
      (Fintype.card F : ℚ)^m * (((ensemble F m r).card : ℚ) / Fintype.card F) := by
  simp_rw [← sum_hit, sum_comm (s := ensemble F m r) (t := univ), avg_at hr]
  simp [nsmul_eq_mul]

omit [Fintype F] [DecidableEq F] in
private lemma card_pos_ensemble [Finite F] (hm : 0 < m) : 0 < (ensemble F m r).card :=
  card_pos.mpr ⟨X (⟨0, hm⟩ : Fin m) ^ r, (mem_ensemble _).mpr (totalDegree_X_pow ..)⟩

/-- **Mean number of roots at exact total degree.** For a field of $q$ elements with decidable
equality and positive integers $m,r$, choose a formal $m$-variable polynomial uniformly from
those of total degree exactly $r$. Its expected number of roots in $F^m$ is $q^{\max\{m-1,0\}}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.5, Exercise 9.4, p. 185, asks for this mean for $m\ge1$ and
$1\le r\le q-1$. Here it is proved for uniform formal polynomials of exact degree $r$ for every
$r\ge1$, even when distinct polynomials give the same function. -/
public theorem exact_degree_mean (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hm : 0 < m) (hr : 0 < r) :
    (∑ f ∈ ensemble F m r, (rootCount f : ℚ)) / (ensemble F m r).card =
      (Fintype.card F : ℚ) ^ (m - 1) := by
  have hS : ((ensemble F m r).card : ℚ) ≠ 0 := by exact_mod_cast (card_pos_ensemble hm).ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [sum_roots hr, pow_succ, Nat.succ_sub_one]
  field_simp [hS, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

private lemma hit_product (hr : 2 ≤ r) (x y : Fin m → F) :
    let N := ((ensemble F m r).card : ℚ)
    let q := (Fintype.card F : ℚ)
    ∑ f ∈ ensemble F m r, hit f x * hit f y = if x = y then N / q else N / q ^ 2 := by
  intro N q
  by_cases he : x = y
  · subst y
    simp only [ite_true]
    convert avg_at (F := F) (r := r) (by omega) x using 1
    apply sum_congr rfl
    intro f _
    simp only [hit]; split_ifs <;> norm_num
  · rw [ite_eq_right he]
    have hh (f : MvPolynomial (Fin m) F) : hit f x * hit f y =
        if (eval x f, eval y f) = (0,0) then 1 else 0 := by
      by_cases h₁ : eval x f = 0 <;> by_cases h₂ : eval y f = 0 <;> simp [hit, h₁, h₂]
    simp_rw [hh, sum_boole]
    apply (eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).mpr
    dsimp [q, N]; exact_mod_cast pair_count hr he 0 0

private lemma centered_pair (hr : 2 ≤ r) (x y : Fin m → F) :
    let p := 1 / (Fintype.card F : ℚ)
    let N := ((ensemble F m r).card : ℚ)
    ∑ f ∈ ensemble F m r, (hit f x - p) * (hit f y - p) = if x = y then N * p * (1 - p) else 0 := by
  intro p N
  have he (f : MvPolynomial (Fin m) F) : (hit f x - p) * (hit f y - p) =
      hit f x * hit f y - hit f x * p - hit f y * p + p * p := by ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
    avg_at (by omega : 0 < r), avg_at (by omega : 0 < r), hit_product hr, sum_const, nsmul_eq_mul]
  dsimp only [N, p]
  split_ifs <;> ring

/-- **Variance of the number of roots.** Over a finite field of size $q$ with decidable
equality, sample an $m$-variable polynomial uniformly at exact total degree $r$, where
$m≥1$ and $r≥2$. Its root count has variance $q^m(1/q)(1-1/q)$. Pairwise uniformity
suffices, even when $r$ is large enough that distinct polynomials induce the same function.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.5, Exercise 9.4, p. 185 (variance refines the stated mean). -/
public theorem exact_degree_variance (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hm : 0 < m) (hr : 2 ≤ r) :
    let q := (Fintype.card F : ℚ)
    let S := ensemble F m r
    (∑ f ∈ S, ((rootCount f : ℚ) - q ^ (m - 1)) ^ 2) / S.card = q ^ m * (1 / q) * (1 - 1 / q) := by
  intro q S
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS : (S.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos_ensemble (F := F) (r := r) hm).ne'
  have hcenter (f : MvPolynomial (Fin m) F) : (rootCount f : ℚ) - q ^ (m - 1) =
      ∑ x, (hit f x - 1 / q) := by
    rw [sum_sub_distrib, sum_hit, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    congr 1
    change q ^ (m - 1) = q ^ m * (1 / q)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ, Nat.succ_sub_one]; field_simp
  let c (f : MvPolynomial (Fin m) F) (x : Fin m → F) := hit f x - 1 / q
  have hrw (f) : ((rootCount f : ℚ) - q ^ (m - 1)) ^ 2 = ∑ x, ∑ y, c f x * c f y := by
    rw [hcenter, sq, sum_mul]; simp only [c, mul_sum]
  have inner (x y : Fin m → F) : ∑ f ∈ S, c f x * c f y =
      if x = y then S.card * (1 / q) * (1 - 1 / q) else 0 := centered_pair hr x y
  simp_rw [hrw]
  rw [sum_comm]
  simp_rw [sum_comm (s := S) (t := univ), inner, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  change q ^ m * (S.card * (1 / q) * (1 - 1 / q)) / S.card = _
  field_simp

omit [Fintype F] [DecidableEq F] in
private lemma affine_form (f : MvPolynomial (Fin m) F) (hf : f.totalDegree = 1) :
    f = C (f.coeff 0) + ∑ i, C (f.coeff (Finsupp.single i 1)) * X i := by
  classical
  ext d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_sum,
    C_mul_X_eq_monomial, coeff_monomial]
  by_cases hz : d = 0
  · subst d; simp
  rw [ite_eq_right (Ne.symm hz), zero_add]
  by_cases h : ∃ i, d = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := h
    simp only [(Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0)).eq_iff,
      sum_ite_eq', mem_univ, ite_true]
  · have h0 : d.degree ≠ 0 := fun h ↦ hz ((Finsupp.degree_eq_zero_iff d).mp h)
    have h1 : d.degree ≠ 1 := fun h1 ↦ h ((Finsupp.sum_eq_one_iff d).mp h1)
    have h2 : 1 < d.degree := by omega
    rw [coeff_eq_zero_of_totalDegree_lt (hf ▸ h2)]
    exact (sum_eq_zero fun i _ ↦ ite_eq_right (fun he ↦ h ⟨i, he.symm⟩)).symm

/-- **Exact root count for each affine polynomial.** Over a finite field of size $q$ with
decidable equality, every polynomial of exact total degree one in $m≥1$ variables has
$q^{\max\{m-1,0\}}$ field roots. Thus the exact-degree-one ensemble has zero variance.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.5, Exercise 9.4, p. 185 (pointwise affine case of the mean). -/
public theorem rootCount_affine (hm : 0 < m) (f : MvPolynomial (Fin m) F) (hf : f.totalDegree = 1) :
    rootCount f = Fintype.card F ^ (m - 1) := by
  classical
  let a (i : Fin m) := f.coeff (Finsupp.single i 1)
  have hform : f = C (f.coeff 0) + ∑ i, C (a i) * X i := affine_form f hf
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! h
    simp only [h, C_0, zero_mul, sum_const_zero, add_zero] at hform
    have := totalDegree_eq_zero_iff_eq_C.mpr hform
    omega
  let L : (Fin m → F) →+ F := {
    toFun x := ∑ i, a i * x i
    map_zero' := by simp
    map_add' x y := by simp [mul_add, sum_add_distrib] }
  have h := balanced univ L (b := -f.coeff 0) (fun b ↦ by
    refine ⟨Pi.single j (b / a j), ?_, fun _ _ ↦ mem_univ _⟩
    change ∑ i, a i * Pi.single (M := fun _ : Fin m ↦ F) j (b / a j) i = b
    simp [Pi.single_apply, mul_ite, mul_comm (a j) (b / a j), hj])
  have he (x : Fin m → F) : eval x f = 0 ↔ L x = -f.coeff 0 := by
    have heq := congrArg (eval x) hform
    simp only [map_add, eval_C, map_sum, map_mul, eval_X] at heq
    rw [heq]; exact add_eq_zero_iff_eq_neg'
  have hs : univ.filter (fun x ↦ eval x f = 0) = univ.filter (L · = -f.coeff 0) :=
    filter_congr fun x _ ↦ he x
  change (univ.filter fun x ↦ eval x f = 0).card = _
  rw [hs]
  apply Nat.mul_right_cancel (Fintype.card_pos (α := F))
  rw [h, card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_succ, Nat.sub_add_cancel hm]

/-- **Vanishing variance at degree one.** Fix a $q$-element field $F$ with decidable equality.
For $m≥1$, the uniform variance of the root count of formal polynomials of exact
total degree one in $m$ variables is zero, centered at the mean $q^{\max\{m-1,0\}}$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.5, Exercise 9.4, p. 185 (affine case, variance refinement). -/
public theorem affine_variance (F : Type*) [Field F] [Fintype F] [DecidableEq F] (hm : 0 < m) :
    let S := ensemble F m 1
    (∑ f ∈ S, ((rootCount f : ℚ) - (Fintype.card F : ℚ) ^ (m - 1)) ^ 2) / (S.card : ℚ) = 0 := by
  intro S
  rw [sum_eq_zero, zero_div]
  intro f hf
  simp only [rootCount_affine hm f ((mem_ensemble _).mp hf), Nat.cast_pow, sub_self, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]

end MathlibExt.Combinatorics.Coding.RandomPolynomial
