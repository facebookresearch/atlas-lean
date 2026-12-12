/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.InformationTheory.Hamming
import MathlibExt.FieldTheory.Finite.NormOneCount
import Mathlib.GroupTheory.Index

/-!
# Horizontal sections of the Hermitian evaluation code

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.23(1),(3)–(5), p. 111; the exercise asks for Hermitian point counts, bivariate
evaluation bounds and code parameters over F_{p²}; here horizontal sections give an exact weight
spectrum and extremizers for a subfamily, not the general intersection or dimension result. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.HermitianHorizontalSpectrum

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra (ZMod p) L]

/-- **Affine Hermitian point set.**
For exponent $p$ and field $L$, retain the pairs $(x,y)$ of field elements satisfying
$y^p+y=x^{p+1}$. The counting theorems use the quadratic extension of the prime field.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.23, equation (5.5), p. 111; the exercise specifies Y^p+Y=X^(p+1) over F_{p²}
for prime p; here the point set is defined for a field and exponent before specializing for
counts. -/
def points (p : ℕ) (L : Type*) [Field L] [Fintype L] [DecidableEq L] : Finset (L × L) :=
  univ.filter fun z ↦ z.2 ^ p + z.2 = z.1 ^ (p + 1)

section Formulas

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]

private lemma tr_formula (h : Module.finrank (ZMod p) F = 2) (y : F) :
    algebraMap (ZMod p) F (Algebra.trace (ZMod p) F y) = y^p + y := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, h, Nat.card_eq_fintype_card, ZMod.card]
  simp [sum_range_succ, add_comm]

private lemma nm_formula (h : Module.finrank (ZMod p) F = 2) (x : F) :
    algebraMap (ZMod p) F (Algebra.norm (ZMod p) x) = x^(p+1) := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow, h, Nat.card_eq_fintype_card, ZMod.card]
  simp [prod_range_succ, pow_succ, mul_comm]

end Formulas

omit [DecidableEq L] in
private lemma size_field (h : Module.finrank (ZMod p) L = 2) : Fintype.card L = p^2 := by
  rw [Module.card_eq_pow_finrank (K := ZMod p), h, ZMod.card]

omit [DecidableEq L] in
private lemma trace_card (h : Module.finrank (ZMod p) L = 2) (a : ZMod p) :
    #{y : L | Algebra.trace (ZMod p) L y = a} = p := by
  classical
  let T := (Algebra.trace (ZMod p) L).toAddMonoidHom
  have hs : Function.Surjective T := Algebra.trace_surjective (ZMod p) L
  have hk := AddSubgroup.card_ker_mul_card_of_surjective (f := T) hs
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card, Nat.card_eq_fintype_card (α := L),
    size_field h] at hk
  have he := Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hs a)
  change Nat.card {y // T y = a} = Nat.card T.ker at he
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, T] using
    he.trans (Nat.eq_of_mul_eq_mul_right (Fact.out : Nat.Prime p).pos (by simpa [sq] using hk))

/-- **One or $p+1$ points on each horizontal line.**
In a quadratic extension of the field of prime order $p$, the line $Y=y$ meets the Hermitian
curve once if $y^p+y=0$ and in $p+1$ distinct points otherwise.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.23(1),(3)–(5), p. 111; the exercise asks for the total point count and
evaluation-code parameters, not individual horizontal slice sizes; here a fixed ordinate over
F_{p²} yields one point for zero trace and p+1 for nonzero trace. -/
theorem horizontal (h : Module.finrank (ZMod p) L = 2) (y : L) :
    #{x : L | y^p + y = x^(p+1)} = if y^p + y = 0 then 1 else p+1 := by
  classical
  by_cases hz : y^p + y = 0
  · rw [ite_eq_left hz]
    calc
      _ = ({0} : Finset L).card := by
        congr 1; ext x; simp [hz, eq_comm (a := (0 : L))]
      _ = _ := card_singleton _
  · rw [ite_eq_right hz]
    obtain ⟨u, hu⟩ := FiniteField.norm_surjective (ZMod p) L (Algebra.trace (ZMod p) L y)
    have he : u^(p+1) = y^p + y := by rw [← nm_formula h, hu, tr_formula h]
    have hu0 : u ≠ 0 := by rintro rfl; simp_all
    calc
      _ = #{v : L | v^(p+1) = 1} := by
        apply card_equiv (Equiv.mulRight₀ u hu0).symm
        intro x
        simp only [mem_filter, mem_univ, true_and]
        change _ ↔ (x * u⁻¹) ^ (p+1) = 1
        rw [← div_eq_mul_inv, div_pow, div_eq_one_iff_eq (pow_ne_zero _ hu0), he, eq_comm]
      _ = _ := FiniteField.card_pow_add_one_eq_one_of_card_eq_sq (size_field h)

omit [Fact p.Prime] [Algebra (ZMod p) L] in
private lemma slice (P : L → Prop) [DecidablePred P] :
    #((points p L).filter fun z ↦ P z.2) = ∑ y ∈ univ.filter P, #{x : L | y^p + y = x^(p+1)} := by
  simp only [points, filter_filter, card_filter, ← univ_product_univ, sum_product]
  rw [sum_comm, sum_filter]
  apply sum_congr rfl; intro y _; by_cases hy : P y <;> simp [hy]

/-- **Number of affine evaluation positions.**
For the quadratic extension of the prime field of order $p$, the affine Hermitian curve has
$p^3$ rational points. Each abscissa contributes a full trace fiber of $p$ ordinates.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.23(1), p. 111; the exercise asks for the number of affine points over F_{p²};
here the count p³ follows by counting the p ordinates over each abscissa. -/
theorem length_points (h : Module.finrank (ZMod p) L = 2) : (points p L).card = p^3 := by
  unfold points
  rw [card_filter, ← univ_product_univ, sum_product]
  have H x : (∑ y : L, if y^p + y = x^(p+1) then 1 else 0) = p := by
    rw [← card_filter]
    convert trace_card h (Algebra.norm (ZMod p) x) using 2
    ext y; simp only [mem_filter, mem_univ, true_and]
    rw [← tr_formula h, ← nm_formula h, (algebraMap (ZMod p) L).injective.eq_iff]
  simp_rw [H]; simp [size_field h, pow_succ]

/-- **Exact spectrum on prescribed horizontal roots.**
In the quadratic extension of the prime field of order $p$, let $B$ be any set of distinct
ordinates. The polynomial $\prod_{b\in B}(Y-b)$ vanishes on exactly $a+(p+1)c$ curve points,
where $a$ and $c$ count its zero-trace and nonzero-trace roots, respectively.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.23(3)–(5), p. 111; the exercise asks for a total-degree weight bound and
parameters of the bivariate evaluation code; here distinct horizontal roots give exactly
a+(p+1)c zeros, separating a trace-zero and c nonzero-trace roots. -/
theorem spectrum (h : Module.finrank (ZMod p) L = 2) (B : Finset L) :
    #((points p L).filter fun z ↦ (∏ b ∈ B, (X - C b : L[X])).eval z.2 = 0) =
      #(B.filter fun b ↦ b^p + b = 0) + #(B.filter fun b ↦ b^p + b ≠ 0) * (p+1) := by
  rw [slice (fun y ↦ (∏ b ∈ B, (X - C b : L[X])).eval y = 0)]; simp_rw [horizontal h]
  simp only [eval_prod, eval_sub, eval_X, eval_C, prod_eq_zero_iff, sub_eq_zero]
  rw [sum_ite]; simp

private lemma root_bound (f : L[X]) (hf : f ≠ 0) : #{y : L | f.eval y = 0} ≤ f.natDegree :=
  card_le_degree_of_subset_roots fun _ hy ↦ (mem_roots hf).mpr (mem_filter.mp hy).2

private lemma card_filter_not {A : Type*} (S : Finset A) (P : A → Prop) [DecidablePred P] :
    (S.filter (fun a ↦ ¬ P a)).card = S.card - (S.filter P).card := by
  have := S.card_filter_add_card_filter_not P; omega

/-- **Horizontal slice footprint for a bivariate message.**
Over the quadratic extension of the prime field of order $p$, write a nonzero message as a
polynomial in $X$ with coefficients in $L[Y]$. Put $a=\deg_X f$, let $c(Y)$ be its leading
coefficient, and let $d$ count the field roots of $c$, so $d\le\deg c$. The number of curve
zeros is at most $d(p+1)+(p^2-d)a$: on the exceptional ordinates use the line size, and on
each other ordinate use the univariate root bound.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.23(3)–(5), p. 111; the exercise asks for a total-degree weight bound and
parameters of the bivariate evaluation code; here slicing a nonzero polynomial of X-degree a at
the d roots of its leading coefficient gives at most d(p+1)+(p²−d)a zeros. -/
theorem footprint (h : Module.finrank (ZMod p) L = 2) (f : Polynomial (L[X])) (hf : f ≠ 0) :
    let d := #{y : L | f.leadingCoeff.eval y = 0}
    d ≤ f.leadingCoeff.natDegree ∧
      #((points p L).filter fun z ↦ (f.map (evalRingHom z.2)).eval z.1 = 0) ≤
        d * (p+1) + (p^2-d) * f.natDegree := by
  intro d
  refine ⟨root_bound _ (leadingCoeff_ne_zero.mpr hf), ?_⟩
  let c (y : L) := f.leadingCoeff.eval y
  let g (y : L) := f.map (evalRingHom y)
  have hb (y : L) : #{x : L | y^p+y = x^(p+1) ∧ (g y).eval x = 0} ≤
      if c y = 0 then p+1 else f.natDegree := by
    by_cases hz : c y = 0
    · rw [ite_eq_left hz]
      exact (card_le_card (fun _ hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩)).trans
        ((horizontal h y).trans_le (by split <;> omega))
    · rw [ite_eq_right hz]
      have hg : g y ≠ 0 := by
        intro he; apply hz
        change (evalRingHom y) (f.coeff f.natDegree) = 0
        rw [← coeff_map, show f.map (evalRingHom y) = 0 from he, coeff_zero]
      exact (card_le_card (fun _ hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩)).trans
        ((root_bound _ hg).trans natDegree_map_le)
  calc
    _ = ∑ y, #{x : L | y^p+y = x^(p+1) ∧ (g y).eval x = 0} := by
      simp only [points, filter_filter, card_filter, ← univ_product_univ, sum_product]
      rw [sum_comm]
    _ ≤ ∑ y, if c y = 0 then p+1 else f.natDegree := sum_le_sum fun y _ ↦ hb y
    _ = _ := by rw [sum_ite]; simp [d, c, size_field h, card_filter_not]

/-- **Exact weight of an extremal horizontal evaluation.**
For the Hermitian curve over the quadratic extension of the prime field of order $p$, let
$\ell\le p^2-p$. There are $\ell$ distinct nonzero-trace ordinates whose monic horizontal
product has degree $\ell$ and Hamming weight $p^3-\ell(p+1)$. This includes all low orders
$\ell\le p-1$ and gives an upper bound on the full code distance whenever the word is nonzero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.23(3)–(5), p. 111; the exercise asks for a total-degree weight bound and
parameters of the bivariate evaluation code; here a monic horizontal product realizes weight
p³−ℓ(p+1) for ℓ≤p²−p, an upper witness rather than a full-code lower bound. -/
theorem extremizer (h : Module.finrank (ZMod p) L = 2) (ℓ : ℕ) (hℓ : ℓ ≤ p ^ 2 - p) :
    ∃ B : Finset L, B.card = ℓ ∧ (∀ b ∈ B, b^p+b ≠ 0) ∧
      let f := ∏ b ∈ B, (X - C b : L[X])
      f.Monic ∧ f.natDegree = ℓ ∧
        #((points p L).filter fun z ↦ f.eval z.2 = 0) = ℓ * (p+1) ∧
        #((points p L).filter fun z ↦ f.eval z.2 ≠ 0) = p^3 - ℓ * (p+1) := by
  have ht : #{b : L | b^p+b = 0} = p := by
    convert trace_card h 0 using 2
    ext b; simp only [mem_filter, mem_univ, true_and, ← tr_formula h, map_eq_zero]
  let U := univ.filter (fun b : L ↦ b^p+b ≠ 0)
  have hu : U.card = p^2-p := by simp [U, card_filter_not, ht, size_field h]
  obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (s := U) (hu ▸ hℓ)
  have hb b (hm : b ∈ B) : b^p+b ≠ 0 := (mem_filter.mp (hB hm)).2
  have h₀ : B.filter (fun b ↦ b^p+b = 0) = ∅ := filter_eq_empty_iff.mpr hb
  have h₁ : B.filter (fun b ↦ b^p+b ≠ 0) = B := filter_true_of_mem hb
  have hz := spectrum h B
  rw [h₀, h₁, card_empty, zero_add, hc] at hz
  refine ⟨B, hc, hb, monic_prod_of_monic _ _ (fun b _ ↦ monic_X_sub_C b), ?_, hz, ?_⟩
  · rw [natDegree_prod_of_monic _ _ (fun b _ ↦ monic_X_sub_C b)]; simp [hc]
  · rw [card_filter_not, length_points h, hz]

/-- **Minimum distance within the horizontal evaluation family.**
In the quadratic extension of the prime field of order $p$, any two distinct univariate
messages in $Y$ of degrees at most $\ell$ differ on at least $\max\{p^3-\ell(p+1),0\}$ positions.
Together with the monic extremizer and the zero message, this is sharp for $\ell\le p^2-p$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.23(3)–(5), p. 111; the exercise asks for a total-degree weight bound and
parameters of the bivariate evaluation code; here the distance lower bound is proved for the
Y-only family and attained for ℓ≤p²−p. -/
theorem horizontal_distance (h : Module.finrank (ZMod p) L = 2) (f g : L[X]) {ℓ : ℕ}
    (hne : f ≠ g) (hf : f.natDegree ≤ ℓ) (hg : g.natDegree ≤ ℓ) :
    p^3 - ℓ * (p+1) ≤ #((points p L).filter fun z ↦ f.eval z.2 ≠ g.eval z.2) := by
  let R := univ.filter fun y : L ↦ f.eval y = g.eval y
  have hr : R.card ≤ ℓ := by
    have H := root_bound (f-g) (sub_ne_zero.mpr hne)
    simp only [eval_sub, sub_eq_zero] at H
    exact H.trans (by simpa using natDegree_sub_le_of_le hf hg)
  have ha : #((points p L).filter fun z ↦ f.eval z.2 = g.eval z.2) ≤ ℓ * (p+1) := calc
    _ = _ := slice (fun y ↦ f.eval y = g.eval y)
    _ ≤ ∑ _y ∈ R, (p+1) := sum_le_sum fun y _ ↦ (horizontal h y).trans_le (by split <;> omega)
    _ = R.card * (p+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hr
  rw [card_filter_not, length_points h]; omega

omit [Algebra (ZMod p) L] in
private lemma graph_zeros (g : L[X]) :
    #((points p L).filter fun z ↦ z.2 = g.eval z.1) ≤ max (p+1) (p*g.natDegree) := by
  let A := (X : L[X])^(p+1)
  let B := g^p + g
  have hp := (Fact.out : Nat.Prime p).one_lt
  have ha : A.natDegree = p+1 := natDegree_X_pow ..
  have hb : B.natDegree ≤ p*g.natDegree := by
    apply (natDegree_add_le ..).trans (max_le _ _)
    · simp [natDegree_pow]
    · nlinarith
  have hne : A ≠ B := by
    intro he
    have hh := congrArg natDegree he
    rw [ha] at hh
    by_cases hd : g.natDegree ≤ 1
    · nlinarith [Nat.mul_le_mul_left p hd]
    · have hg : g.natDegree < (g^p).natDegree := by rw [natDegree_pow]; nlinarith
      rw [show B.natDegree = (g^p).natDegree from natDegree_add_eq_left_of_natDegree_lt hg,
        natDegree_pow] at hh
      nlinarith [Nat.mul_le_mul_left p (show 2 ≤ g.natDegree by omega)]
  calc
    _ ≤ #{x : L | (A-B).eval x = 0} := by
      apply card_le_card_of_injOn Prod.fst
      · intro z hz
        obtain ⟨hz, hy⟩ := mem_filter.mp hz
        have he := (mem_filter.mp hz).2
        change z.2^p + z.2 = z.1^(p+1) at he
        simpa [A, B, sub_eq_zero, ← hy] using he.symm
      · intro u hu v hv hx
        exact Prod.ext hx ((mem_filter.mp hu).2.trans (hx ▸ (mem_filter.mp hv).2.symm))
    _ ≤ (A-B).natDegree := root_bound _ (sub_ne_zero.mpr hne)
    _ ≤ _ := natDegree_sub_le_of_le ha.le hb

omit [Algebra (ZMod p) L] in
/-- **Intersection bound for products of polynomial graphs.**
On the Hermitian curve in a finite field of prime characteristic $p$ (in fact the argument
works over any finite field for prime exponent $p$), consider any product of factors
$Y-g_i(X)$. Its zeros on the curve number at most $\sum_i\max(p+1,p\deg g_i)$, including
repeated factors. Each summand is at most $p+1$ times the plane degree of that factor. Thus
horizontal extremizers are sharp even among products of affine graph factors; higher-degree
graphs are allowed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.23(3)–(5), p. 111; the exercise asks for a total-degree weight bound and
parameters of the bivariate evaluation code; here products of graph factors Y−g_i(X) have at
most Σ_i max(p+1,p deg g_i) zeros; this is a special intersection bound. -/
theorem graph_product {I : Type*} (S : Finset I) (g : I → L[X]) :
    #((points p L).filter fun z ↦ (∏ i ∈ S, (z.2 - (g i).eval z.1)) = 0) ≤
      ∑ i ∈ S, max (p+1) (p*(g i).natDegree) := by
  classical
  let Z (i : I) := (points p L).filter fun z ↦ z.2 = (g i).eval z.1
  calc
    _ ≤ (S.biUnion Z).card := by
      apply card_le_card
      intro z hz
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      obtain ⟨i, hi, hr⟩ := prod_eq_zero_iff.mp he
      exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hz, sub_eq_zero.mp hr⟩⟩
    _ ≤ ∑ i ∈ S, (Z i).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun i _ ↦ graph_zeros (g i)

end MathlibExt.Combinatorics.Coding.HermitianHorizontalSpectrum
