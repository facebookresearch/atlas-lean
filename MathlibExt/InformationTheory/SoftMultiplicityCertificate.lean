/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# The graph-jet interpolation ideal in normal coordinates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162;
§5.2, Theorem 5.19, p. 142. The exercise asks for improved Reed–Solomon list decoding using
multiplicities. The algebraic graph-coefficient criterion here is proved separately; it is not a
claim that the exercise states this basis or finite dimension result. -/

@[expose] public section

namespace InformationTheory.GraphJets

open Polynomial Finset
variable {F I : Type*} [Field F] [Fintype I]

/-- **Graph jets vanish to the assigned orders.**
At each pair $(x_i,b_i)$ translate both variables and require every coefficient of total
degree below $s_i$ to vanish. Translation describes the condition in all characteristics;
ordinary differentiation and factorial division are unnecessary. Order zero imposes nothing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162;
the hint uses this coefficient condition with one common order. The finite graph here permits
different orders. -/
def Vanishes (x b : I → F) (s : I → ℕ) (Q : F[X][X]) := ∀ i u v, u + v < s i →
  (taylor (x i) ((taylor (C (b i)) Q).coeff v)).coeff u = 0

/-- **Univariate divisor for the $j$-th column.**
At site $i$ the coefficient of symbol-degree $j$ must supply the missing $s_i-j$ factors,
truncated at zero. The product is monic, and is one when all assigned orders are at most $j$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162;
the variable column divisors and their exact role in the graph ideal are derived here. -/
noncomputable def divisor (x : I → F) (s : I → ℕ) (j : ℕ) : F[X] :=
  ∏ i, (X - C (x i)) ^ (s i - j)

private abbrev Local (p : F[X]) (r : ℕ) (Q : F[X][X]) := ∀ j, p ^ (r - j) ∣ Q.coeff j

private lemma preserve {p h : F[X]} (hh : p ∣ h) {r : ℕ} {Q : F[X][X]} (H : Local p r Q) :
    Local p r (taylor h Q) := by
  intro j; rw [taylor_coeff, eval_eq_sum_range]; apply dvd_sum; intro t _
  rw [hasseDeriv_coeff, mul_assoc]
  apply dvd_mul_of_dvd_right
  apply dvd_trans (pow_dvd_pow _ (show r - j ≤ (r - (t + j)) + t by omega))
  rw [pow_add]; exact mul_dvd_mul (H _) (pow_dvd_pow_of_dvd hh t)

private lemma translated (x b : F) (r : ℕ) (R : F[X]) (hr : R.eval x = b) (Q : F[X][X]) :
    (∀ u v, u + v < r → (taylor x ((taylor (C b) Q).coeff v)).coeff u = 0) ↔
      Local (X - C x) r (taylor R Q) := by
  have h : (∀ u v, u + v < r → (taylor x ((taylor (C b) Q).coeff v)).coeff u = 0) ↔
      Local (X - C x) r (taylor (C b) Q) := by
    constructor
    · intro h j; rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]; exact fun u hu ↦ h u j (by omega)
    · intro h u v huv; have H := (X_pow_dvd_iff.mp (X_sub_C_pow_dvd_iff.mp (h v))) u (by omega)
      exact H
  rw [h]; constructor
  · intro hp; have eq : X - C x ∣ R - C b := dvd_iff_isRoot.mpr (by simp [IsRoot.def, hr])
    simpa only [taylor_taylor, sub_add_cancel] using preserve eq hp
  · intro hp; have eq : X - C x ∣ C b - R := dvd_iff_isRoot.mpr (by simp [IsRoot.def, hr])
    simpa only [taylor_taylor, sub_add_cancel] using preserve eq hp

/-- **Exact graph-jet membership in coordinates centered at an interpolant.**
Over a field $F$, take distinct sites and any polynomial $R$ with $R(x_i)=b_i$. A bivariate $Q$
satisfies all the graph jets iff every coefficient of $Q(X,Y+R(X))$ in $Y$ is divisible by its
column divisor. No degree hypothesis on $Q$ or $R$ and no field-size bound are needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162;
the translated low coefficients appear in the exercise. This global divisibility equivalence for
heterogeneous orders is proved here. -/
theorem membership (x : I ↪ F) (b : I → F) (s : I → ℕ) (R : F[X]) (hr : ∀ i, R.eval (x i) = b i)
    (Q : F[X][X]) : Vanishes x b s Q ↔ ∀ j, divisor x s j ∣ (taylor R Q).coeff j := by
  constructor
  · intro h j; apply prod_dvd_of_coprime
      (fun i _ l _ ne ↦ ((pairwise_coprime_X_sub_C x.injective) ne).pow)
    exact fun i _ ↦ ((translated (x i) (b i) (s i) R (hr i) Q).mp (h i)) j
  · intro h i; apply (translated (x i) (b i) (s i) R (hr i) Q).mpr; intro j
    exact (dvd_prod_of_mem _ (mem_univ i)).trans (h j)

omit [Fintype I] in
/-- **An interpolating shift exists and its inverse is subtraction.**
Over a field $F$, the Lagrange polynomial through a finite graph is one valid choice of $R$.
Translating back by $-R$ recovers every bivariate polynomial, even with no sites. Membership
consequently cannot depend on which interpolating polynomial was used to form the columns.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Theorem 5.19, p. 142
and §5.5, Problem 5.6(2), p. 162; this coordinate-change statement is specific to the normal form
derived here, not a step credited to the theorem. -/
theorem coordinates [Finite I] (x : I ↪ F) (b : I → F) : ∃ R : F[X], (∀ i, R.eval (x i) = b i) ∧
    ∀ Q : F[X][X], taylor (-R) (taylor R Q) = Q := by
  classical
  let := Fintype.ofFinite I
  exact ⟨Lagrange.interpolate univ x b, fun i ↦ Lagrange.eval_interpolate_at_node b
    x.injective.injOn (mem_univ i), fun Q ↦ by simp [taylor_taylor]⟩

private lemma mon (x : I → F) (s : I → ℕ) (j : ℕ) : (divisor x s j).Monic :=
  monic_prod_of_monic _ _ (fun _ _ ↦ (monic_X_sub_C _).pow _)
private lemma deg (x : I → F) (s : I → ℕ) (j : ℕ) :
    (divisor x s j).degree = ↑(∑ i, (s i - j)) := by
  rw [degree_eq_natDegree (mon x s j).ne_zero]; congr 1
  rw [divisor, natDegree_prod_of_monic _ _ (fun _ _ ↦ (monic_X_sub_C _).pow _)]
  simp [natDegree_pow]
private lemma tail (x : I → F) (s : I → ℕ) {j : ℕ} (h : ∀ i, s i ≤ j) : divisor x s j = 1 := by
  simp [divisor, fun i ↦ Nat.sub_eq_zero_of_le (h i)]

/-- **The graph-jet ideal in the bivariate polynomial ring.**
In coordinates shifted by $R$, impose divisibility by $G_j$ in every column. The divisors
satisfy $G_{j+1}\mid G_j$, so multiplying by a polynomial preserves all column conditions.
With $R$ interpolating the graph, the membership theorem identifies this ideal exactly
with the graph jets; this definition still makes sense without distinctness of the sites.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162;
this ideal structure and diagonal description are local refinements of the uniform multiplicity
setting. -/
noncomputable def graphIdeal (x : I → F) (s : I → ℕ) (R : F[X]) : Ideal F[X][X] where
  carrier := {Q | ∀ j, divisor x s j ∣ (taylor R Q).coeff j}
  zero_mem' := by simp
  add_mem' := by intro P Q hp hq j; rw [map_add, coeff_add]; exact dvd_add (hp j) (hq j)
  smul_mem' := by
    intro P Q hQ j; rw [smul_eq_mul, taylor_mul, coeff_mul]; apply dvd_sum
    intro z hz; have h := mem_antidiagonal.mp hz
    have div : divisor x s j ∣ divisor x s z.2 :=
      prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow _ (by omega)
    exact dvd_mul_of_dvd_right (div.trans (hQ z.2)) _

/-- **Independence of the interpolating shift.**
Over a field $F$ and for distinct sites, two polynomials taking the same prescribed values there
define exactly the same ideal even if their Taylor coefficient lists are different.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162; this independence is proved here for the graph-jet ideal. -/
theorem independent (x : I ↪ F) (b : I → F) (s : I → ℕ) {R T : F[X]}
    (hr : ∀ i, R.eval (x i) = b i) (ht : ∀ i, T.eval (x i) = b i) :
    graphIdeal x s R = graphIdeal x s T := by
  ext Q; exact (membership x b s R hr Q).symm.trans (membership x b s T ht Q)

/-- **Finite triangular generating family.**
Over a field $F$, write $G_j$ for the column divisors and $h$ for an upper bound on all
multiplicities. The ideal is generated by $G_j(X)(Y-R(X))^j$ for $0\le j\le h$. Since $G_h=1$,
its last generator accounts for all higher powers. This is an ideal generating set, not a claim
that the polynomial ring is free over itself on these generators.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162; this finite generation statement for nonuniform graph jets is established here. -/
theorem generators (x : I → F) (s : I → ℕ) (R : F[X]) (h : ℕ) (hs : ∀ i, s i ≤ h) :
    graphIdeal x s R = Ideal.span (Set.range (fun j : Fin (h + 1) ↦
      C (divisor x s j.val) * (X - C R) ^ j.val)) := by
  let g (j : ℕ) := C (divisor x s j) * (X - C R) ^ j
  let J := Ideal.span (Set.range (fun j : Fin (h + 1) ↦ g j.val))
  have mem (j : ℕ) (hj : j ≤ h) : g j ∈ J := Ideal.subset_span ⟨⟨j, by omega⟩, rfl⟩
  apply le_antisymm
  · intro Q hQ; rw [← sum_taylor_eq Q R, sum_def]; apply J.sum_mem
    intro j _; obtain ⟨c, hc⟩ := hQ j
    by_cases small : j ≤ h
    · rw [hc, map_mul]
      simpa only [g, mul_assoc, mul_comm (C c)] using J.mul_mem_left (C c) (mem j small)
    · have last : (X - C R) ^ h ∈ J := by simpa [g, tail x s hs] using mem h le_rfl
      apply J.mul_mem_left; obtain ⟨w, hw⟩ := pow_dvd_pow (X - C R) (le_of_not_ge small)
      rw [hw, mul_comm]; exact J.mul_mem_left w last
  · apply Ideal.span_le.mpr; rintro _ ⟨j, rfl⟩; intro k
    simp only [taylor_mul, taylor_C, taylor_pow, taylor_X_sub_C, coeff_C_mul_X_pow]
    split_ifs with e
    · subst k; exact dvd_refl _
    · exact dvd_zero _

/-- **Column divisor size.**
Over a field $F$, the $j$-th divisor is monic of degree $\sum_i(s_i-j)_+$. Even unit divisors
have the correct ordinary degree zero. This computes the number of residue coordinates in a
column.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162; these column dimensions are local calculations for possibly unequal orders. -/
theorem column_shape (x : I → F) (s : I → ℕ) (j : ℕ) : (divisor x s j).Monic ∧
    (divisor x s j).degree = ↑(∑ i, (s i - j)) := ⟨mon .., deg ..⟩

/-- **Low columns of a canonical coset representative.**
In the translated coordinates retain the first $h$ columns and in each reduce its coefficient
modulo the monic $G_j$. The target consists of independent polynomials of degrees strictly
below $\sum_i(s_i-j)_+$. When all orders are at most $h$, the omitted columns carry no
quotient information. If a column has degree bound zero its residue space is trivial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162; this explicit linear remainder map is proved here for the full interpolation space. -/
noncomputable def residues (x : I → F) (s : I → ℕ) (R : F[X]) (h : ℕ) :
    F[X][X] →ₗ[F] (∀ j : Fin h, degreeLT F (∑ i, (s i - j.val))) := by
  refine LinearMap.pi fun j ↦ ?_
  let L : F[X][X] →ₗ[F] F[X] :=
    (divisor x s j.val).modByMonicHom ∘ₗ ((lcoeff F[X] j.val).restrictScalars F) ∘ₗ
    ((taylor R).restrictScalars F)
  exact L.codRestrict _ fun Q ↦ mem_degreeLT.mpr
    ((degree_modByMonic_lt _ (column_shape x s j.val).1).trans_eq (column_shape x s j.val).2)

/-- **All remainder vectors occur and the kernel is exactly the ideal.**
Over a field $F$, assume $s_i\le h$ throughout. Every legal vector of low-degree residues can be
lifted by assembling its columns, then translating by $-R$. Vanishing residues are equivalent to
membership, hence two bivariate polynomials have the same residues iff their difference is in the
graph ideal. No independence assumption on the jet equations is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162;
this exact kernel and surjectivity are derived for the unbounded graph-jet space, not the
weighted-degree interpolation space in the exercise. -/
theorem normal_form (x : I → F) (s : I → ℕ) (R : F[X]) (h : ℕ) (hs : ∀ i, s i ≤ h) :
    Function.Surjective (residues x s R h) ∧
      (residues x s R h).ker = (graphIdeal x s R).restrictScalars F := by
  constructor
  · intro v; let B := ((degreeLTEquiv F[X] h).symm (fun j ↦ (v j).val)).val
    have col (j : Fin h) : B.coeff j.val = (v j).val :=
      congrFun ((degreeLTEquiv F[X] h).apply_symm_apply (fun i ↦ (v i).val)) j
    refine ⟨taylor (-R) B, ?_⟩; funext j; apply Subtype.ext
    change ((taylor R (taylor (-R) B)).coeff j.val) %ₘ divisor x s j.val = (v j).val
    rw [taylor_taylor, add_neg_cancel, taylor_zero, col, modByMonic_eq_self_iff (mon ..), deg]
    exact mem_degreeLT.mp (v j).property
  · ext Q; change ((residues x s R h) Q = 0) ↔ _
    constructor
    · intro eq j; by_cases hj : j < h
      · exact (modByMonic_eq_zero_iff_dvd (mon ..)).mp
          (congrArg Subtype.val (congrFun eq ⟨j, hj⟩))
      · rw [tail x s (fun i ↦ (hs i).trans (le_of_not_gt hj))]; exact one_dvd _
    · intro hQ; funext j; apply Subtype.ext
      exact (modByMonic_eq_zero_iff_dvd (mon ..)).mpr (hQ j.val)

private lemma count_cols (s : I → ℕ) (h : ℕ) (hs : ∀ i, s i ≤ h) :
    (∑ j : Fin h, ∑ i, (s i - j.val)) = ∑ i, (s i + 1).choose 2 := by
  rw [sum_comm]; apply sum_congr rfl; intro i _; rw [Fin.sum_univ_eq_sum_range (fun j ↦ s i - j)]
  calc _ = ∑ j ∈ range (s i), (s i - j) := (sum_subset (range_mono (hs i)) (fun j _ hj ↦ by
           exact Nat.sub_eq_zero_of_le (by simpa using hj))).symm
       _ = ∑ j ∈ range (s i), (j + 1) := by
           rw [← sum_range_reflect (fun j ↦ j + 1) (s i)]; apply sum_congr rfl
           intro j hj; have := mem_range.mp hj; omega
       _ = _ := by
           rw [Nat.choose_two_right, ← sum_range_id]
           simp only [sum_range_succ' (fun j ↦ j), add_zero]

/-- **Exact codimension and number of graph-jet classes.**
For finite sites over any field, the quotient dimension is the sum of $\binom{s_i+1}{2}$.
Over a finite field of cardinality $q$, the quotient consequently has $q$ to that power
many elements. Distinct abscissae and interpolation of the received symbols identify this
quotient with the actual jet conditions by `membership`; the algebraic dimension formula
for the displayed divisors itself does not need distinctness.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162;
the source asks for a uniform-multiplicity decoding algorithm. This equality of unrestricted
codimensions, rather than a constraint-count upper bound, is proved here. -/
theorem dimension (x : I → F) (s : I → ℕ) (R : F[X]) :
    let V := F[X][X] ⧸ (graphIdeal x s R).restrictScalars F
    Module.finrank F V = ∑ i, (s i + 1).choose 2 ∧
      (Finite F → Nat.card V = Nat.card F ^ (∑ i, (s i + 1).choose 2)) := by
  classical
  let h := univ.sup s; have hs i : s i ≤ h := le_sup (mem_univ i)
  obtain ⟨surj, ker⟩ := normal_form x s R h hs
  let e := (Submodule.quotEquivOfEq _ _ ker.symm).trans
    ((residues x s R h).quotKerEquivOfSurjective surj)
  have rank (j : Fin h) := (degreeLTEquiv F (∑ i, (s i - j.val))).finrank_eq.trans
    ((Module.finrank_pi ..).trans (Fintype.card_fin _))
  let inst (j : Fin h) : Module.Finite F (degreeLT F (∑ i, (s i - j.val))) :=
    (degreeLTEquiv F _).symm.finiteDimensional
  have dim := e.finrank_eq.trans ((Module.finrank_pi_fintype F).trans
    ((sum_congr rfl (fun j _ ↦ rank j)).trans (count_cols s h hs)))
  refine ⟨dim, fun _ ↦ ?_⟩
  let := e.symm.finiteDimensional; rw [Module.natCard_eq_pow_finrank (K := F), dim]

/-- **Unique coefficients in the shifted module basis.**
Over a field $F$, at each outer degree $j$ the basis element is $G_j(X)(Y-R(X))^j$. For a
polynomial in the ideal, its expansion in these elements has unique coefficients in $F[X]$,
encoded as the coefficients of one polynomial $B$. In particular only finitely many multipliers
are nonzero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162;
this column basis and uniqueness for variable multiplicities are derived here, not part of the
uniform interpolation hint. -/
theorem unique_columns (x : I → F) (s : I → ℕ) (R : F[X]) (Q : F[X][X]) :
    Q ∈ graphIdeal x s R ↔ ∃! B : F[X][X], ∀ j,
      (taylor R Q).coeff j = divisor x s j * B.coeff j := by
  classical
  constructor
  · intro h; let P := taylor R Q
    let B := ∑ j ∈ P.support, monomial j (P.coeff j /ₘ divisor x s j)
    have col j : B.coeff j = P.coeff j /ₘ divisor x s j := by
      simp only [B, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, sum_ite_eq']
      split_ifs with hj
      · rfl
      · rw [notMem_support_iff.mp hj, zero_divByMonic]
    have eq j : P.coeff j = divisor x s j * B.coeff j := by
      obtain ⟨c, hc⟩ := h j
      change P.coeff j = _ at hc; rw [col, hc, mul_divByMonic_cancel_left _ (mon ..)]
    refine ⟨B, eq, fun A ha ↦ AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)⟩
    exact mul_left_cancel₀ (mon x s j).ne_zero ((ha j).symm.trans (eq j))
  · rintro ⟨B, hB, _⟩ j; exact ⟨B.coeff j, hB j⟩

omit [Fintype I] in
/-- **Independent prescription of all low translated coefficients.**
At each distinct site one may assign arbitrary field values to every translated coefficient
whose total degree is below the site's order. A single bivariate polynomial realizes all
assignments simultaneously, with no weighted-degree restriction. This is surjectivity on
jets, not simply a sufficient inequality for a homogeneous interpolation problem.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162;
the exercise asks for homogeneous uniform zeros. Independent inhomogeneous jets for distinct
abscissae are a consequence of the quotient computation here. -/
theorem prescribe [Finite I] (x : I ↪ F) (b : I → F) (s : I → ℕ) (data : I → ℕ → ℕ → F) :
    ∃ Q : F[X][X], ∀ i u v, u + v < s i →
      (taylor (x i) ((taylor (C (b i)) Q).coeff v)).coeff u = data i u v := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨R, hr, _⟩ := coordinates x b
  let J := Σ i : I, Σ t : Fin (s i), Fin (t.val + 1)
  let L : F[X][X] →ₗ[F] (J → F) := LinearMap.pi fun j ↦
    (lcoeff F (j.2.1.val - j.2.2.val)) ∘ₗ taylor (x j.1) ∘ₗ
      ((lcoeff F[X] j.2.2.val).restrictScalars F) ∘ₗ ((taylor (C (b j.1))).restrictScalars F)
  have ker : L.ker = (graphIdeal x s R).restrictScalars F := by
    ext Q; change (L Q = 0) ↔ ∀ j, _; rw [← membership x b s R hr]; constructor
    · intro eq i u v huv
      let j : J := ⟨i, ⟨u + v, huv⟩, ⟨v, by change v < u + v + 1; omega⟩⟩
      have H := congrFun eq j
      change (taylor _ ((taylor _ Q).coeff v)).coeff (u + v - v) = 0 at H; simpa using H
    · intro h; funext j; obtain ⟨i, t, v⟩ := j
      exact h i (t.val - v.val) v.val (by have := v.isLt; have := t.isLt; omega)
  have cJ : Fintype.card J = ∑ i, (s i + 1).choose 2 := by
    simp only [J, Fintype.card_sigma, Fintype.card_fin]; apply Finset.sum_congr rfl; intro i _
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ j + 1), Nat.choose_two_right, ← sum_range_id]
    simp only [sum_range_succ' (fun j ↦ j), add_zero]
  have range := L.quotKerEquivRange.finrank_eq.symm.trans
    (Submodule.quotEquivOfEq _ _ ker).finrank_eq
  have onto : Function.Surjective L := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (range.trans ((dimension x s R).1.trans (by rw [Module.finrank_pi, cJ]))))
  obtain ⟨Q, hQ⟩ := onto (fun j ↦ data j.1 (j.2.1.val - j.2.2.val) j.2.2.val)
  refine ⟨Q, fun i u v huv ↦ ?_⟩
  let j : J := ⟨i, ⟨u + v, huv⟩, ⟨v, by change v < u + v + 1; omega⟩⟩
  have H := congrFun hQ j
  change (taylor _ ((taylor _ Q).coeff v)).coeff (u + v - v) = data i (u + v - v) v at H
  simpa using H

end InformationTheory.GraphJets
