/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Hermitian evaluation messages with a total-degree cutoff

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.23(4)–(5), p. 111.
-/

namespace MathlibExt.Combinatorics.Coding.HermitianMessages

open MvPolynomial Finset Module

/-- **Normal-form message space.** Over a field $K$, use variables $X,Y$ (indices zero and
one). For natural bounds $p,ℓ$, allow the monomials $X^aY^b$ satisfying $a≤p$ and $a+b≤ℓ$.
The resulting space is a linear subspace of the formal bivariate polynomial ring.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.23(4), p. 111. The exercise specifies the
degree-bounded space over F_(p²) with prime p and ℓ≥1. Here the monomial subspace is defined
for any field and natural bounds. -/
@[expose] public noncomputable def messages (K : Type*) [Field K] (p ℓ : ℕ) :
    Submodule K (MvPolynomial (Fin 2) K) := restrictSupport K {d | d 0 ≤ p ∧ d 0 + d 1 ≤ ℓ}

/-- **Degree characterization of messages.** For a field $K$ and natural $p,ℓ$, a formal
bivariate polynomial is in the message space exactly when its $X$-degree is at most $p$ and
its total degree is at most $ℓ$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.23(4), p. 111. It defines the space by two degree
inequalities. Here their equivalence with the formal monomial-span definition is proved over
any field. -/
public theorem mem_messages {K : Type*} [Field K] {p ℓ : ℕ} (f : MvPolynomial (Fin 2) K) :
    f ∈ messages K p ℓ ↔ degreeOf 0 f ≤ p ∧ f.totalDegree ≤ ℓ := by
  have he (d : Fin 2 →₀ ℕ) : (d.sum fun _ i ↦ i) = d 0 + d 1 :=
    (Finsupp.sum_fintype d (fun _ i ↦ i) (by simp)).trans (Fin.sum_univ_two d)
  rw [messages, mem_restrictSupport_iff, degreeOf_le_iff, totalDegree, Finset.sup_le_iff]
  simp only [Set.subset_def, Set.mem_ofPred_eq, mem_coe, he]
  grind

private noncomputable def indices (p ℓ : ℕ) : {d : Fin 2 →₀ ℕ // d 0 ≤ p ∧ d 0 + d 1 ≤ ℓ} ≃
    Σ a : Fin (min p ℓ + 1), Fin (ℓ + 1 - a.val) where
  toFun d := ⟨⟨d.val 0, by have := d.property; omega⟩,
    ⟨d.val 1, by change d.val 1 < ℓ + 1 - d.val 0; have := d.property; omega⟩⟩
  invFun z := ⟨Finsupp.equivFunOnFinite.symm ![z.1.val, z.2.val], by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have := z.1.isLt; have := z.2.isLt; omega⟩
  left_inv d := by apply Subtype.ext; ext i; fin_cases i <;> rfl
  right_inv z := by rcases z with ⟨a,b⟩; rfl

/-- **Dimension for every degree cutoff.** For a field $K$ and natural numbers $p,ℓ$, put
$s=\min(p,ℓ)$. The message space has dimension $\sum_{a=0}^s(ℓ+1-a)$, or equivalently
$(s+1)(ℓ+1)-s(s+1)/2$. The summands and the final subtraction are nonnegative. In particular,
when $ℓ<p$ the full triangle contributes, rather than $p+1$ rows.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.23(4), p. 111. It asks for the formula using p+1
rows. Here the count uses s=min(p,ℓ) and gives the triangular count when ℓ<p, over any field
and also at ℓ=0.
-/
public theorem dimension (K : Type*) [Field K] (p ℓ : ℕ) :
    let s := min p ℓ
    finrank K (messages K p ℓ) = ∑ a ∈ range (s + 1), (ℓ + 1 - a) ∧
      finrank K (messages K p ℓ) = (s + 1) * (ℓ + 1) - (s + 1) * s / 2 := by
  classical
  intro s
  let E := indices p ℓ
  let := Fintype.ofEquiv _ E.symm
  let B := (basisRestrictSupport K {d : Fin 2 →₀ ℕ | d 0 ≤ p ∧ d 0 + d 1 ≤ ℓ}).reindex E
  have h : finrank K (messages K p ℓ) = ∑ a ∈ range (s + 1), (ℓ + 1 - a) := by
    rw [show finrank K (messages K p ℓ) = _ from finrank_eq_card_basis B, Fintype.card_sigma]
    simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range, s]
  refine ⟨h, h.trans ?_⟩
  rw [sum_tsub_distrib _ (fun a ha ↦ by have := mem_range.mp ha; dsimp [s] at this; omega),
    sum_const, card_range, Nat.nsmul_eq_mul, sum_range_id, Nat.add_sub_cancel]

/-- **Affine Hermitian coordinates.** For a field $K$ and natural exponent $p$, points are
ordered coordinate pairs $(x,y)$ over $K$ satisfying $y^p+y=x^{p+1}$. No projective point is
included.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.23, (5.5), p. 111. The source takes affine
solutions over F_(p²) for prime p; the coordinate type here uses the same equation over any
field with any natural exponent. -/
public abbrev Points (K : Type*) [Field K] (p : ℕ) :=
  {z : Fin 2 → K // z 1 ^ p + z 1 = z 0 ^ (p + 1)}

private lemma length_aux (F K : Type*) [Field F] [Field K] [Fintype F] [Finite K] [Algebra F K]
    (hK : finrank F K = 2) : Nat.card (Points K (Fintype.card F)) = Fintype.card F ^ 3 := by
  classical
  let := Fintype.ofFinite K
  let p := Fintype.card F
  let tr := Algebra.trace F K
  have ht (y : K) : algebraMap F K (tr y) = y ^ p + y := by
    rw [show tr = _ from rfl, FiniteField.algebraMap_trace_eq_sum_pow, hK, Nat.card_eq_fintype_card]
    simp [sum_range_succ, p, add_comm]
  have hn (x : K) : algebraMap F K (Algebra.norm F x) = x ^ (p + 1) := by
    rw [FiniteField.algebraMap_norm_eq_prod_pow, hK, Nat.card_eq_fintype_card]
    simp [prod_range_succ, p, pow_succ, mul_comm]
  let T (x : K) := {y : K // tr y = Algebra.norm F x}
  let e : Points K p ≃ Σ x : K, T x := {
    toFun z := ⟨z.val 0, z.val 1, (algebraMap F K).injective (by rw [ht, hn]; exact z.property)⟩
    invFun z := ⟨![z.1,z.2.val], by change z.2.val ^ p + z.2.val = z.1 ^ (p + 1)
                                    rw [← ht, ← hn, z.2.property]⟩
    left_inv z := by apply Subtype.ext; funext i; fin_cases i <;> rfl
    right_inv z := by rcases z with ⟨x,y,hy⟩; rfl }
  have hs : Function.Surjective tr.toAddMonoidHom := Algebra.trace_surjective F K
  have hcard : Nat.card K = p ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F), hK, Nat.card_eq_fintype_card]
  have hker := AddSubgroup.card_ker_mul_card_of_surjective hs
  rw [Nat.card_eq_fintype_card (α := F), hcard] at hker
  have heq : Nat.card tr.toAddMonoidHom.ker = p := Nat.mul_right_cancel Fintype.card_pos (by
    simpa only [sq] using hker)
  have hf (x : K) : Nat.card (T x) = p := (Nat.card_congr
    (AddMonoidHom.fiberEquivKerOfSurjective hs (Algebra.norm F x))).trans heq
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [hf, sum_const, card_univ, Nat.nsmul_eq_mul, Fintype.card_eq_nat_card (α := K), hcard]
  ring

/-- **Hermitian evaluation map.** Given a field $K$ and natural parameters $p,ℓ$, evaluate
each message polynomial (total degree at most $ℓ$, $X$-degree at most $p$) at every affine
point satisfying $y^p+y=x^{p+1}$. The image is a linear code over $K$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.23(3)–(5), p. 111. The exercise specifies
evaluation on the affine Hermitian points over F_(p²). The linear evaluation map here is
defined on the bounded message space over any field. -/
@[expose] public noncomputable def encode (K : Type*) [Field K] (p ℓ : ℕ) :
    messages K p ℓ →ₗ[K] (Points K p → K) :=
  LinearMap.pi fun z ↦ (aeval z.val).toLinearMap.comp (messages K p ℓ).subtype

private lemma grid_zeros {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (f : MvPolynomial (Fin 2) K)
    (hf : f ≠ 0) : (univ.filter fun z ↦ eval z f = 0).card ≤ f.totalDegree * Fintype.card K := by
  have h := schwartz_zippel_totalDegree hf (univ : Finset K)
  simp only [Fintype.piFinset_univ, card_univ] at h
  have hp : (0 : ℚ≥0) < Fintype.card K := by exact_mod_cast (Fintype.card_pos (α := K))
  rw [div_le_div_iff₀ (pow_pos hp 2) hp, sq, ← mul_assoc, mul_le_mul_iff_left₀ hp] at h
  exact_mod_cast h

private lemma weight_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K] {p ℓ : ℕ}
    (hK : Fintype.card K = p ^ 2) (hN : Fintype.card (Points K p) = p ^ 3)
    (f : messages K p ℓ) (hf : f.val ≠ 0) :
    p ^ 3 ≤ hammingNorm (encode K p ℓ f) + ℓ * p ^ 2 := by
  classical
  let S := univ.filter fun z : Points K p ↦ eval z.val f.val = 0
  have hs : S.card ≤ ℓ * p ^ 2 := calc
    _ ≤ (univ.filter fun z ↦ eval z f.val = 0).card := card_le_card_of_injOn Subtype.val
      (fun z hz ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩) Subtype.val_injective.injOn
    _ ≤ f.val.totalDegree * Fintype.card K := grid_zeros f.val hf
    _ ≤ _ := hK ▸ Nat.mul_le_mul_right _ ((mem_messages f.val).mp f.property).2
  have h := card_filter_add_card_filter_not (s := univ) (fun z : Points K p ↦ eval z.val f.val = 0)
  rw [card_univ, hN] at h
  change S.card + hammingNorm (encode K p ℓ f) = _ at h
  omega

/-- **Low-degree Hermitian evaluation parameters.** Take a quadratic extension $K/F$ with
$|F|=p$ finite, and equip $K$ with decidable equality and a finite enumeration. Assume
$0≤ℓ<p$. The affine Hermitian evaluation code has length $p^3$. Evaluation is injective
on messages of total degree at most $ℓ$ and $X$-degree at most $p$, so its dimension is
$\sum_{a=0}^{ℓ}(ℓ+1-a)$. Distinct image words have Hamming distance at least $p^2(p-ℓ)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.23(1),(4)–(5), p. 111. For prime p the exercise
asks for length p³ and designed distance ≥p³−ℓ(p+1). Here ℓ<p over a quadratic finite-field
extension with base order p, the dimension is triangular, and the grid argument gives the
weaker bound p²(p−ℓ). -/
public theorem low_degree_parameters (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] (hK : finrank F K = 2) {ℓ : ℕ} (hℓ : ℓ < Fintype.card F) :
    let p := Fintype.card F
    let ev := encode K p ℓ
    Fintype.card (Points K p) = p ^ 3 ∧ Function.Injective ev ∧
      finrank K ev.range = ∑ a ∈ range (ℓ + 1), (ℓ + 1 - a) ∧
      ∀ u ∈ ev.range, ∀ v ∈ ev.range, u ≠ v → p ^ 2 * (p - ℓ) ≤ hammingDist u v := by
  intro p ev
  have hN : Fintype.card (Points K p) = p ^ 3 := Fintype.card_eq_nat_card.trans (length_aux F K hK)
  have hc : Fintype.card K = p ^ 2 := (Module.card_eq_pow_finrank (K := F)).trans (by rw [hK])
  change ℓ < p at hℓ
  have hp : 0 < p ^ 2 := pow_pos Fintype.card_pos _
  have he (f : messages K p ℓ) (hf : f.val ≠ 0) : p ^ 2 * (p - ℓ) ≤ hammingNorm (ev f) := by
    have h := weight_bound hc hN f hf
    change p ^ 3 ≤ hammingNorm (ev f) + ℓ * p ^ 2 at h
    rw [Nat.mul_sub, show p ^ 2 * p = p ^ 3 by ring, Nat.mul_comm _ ℓ]; omega
  have hi : Function.Injective ev := by
    intro f g hfg
    by_contra hn
    have h := he (f - g) (fun hh ↦ hn (Subtype.ext (sub_eq_zero.mp hh)))
    rw [map_sub, hfg, sub_self, hammingNorm_zero] at h
    exact (Nat.not_le_of_lt (Nat.mul_pos hp (Nat.sub_pos_of_lt hℓ))) h
  refine ⟨hN, hi, (LinearMap.finrank_range_of_inj hi).trans ?_, ?_⟩
  · simpa only [min_eq_right hℓ.le] using (dimension K p ℓ).1
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hfg
    have hn : ((f - g : messages K p ℓ) : MvPolynomial (Fin 2) K) ≠ 0 :=
      fun h ↦ hfg (congrArg ev (Subtype.ext (sub_eq_zero.mp h)))
    have h := he (f - g) hn
    rwa [map_sub, show hammingNorm (ev f - ev g) = hammingDist (ev f) (ev g) by
      simp only [hammingNorm, hammingDist, Pi.sub_apply, ne_eq, sub_eq_zero]] at h

private lemma affine_form {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K)
    (h : f.totalDegree ≤ 1) :
    ∃ a b c : K, f = C a + C b * X 0 + C c * X 1 := by
  classical
  refine ⟨f.coeff 0, f.coeff (Finsupp.single 0 1), f.coeff (Finsupp.single 1 1), ?_⟩
  ext d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, C_mul_X_eq_monomial,
    coeff_monomial]
  by_cases hz : d = 0
  · subst d; simp
  rw [ite_eq_right (Ne.symm hz), zero_add]
  by_cases hh : ∃ i, d = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := hh
    fin_cases i <;> simp [Finsupp.single_eq_single_iff]
  · have hd : 1 < d.degree := by
      have h0 := mt (Finsupp.degree_eq_zero_iff d).mp hz
      have h1 : d.degree ≠ 1 := fun he ↦ hh ((Finsupp.sum_eq_one_iff d).mp he)
      omega
    rw [coeff_eq_zero_of_totalDegree_lt (h.trans_lt hd), ite_eq_right (fun he ↦ hh ⟨0, he.symm⟩),
      ite_eq_right (fun he ↦ hh ⟨1, he.symm⟩), zero_add]

private lemma affine_zeros {K : Type*} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} (hp : 1 < p)
    (f : messages K p 1) (hf : f.val ≠ 0) :
    (univ.filter (fun z : Points K p ↦ eval z.val f.val = 0)).card ≤ p + 1 := by
  classical
  obtain ⟨a, b, c, he⟩ := affine_form f.val ((mem_messages _).mp f.property).2
  let Z := univ.filter fun z : Points K p ↦ eval z.val f.val = 0
  have hZ (z : Points K p) (hz : z ∈ Z) : a + b * z.val 0 + c * z.val 1 = 0 := by
    simpa only [he, map_add, map_mul, eval_C, eval_X] using (mem_filter.mp hz).2
  have count (i : Fin 2) (P : Polynomial K) (hP : P ≠ 0)
      (hr : ∀ z ∈ Z, P.IsRoot (z.val i)) (hi : Set.InjOn (fun z : Points K p ↦ z.val i) Z) :
      Z.card ≤ P.natDegree :=
    (card_le_card_of_injOn _ (fun z hz ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr
      (hr z hz))) hi).trans (Multiset.toFinset_card_le _ |>.trans (Polynomial.card_roots' P))
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · subst b
      have ha : a ≠ 0 := fun h ↦ hf (by simp [he, h])
      have hz : Z = ∅ := eq_empty_iff_forall_notMem.mpr fun z h ↦ ha (by simpa using hZ z h)
      change Z.card ≤ _; simp [hz]
    · let x := -a / b
      have hx (z : Points K p) (hz : z ∈ Z) : z.val 0 = x := by
        apply (eq_div_iff hb).mpr
        linear_combination hZ z hz
      let P : Polynomial K := Polynomial.X ^ p + Polynomial.X - Polynomial.C (x ^ (p + 1))
      have hd : P.natDegree = p := by
        dsimp only [P]
        rw [sub_eq_add_neg, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt,
          Polynomial.natDegree_X_pow]
        exact (Polynomial.natDegree_add_le ..).trans_lt (by simpa using hp)
      apply (count 1 P (fun h ↦ by simp [h] at hd; omega) ?_ ?_).trans (hd.le.trans (Nat.le_succ p))
      · intro z hz
        simpa only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, ← hx z hz] using
          z.property
      · intro z hz w hw hy
        apply Subtype.ext; funext i; fin_cases i
        · exact (hx z hz).trans (hx w hw).symm
        · exact hy
  · let L : Polynomial K := Polynomial.C (-a / c) + Polynomial.C (-b / c) * Polynomial.X
    have hy (z : Points K p) (hz : z ∈ Z) : L.eval (z.val 0) = z.val 1 := by
      simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp; linear_combination -(hZ z hz)
    let P := Polynomial.X ^ (p + 1) - (L ^ p + L)
    have hL : L.natDegree ≤ 1 := (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X.le))
    have hd : P.natDegree = p + 1 := by
      rw [show P = _ from rfl, Polynomial.natDegree_sub_eq_left_of_natDegree_lt,
        Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_X_pow]
      apply (Polynomial.natDegree_add_le ..).trans_lt (max_lt ?_ (by omega))
      rw [Polynomial.natDegree_pow]; nlinarith
    apply (count 0 P (fun h ↦ by simp [h] at hd) ?_ ?_).trans hd.le
    · intro z hz
      simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_pow,
        Polynomial.eval_X, hy z hz, sub_eq_zero, z.property]
    · intro z hz w hw hx
      apply Subtype.ext; funext i; fin_cases i
      · exact hx
      · exact (hy z hz).symm.trans ((congrArg L.eval hx).trans (hy w hw))

/-- **Designed distance for affine messages.** Over a quadratic extension $K/F$ of finite
fields with $|F|=p$, take cutoff $ℓ=1$ and enumerate $K$ with decidable equality. Distinct
words in the Hermitian evaluation code disagree on at least $p^3-(p+1)$ affine points
(the difference is nonnegative). A nonvertical line meets the curve in at most $p+1$ points
by substitution into the equation; a vertical line meets it in at most $p$ points.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.23(3),(5), p. 111. The exercise asks for distance
at least p³−ℓ(p+1) for prime p. Here the ℓ=1 case is proved directly by line intersections for
quadratic extensions of any finite base field. -/
public theorem affine_distance (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] (hK : finrank F K = 2) :
    let p := Fintype.card F
    let ev := encode K p 1
    ∀ u ∈ ev.range, ∀ v ∈ ev.range, u ≠ v → p ^ 3 - (p + 1) ≤ hammingDist u v := by
  classical
  intro p ev
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hn
  have hne : ((f - g : messages K p 1) : MvPolynomial (Fin 2) K) ≠ 0 :=
    fun h ↦ hn (congrArg ev (Subtype.ext (sub_eq_zero.mp h)))
  have h := affine_zeros Fintype.one_lt_card (f - g) hne
  have hc := card_filter_add_card_filter_not (s := univ) (fun z : Points K p ↦
    eval z.val (f - g : messages K p 1).val = 0)
  rw [card_univ, Fintype.card_eq_nat_card, length_aux F K hK] at hc
  have hd : (univ.filter (fun z : Points K p ↦
      ¬ eval z.val (f - g : messages K p 1).val = 0)).card = hammingDist (ev f) (ev g) := by
    simp only [Submodule.coe_sub, map_sub, sub_eq_zero]; rfl
  rw [hd] at hc
  apply Nat.sub_le_of_le_add
  rw [← hc, Nat.add_comm _ (hammingDist _ _)]
  exact Nat.add_le_add_left h _

end MathlibExt.Combinatorics.Coding.HermitianMessages
