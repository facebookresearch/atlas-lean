/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.Polynomial
import MathlibExt.FieldTheory.HermiteDickson

/-!
# Local permutation polynomials over finite fields

A local permutation polynomial induces a bijection in each variable when the other
variables are fixed. This file proves the existence of such a polynomial attaining
total degree `n * (q - 2)` in the reduced representation.

The proof is copied from this repository's formalization of Gutierrez and Jiménez Urroz's
paper *Permutation and local permutation polynomials of maximum degree*,
Afrika Matematika 36 (2025) 45, doi:10.1007/s13370-025-01247-3, Theorem 6.
See `FormalizedPapers/Algebra/GutierrezJimenezUrroz2025/LocalPermutationPolynomials/MaximumDegree.lean`.
The legacy Lean producer is unknown.
-/

namespace MvPolynomial

open scoped BigOperators

universe u

private def Latin {K : Type u} {n : ℕ} (f : (Fin n → K) → K) : Prop :=
  ∀ (i : Fin n) (a : Fin n → K),
    Function.Bijective (fun x => f (Function.update a i x))

private noncomputable def moment {K : Type u} [Field K] [Fintype K]
    {n : ℕ} (f : (Fin n → K) → K) : K :=
  ∑ a : Fin n → K, (∏ i, a i) * f a

private lemma sum_id {K : Type u} [Field K] [Fintype K]
    (hq : 3 < Fintype.card K) : ∑ x : K, x = 0 := by
  simpa using FiniteField.sum_pow_lt_card_sub_one K 1 (by omega)

private lemma simultaneous_difference {K : Type u} {α : Type*} (u v : α → K)
    (hu : ∃ a b, u a ≠ u b) (hv : ∃ a b, v a ≠ v b) :
    ∃ a b, u a ≠ u b ∧ v a ≠ v b := by
  obtain ⟨a, b, hab⟩ := hu
  by_cases hvab : v a = v b
  · obtain ⟨c, d, hcd⟩ := hv
    have hex : ∃ c, v a ≠ v c := by
      by_cases hac : v a = v c
      · exact ⟨d, fun had => hcd (hac.symm.trans had)⟩
      · exact ⟨c, hac⟩
    obtain ⟨c, hac⟩ := hex
    by_cases huac : u a = u c
    · exact ⟨b, c, fun hbc => hab (huac.trans hbc.symm),
        fun hbc => hac (hvab.trans hbc)⟩
    · exact ⟨a, c, huac, hac⟩
  · exact ⟨a, b, hab, hvab⟩

private lemma sum_swap {K : Type u} [Field K] [Fintype K]
    [DecidableEq K] (u v : K → K) (a b : K) (hab : a ≠ b) :
    (∑ x, u x * v (Equiv.swap a b x)) =
      (∑ x, u x * v x) + (u a - u b) * (v b - v a) := by
  classical
  have hpoint (x : K) :
      u x * v (Equiv.swap a b x) = u x * v x +
        (if x = a then u a * (v b - v a) else 0) +
        (if x = b then u b * (v a - v b) else 0) := by
    by_cases ha : x = a
    · subst x
      simp only [Equiv.swap_apply_left, ite_true, ite_eq_right hab]
      ring
    · by_cases hb : x = b
      · subst x
        simp only [Equiv.swap_apply_right, ite_eq_right ha, ite_true]
        ring
      · simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]
  simp_rw [hpoint, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma exists_pairing {K : Type u} [Field K] [Fintype K] (u v : K → K)
    (hu : ∃ a b, u a ≠ u b) (hv : ∃ a b, v a ≠ v b) :
    ∃ e : Equiv.Perm K, (∑ x, u x * v (e x)) ≠ 0 := by
  classical
  by_cases h : (∑ x, u x * v x) = 0
  · obtain ⟨a, b, huab, hvab⟩ := simultaneous_difference u v hu hv
    have hab : a ≠ b := fun he => huab (congrArg u he)
    refine ⟨Equiv.swap a b, ?_⟩
    rw [sum_swap u v a b hab, h, zero_add]
    exact mul_ne_zero (sub_ne_zero.mpr huab) (sub_ne_zero.mpr hvab.symm)
  · exact ⟨Equiv.refl K, h⟩

private lemma exists_outside_three {K : Type u} [Field K] [Fintype K] (hq : 3 < Fintype.card K) :
    ∃ a : K, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by
  classical
  by_contra! h
  have hsub : (Finset.univ : Finset K) ⊆ {0, 1, -1} := by
    intro a ha
    by_cases h0 : a = 0
    · simp [h0]
    by_cases h1 : a = 1
    · simp [h1]
    simp [h a h0 h1]
  have hc := (Finset.card_le_card hsub).trans Finset.card_le_three
  simp only [Finset.card_univ] at hc
  omega

private lemma exists_binary {K : Type u} [Field K] [Fintype K]
    (hq : 3 < Fintype.card K) (h2 : (2 : K) ≠ 0) :
    ∃ g : K → K → K,
      (∀ t, Function.Bijective (g t)) ∧
      (∀ x, Function.Bijective (fun t => g t x)) ∧
      ∃ t u, (∑ x, x * g t x) ≠ (∑ x, x * g u x) := by
  classical
  let s : Equiv.Perm K := Equiv.swap 0 1
  let d : K → K := fun y => s y - s (y + 1)
  obtain ⟨a, ha0, ha1, han⟩ := exists_outside_three hq
  have haadd0 : a + 1 ≠ 0 := by
    intro h
    apply han
    exact eq_neg_of_add_eq_zero_left h
  have haadd1 : a + 1 ≠ 1 := by simpa using ha0
  have hd0 : d 0 = 1 := by simp [d, s]
  have hda : d a = -1 := by
    simp only [d, s, Equiv.swap_apply_of_ne_of_ne ha0 ha1,
      Equiv.swap_apply_of_ne_of_ne haadd0 haadd1]
    ring
  have hd : ∃ x y, d x ≠ d y := by
    refine ⟨0, a, ?_⟩
    rw [hd0, hda]
    intro h
    apply h2
    calc (2 : K) = 1 + 1 := by ring
         _ = 1 + -1 := congrArg (fun x : K => 1 + x) h
         _ = 0 := add_neg_cancel 1
  obtain ⟨e, he⟩ := exists_pairing (fun x : K => x) d
    ⟨0, 1, zero_ne_one⟩ hd
  refine ⟨fun t x => s (e x + t), ?_, ?_, 0, 1, ?_⟩
  · intro t
    exact s.bijective.comp ((Equiv.addRight t).bijective.comp e.bijective)
  · intro x
    exact s.bijective.comp (Equiv.addLeft (e x)).bijective
  · intro h
    apply he
    simp only [d, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (by simpa only [add_zero] using h)

private lemma sum_tuples {K : Type u} [Field K] [Fintype K] {n : ℕ} (f : (Fin (n + 1) → K) → K) :
    (∑ a, f a) = ∑ x, ∑ b : Fin n → K, f (Fin.cons x b) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => K)).sum_comp f]
  exact Fintype.sum_prod_type _

private lemma group_weighted {K : Type u} [Field K] [Fintype K]
    [DecidableEq K] {α : Type*} [Fintype α]
    (f : α → K) (w : α → K) (v : K → K) :
    (∑ a, w a * v (f a)) =
      ∑ t, (∑ a, if f a = t then w a else 0) * v t := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp [ite_mul]

private lemma exists_latin_function {K : Type u} [Field K] [Fintype K]
    (hq : 3 < Fintype.card K) (h2 : (2 : K) ≠ 0)
    (n : ℕ) :
    ∃ f : (Fin (n + 1) → K) → K, Latin f ∧ moment f ≠ 0 := by
  classical
  obtain ⟨g, hrow, hcol, hnon⟩ := exists_binary hq h2
  induction n with
  | zero =>
    obtain ⟨e, he⟩ := exists_pairing (fun x : K => x) (fun x : K => x)
      ⟨0, 1, zero_ne_one⟩ ⟨0, 1, zero_ne_one⟩
    refine ⟨fun a => e (a 0), ?_, ?_⟩
    · intro i a
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp
    · simpa [moment, sum_tuples, Fin.prod_univ_succ] using he
  | succ n ih =>
    obtain ⟨f, hf, hm⟩ := ih
    let w : (Fin (n + 1) → K) → K := fun a => ∏ i, a i
    let u : K → K := fun t => ∑ a, if f a = t then w a else 0
    let v : K → K := fun t => ∑ x, x * g t x
    have hu : ∃ a b, u a ≠ u b := by
      by_contra! h
      apply hm
      change (∑ a, w a * f a) = 0
      rw [group_weighted f w (fun x => x)]
      change (∑ t, u t * t) = 0
      calc
        (∑ t, u t * t) = ∑ t, u 0 * t :=
          Finset.sum_congr rfl (fun t _ => congrArg (fun z => z * t) (h t 0))
        _ = 0 := by rw [← Finset.mul_sum, sum_id hq, mul_zero]
    obtain ⟨e, he⟩ := exists_pairing u v hu hnon
    let F : (Fin (n + 1 + 1) → K) → K := fun a => g (e (f (Fin.tail a))) (a 0)
    refine ⟨F, ?_, ?_⟩
    · intro i a
      obtain ⟨⟨x, b⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1 + 1) => K)).surjective a
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [F, Fin.consEquiv_apply] using hrow (e (f b))
      · simpa [F, Fin.consEquiv_apply, ← Fin.cons_update] using
          (hcol x).comp (e.bijective.comp (hf j b))
    · have hmoment : moment F = ∑ t, u t * v (e t) := by
        unfold moment
        rw [sum_tuples, Finset.sum_comm]
        calc
          (∑ b : Fin (n + 1) → K, ∑ x : K,
              (∏ i, Fin.cons x b i) * F (Fin.cons x b)) =
              ∑ b, w b * v (e (f b)) := by
            apply Finset.sum_congr rfl
            intro b hb
            simp only [Fin.prod_cons, Fin.cons_zero, F, Fin.tail_cons]
            simp only [v, w, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
          _ = ∑ t, u t * v (e t) := group_weighted f w (fun t => v (e t))
      rwa [hmoment]

private lemma natDegree_le_card_sub_two_of_bijective_eval {K : Type u} [Field K] [Fintype K]
    (hq : 3 < Fintype.card K) (P : Polynomial K)
    (hP : P.natDegree < Fintype.card K)
    (hbij : Function.Bijective (fun x => P.eval x)) :
    P.natDegree ≤ Fintype.card K - 2 := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists K
  have hp : p.Prime := CharP.char_is_prime K p
  let : Fact p.Prime := ⟨hp⟩
  have hq' : 1 < Fintype.card K := by omega
  have hmod : P % (Polynomial.X ^ Fintype.card K - Polynomial.X) = P := by
    apply (Polynomial.mod_eq_self_iff (Polynomial.X_pow_sub_X_ne_zero hq')).2
    apply Polynomial.degree_lt_degree
    rwa [Polynomial.natDegree_X_pow_sub_X hq']
  have hcriterion := (MathlibExt.FieldTheory.HermiteDickson.hermite_dickson_permutation_criterion
    (p := p) (by omega) P).mp hbij
  simpa only [pow_one, hmod] using hcriterion.2 1 le_rfl (by omega) hp.not_dvd_one

private lemma slice_eval {K : Type u} [Field K] {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K)
    (a : Fin n → K) (x : K) :
    ((MvPolynomial.finSuccEquiv K n P).map (MvPolynomial.eval a)).eval x =
      MvPolynomial.eval (Fin.cons x a) P :=
  (MvPolynomial.eval_eq_eval_mv_eval' a x P).symm

private lemma eq_zero_of_reduced_eval_eq_zero {K : Type u} [Field K] [Fintype K]
    {n : ℕ} (P : MvPolynomial (Fin n) K)
    (hP : ∀ i, P.degreeOf i < Fintype.card K)
    (hzero : ∀ a, MvPolynomial.eval a P = 0) : P = 0 := by
  classical
  -- The canonical evaluation map has its variables and coefficients in the same universe.
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  have hQ : MvPolynomial.rename e P = 0 := by
    refine MvPolynomial.eq_zero_of_eval_eq_zero _ K _ (fun v => ?_)
      ((MvPolynomial.mem_restrictDegree_iff_sup _ _ _).mpr fun i => ?_)
    · rw [MvPolynomial.eval_rename]
      exact hzero _
    · have h := hP (e.symm i)
      rw [← MvPolynomial.degreeOf_rename_of_injective e.injective, e.apply_symm_apply,
        MvPolynomial.degreeOf_def] at h
      omega
  exact MvPolynomial.rename_injective e e.injective (by rw [hQ, map_zero])

private lemma degree_zero_bound {K : Type u} [Field K] [Fintype K]
    (hq : 3 < Fintype.card K) {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K)
    (hP : ∀ i, P.degreeOf i < Fintype.card K)
    (hL : Latin (fun a => MvPolynomial.eval a P)) :
    P.degreeOf 0 ≤ Fintype.card K - 2 := by
  classical
  let Q := MvPolynomial.finSuccEquiv K n P
  have hQ : Q.natDegree < Fintype.card K := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact hP 0
  have hcoeff : Q.coeff (Fintype.card K - 1) = 0 := by
    apply eq_zero_of_reduced_eval_eq_zero
    · intro j
      exact (MvPolynomial.degreeOf_coeff_finSuccEquiv P j _).trans_lt (hP j.succ)
    · intro a
      have hb : Function.Bijective (fun x =>
          (Q.map (MvPolynomial.eval a)).eval x) := by
        have hb := hL 0 (Fin.cons 0 a)
        simpa only [Fin.update_cons_zero, ← slice_eval P a] using hb
      have h := natDegree_le_card_sub_two_of_bijective_eval hq (Q.map (MvPolynomial.eval a))
        (Polynomial.natDegree_map_le.trans_lt hQ) hb
      rw [← Polynomial.coeff_map]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← MvPolynomial.natDegree_finSuccEquiv P]
  change Q.natDegree ≤ Fintype.card K - 2
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  by_cases he : k = Fintype.card K - 1
  · simpa [he] using hcoeff
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma latin_rename {K : Type u} [Field K] {n : ℕ} (P : MvPolynomial (Fin n) K)
    (e : Equiv.Perm (Fin n)) (hL : Latin (fun a => MvPolynomial.eval a P)) :
    Latin (fun a => MvPolynomial.eval a (MvPolynomial.rename e P)) := by
  classical
  intro i a
  have he (x : K) : Function.update a i x ∘ e =
      Function.update (a ∘ e) (e.symm i) x := by
    simpa only [e.apply_symm_apply] using
      Function.update_comp_eq_of_injective a e.injective (e.symm i) x
  simpa only [MvPolynomial.eval_rename, he] using hL (e.symm i) (a ∘ e)

private lemma degree_bound {K : Type u} [Field K] [Fintype K] (hq : 3 < Fintype.card K) {n : ℕ}
    (P : MvPolynomial (Fin n) K)
    (hP : ∀ i, P.degreeOf i < Fintype.card K)
    (hL : Latin (fun a => MvPolynomial.eval a P)) :
    ∀ i, P.degreeOf i ≤ Fintype.card K - 2 := by
  classical
  cases n with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ n =>
    intro i
    let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
    have hr : ∀ j, (MvPolynomial.rename e P).degreeOf j < Fintype.card K := by
      intro j
      have h := MvPolynomial.degreeOf_rename_of_injective (p := P) e.injective (e.symm j)
      rw [e.apply_symm_apply] at h
      rw [h]
      exact hP _
    have hb := degree_zero_bound hq (MvPolynomial.rename e P) hr (latin_rename P e hL)
    have he := MvPolynomial.degreeOf_rename_of_injective (p := P) e.injective i
    simp only [e, Equiv.swap_apply_right] at he
    rwa [he] at hb

private lemma total_degree_bound {K : Type u} [Field K]
    {n : ℕ} (P : MvPolynomial (Fin n) K) (d : ℕ)
    (hP : ∀ i, P.degreeOf i ≤ d) : P.totalDegree ≤ n * d := by
  classical
  apply Finset.sup_le
  intro m hm
  calc
    (m.sum fun _ e => e) = ∑ i, m i := Finsupp.sum_fintype _ _ (fun _ => rfl)
    _ ≤ ∑ _ : Fin n, d := Finset.sum_le_sum (fun i _ =>
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (hP i))
    _ = n * d := by simp

private lemma moment_zero_of_degree_lt {K : Type u} [Field K] [Fintype K]
    (hq : 3 < Fintype.card K) {n : ℕ}
    (P : MvPolynomial (Fin n) K)
    (hP : P.totalDegree < n * (Fintype.card K - 2)) :
    moment (fun a => MvPolynomial.eval a P) = 0 := by
  classical
  have hX : (∏ i, MvPolynomial.X i : MvPolynomial (Fin n) K).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  have hdeg : ((∏ i, MvPolynomial.X i) * P).totalDegree < (Fintype.card K - 1) * Fintype.card (Fin n) := by
    refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
    rw [Fintype.card_fin]
    have : n * (Fintype.card K - 2) + n = (Fintype.card K - 1) * n := by
      rw [mul_comm (Fintype.card K - 1)]
      have h1 : Fintype.card K - 1 = (Fintype.card K - 2) + 1 := by omega
      rw [h1, mul_add, mul_one]
    omega
  have h := MvPolynomial.sum_eval_eq_zero _ hdeg
  simpa only [moment, MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_X] using h

private lemma interpolate_function {K : Type u} [Field K] [Fintype K]
    {n : ℕ} (f : (Fin n → K) → K) :
    ∃ P : MvPolynomial (Fin n) K,
      (∀ i, P.degreeOf i < Fintype.card K) ∧
      (∀ a, MvPolynomial.eval a P = f a) := by
  classical
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  have hsurj := LinearMap.range_eq_top.mp (MvPolynomial.range_evalᵢ (ULift.{u} (Fin n)) K)
  obtain ⟨P, hP⟩ := hsurj (fun a => f (a ∘ e))
  refine ⟨MvPolynomial.rename e.symm P.1, ?_, fun a => ?_⟩
  · intro i
    have hd := (MvPolynomial.mem_restrictDegree_iff_sup _ _ _).mp P.2 (e i)
    rw [← MvPolynomial.degreeOf_def] at hd
    rw [← e.symm_apply_apply i, MvPolynomial.degreeOf_rename_of_injective e.symm.injective]
    have hpos : 0 < Fintype.card K := Fintype.card_pos
    omega
  · change (fun b => MvPolynomial.eval b P.1) = (fun b => f (b ∘ e)) at hP
    rw [MvPolynomial.eval_rename]
    simpa only [Function.comp_def, e.symm_apply_apply] using congrFun hP (a ∘ e.symm)

/-- For a field `K` with a `Fintype` instance of cardinality `q = p ^ r`, where `p` is prime,
`3 ≤ p`, and `3 < q`, there is a local permutation polynomial in any `n ≥ 1` variables with
total degree `n * (q - 2)`. Its degree in each variable is less than `q`, and evaluation in
each variable is a bijection of `K` for every assignment of the other variables.
This is Gutierrez and Jiménez Urroz's Theorem 6. -/
public theorem exists_local_permutation_polynomial_totalDegree_eq_mul_sub_two
    (p r q n : ℕ) (K : Type*) [Field K] [Fintype K]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hqr : q = p ^ r)
    (hq : 3 < q) (hcard : Fintype.card K = q) (hn : 1 ≤ n) :
    ∃ f : MvPolynomial (Fin n) K,
      (∀ i : Fin n, f.degreeOf i < q) ∧
      (∀ (i : Fin n) (a : Fin n → K),
        Function.Bijective (fun x : K => MvPolynomial.eval (Function.update a i x) f)) ∧
      f.totalDegree = n * (q - 2) := by
  classical
  have hc : 3 < Fintype.card K := by omega
  have hodd : Odd (Fintype.card K) := by
    rw [hcard, hqr]
    exact (hp.odd_of_ne_two (by omega)).pow
  have hchar : ringChar K ≠ 2 := by
    intro h
    have heven := FiniteField.even_card_of_char_two h
    have ho := Nat.odd_iff.mp hodd
    omega
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hchar
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨F, hF, hm⟩ := exists_latin_function hc h2 m
  obtain ⟨f, hf, heval⟩ := interpolate_function F
  have hL : Latin (fun a => MvPolynomial.eval a f) := by
    intro i a
    simpa only [heval] using hF i a
  refine ⟨f, ?_, hL, ?_⟩
  · intro i
    simpa only [hcard] using hf i
  · apply Nat.le_antisymm
    · simpa only [hcard] using total_degree_bound f
        (Fintype.card K - 2) (degree_bound hc f hf hL)
    · by_contra! h
      apply hm
      have hz := moment_zero_of_degree_lt hc f
        (by simpa only [hcard] using h)
      simpa only [heval] using hz

end MvPolynomial
