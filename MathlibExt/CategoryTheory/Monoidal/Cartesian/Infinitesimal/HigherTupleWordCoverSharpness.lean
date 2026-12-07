/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFacetReconstruction
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Sharpness of word coverage for higher infinitesimal tuples

To detect a missing word, use variables indexed by the labels occurring in that word.
Kill monomials whose exponent vector exceeds its multiplicities in at least one label.
The missing word survives, whereas any covered word either uses a zero coordinate or
has a different exponent vector of the same degree and is killed by the quotient.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped BigOperators CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

private def multiplicities {A B : Type*} [Fintype A] (w : A → B) : B →₀ ℕ :=
  ∑ i, Finsupp.single (w i) 1

private lemma multiplicities_degree {A B : Type*} [Fintype A] (w : A → B) :
    (multiplicities w).degree = Fintype.card A := by
  simp [multiplicities, map_sum, Finsupp.degree_single]

private lemma multiplicities_pos {A B : Type*} [Fintype A] (w : A → B) (i : A) :
    0 < multiplicities w (w i) := by
  classical
  rw [multiplicities, Finset.sum_apply']
  calc
    0 < Finsupp.single (w i) 1 (w i) := by simp
    _ ≤ ∑ j, Finsupp.single (w j) 1 (w i) :=
      Finset.single_le_sum (f := fun j ↦ Finsupp.single (w j) 1 (w i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma word_monomial {A B : Type*} [Fintype A] (w : A → B) :
    (∏ i, MvPolynomial.X (w i) : MvPolynomial B ℤ) =
      MvPolynomial.monomial (multiplicities w) 1 :=
  (MvPolynomial.monomial_sum_one Finset.univ (fun i ↦ Finsupp.single (w i) 1)).symm

private def excessIdeal {B : Type*} (d : B →₀ ℕ) : Ideal (MvPolynomial B ℤ) :=
  Ideal.span ((fun e ↦ MvPolynomial.monomial e (1 : ℤ)) '' {e | ¬ e ≤ d})

private lemma monomial_survives {B : Type*} (d : B →₀ ℕ) :
    Ideal.Quotient.mk (excessIdeal d) (MvPolynomial.monomial d 1) ≠ 0 := by
  classical
  intro h
  have mem := Ideal.Quotient.eq_zero_iff_mem.mp h
  unfold excessIdeal at mem
  obtain ⟨e, he, hed⟩ := MvPolynomial.mem_ideal_span_monomial_image.mp mem d
    (MvPolynomial.mem_support_iff.mpr (by simp [MvPolynomial.coeff_monomial]))
  exact he hed

/-- A specified missing word has a commutative-ring witness: all words in the specified
coordinate blocks vanish, but that word does not. Its multiplicities need not be one. -/
theorem exists_wordCover_counterexample {I : Type*} {arity : I → ℕ} {n k : ℕ}
    (label : ∀ i, Fin (arity i) → Fin n) (word : Fin (k + 1) → Fin n)
    (missing : ¬ ∃ i, ∃ w : Fin (k + 1) → Fin (arity i), ∀ t, label i (w t) = word t) :
    ∃ (A : Type) (_ : CommRing A) (x : Fin n → A),
      (∀ i (w : Fin (k + 1) → Fin (arity i)), (∏ t, x (label i (w t))) = 0) ∧
      (∏ t, x (word t)) ≠ 0 := by
  classical
  let B := ↥(Set.range word)
  let w₀ (i : Fin (k + 1)) : B := ⟨word i, ⟨i, rfl⟩⟩
  let d := multiplicities w₀
  let q := Ideal.Quotient.mk (excessIdeal d)
  let x (j : Fin n) : MvPolynomial B ℤ ⧸ excessIdeal d :=
    if h : j ∈ Set.range word then q (MvPolynomial.X ⟨j, h⟩) else 0
  have inside (b : B) : x b.val = q (MvPolynomial.X b) := by
    exact dite_eq_left b.property
  refine ⟨_, inferInstance, x, ?_, ?_⟩
  · intro i w
    by_cases hin : ∀ t, label i (w t) ∈ Set.range word
    · let v (t : Fin (k + 1)) : B := ⟨label i (w t), hin t⟩
      have hv : ¬ multiplicities v ≤ d := by
        intro hle
        have eq : multiplicities v = d := by
          apply le_antisymm hle
          by_contra h
          have hlt := Finsupp.degree_strictMono (lt_of_le_not_ge hle h)
          simp [d, multiplicities_degree] at hlt
        apply missing
        have hit (t : Fin (k + 1)) : ∃ s, label i (w s) = word t := by
          by_contra h
          have hzero : multiplicities v (w₀ t) = 0 := by
            rw [multiplicities, Finset.sum_apply']
            apply Finset.sum_eq_zero
            intro s _
            exact Finsupp.single_eq_of_ne (fun hs ↦ h ⟨s, (congrArg Subtype.val hs).symm⟩)
          rw [eq] at hzero
          exact (Nat.ne_of_gt (multiplicities_pos w₀ t)) hzero
        choose s hs using hit
        exact ⟨i, w ∘ s, hs⟩
      calc
        (∏ t, x (label i (w t))) = ∏ t, q (MvPolynomial.X (v t)) :=
          Finset.prod_congr rfl (fun t _ ↦ inside (v t))
        _ = q (MvPolynomial.monomial (multiplicities v) 1) := by
          rw [← map_prod, word_monomial]
        _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_, hv, rfl⟩)
    · push Not at hin
      obtain ⟨t, ht⟩ := hin
      exact Finset.prod_eq_zero (Finset.mem_univ t) (dite_eq_right ht)
  · have h : (∏ t, x (word t)) = q (MvPolynomial.monomial d 1) := by
      rw [← word_monomial w₀, map_prod]
      exact Finset.prod_congr rfl (fun t _ ↦ inside (w₀ t))
    rw [h]
    exact monomial_survives d

@[instance_reducible]
private def ordinaryRingObject (A : Type) [CommRing A] : CommRingObj (C := Type) A where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x
  add_comm := by ext p; exact _root_.add_comm p.2 p.1
  one_mul := by ext p; exact _root_.one_mul p.2
  mul_one := by ext p; exact _root_.mul_one p.1
  mul_assoc := by ext p; exact _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := by ext p; exact _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := by ext p; exact _root_.add_mul p.1.1 p.1.2 p.2
  mul_comm := by ext p; exact _root_.mul_comm p.2 p.1

local notation "T" => (𝟙_ Type)

/-- Word coverage is necessary and sufficient for restrictions to detect native tuple
membership uniformly over commutative ring objects in `Type`. The carrier point is fixed:
local lifts alone need not specify the coordinates of labels omitted by all selectors. -/
theorem coversWords_iff_forall_tuple_lift {I : Type*} {arity : I → ℕ} {n k : ℕ}
    (label : ∀ i, Fin (arity i) → Fin n) :
    CoversWords k label ↔ ∀ (A : Type) [CommRingObj (C := Type) A] (x : Fin n → (T ⟶ A)),
      (∀ i, ∃ z : T ⟶ higherInfinitesimalsTuple A k (arity i),
        ∀ j, z ≫ coord A k (arity i) j = x (label i j)) →
      ∃ z : T ⟶ higherInfinitesimalsTuple A k n, ∀ j, z ≫ coord A k n j = x j := by
  constructor
  · intro cover A _ x localLift
    have equations (word : Fin (k + 1) → Fin n) : (∏ t, x (word t)) = 0 := by
      obtain ⟨i, w, hw⟩ := cover word
      obtain ⟨z, hz⟩ := localLift i
      simp only [← hw, ← hz]
      exact prod_coord A k (arity i) z w
    exact ⟨lift A k n x equations, lift_coord A k n x equations⟩
  · intro test
    classical
    by_contra hn
    unfold CoversWords at hn
    obtain ⟨word, missing⟩ := not_forall.mp hn
    obtain ⟨A, inst, x, localZero, nonzero⟩ := exists_wordCover_counterexample label word missing
    let _ : CommRingObj (C := Type) A := ordinaryRingObject A
    let f (j : Fin n) : T ⟶ A := ↾fun _ ↦ x j
    have evaluate {m : ℕ} (w : Fin m → Fin n) :
        (∏ t, f (w t)) PUnit.unit = ∏ t, x (w t) := by
      have read (s : Finset (Fin m)) : (∏ t ∈ s, f (w t)) PUnit.unit = ∏ t ∈ s, x (w t) := by
        induction s using Finset.induction_on with
        | empty => rw [Finset.prod_empty, Finset.prod_empty]; rfl
        | insert t s ht ih =>
          rw [Finset.prod_insert ht, Finset.prod_insert ht]
          change x (w t) * (∏ j ∈ s, f (w j)) PUnit.unit = x (w t) * (∏ j ∈ s, x (w j))
          rw [ih]
      exact read Finset.univ
    have localLift (i : I) : ∃ z : T ⟶ higherInfinitesimalsTuple A k (arity i),
        ∀ j, z ≫ coord A k (arity i) j = f (label i j) := by
      have eqs (w : Fin (k + 1) → Fin (arity i)) : (∏ t, f (label i (w t))) = 0 := by
        apply ConcreteCategory.hom_ext
        intro p
        cases p
        exact (evaluate (label i ∘ w)).trans (localZero i w)
      exact ⟨lift A k (arity i) _ eqs, lift_coord A k (arity i) _ eqs⟩
    obtain ⟨z, hz⟩ := test A f localLift
    have h := prod_coord A k n z word
    simp only [hz] at h
    exact nonzero ((evaluate word).symm.trans (ConcreteCategory.congr_hom h PUnit.unit))

end CategoryTheory.higherInfinitesimalsTuple
