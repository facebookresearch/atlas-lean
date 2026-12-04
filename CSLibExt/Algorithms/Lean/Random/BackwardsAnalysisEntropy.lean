/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteEntropy

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Entropy required for backwards analysis

A permutation law is backwards `α`-efficient when every normalized nonnegative insertion cost
has expected total cost at most `α * n`. Such a law has entropy at least `⌊n / (48 * α)⌋` nats.
The public theorem expresses this bound using Shannon entropy in bits and the factor `Real.log 2`.

Promoted from the upstream FormalizedPapers formalization of Knudsen and Thorup,
*The Entropy of Backwards Analysis* (arXiv:1704.04509v1, Definition 2 and Theorem 1).
-/

open scoped BigOperators

namespace Cslib.Algorithms.Lean.BackwardsAnalysis

/-- The images of the first `k` zero-based positions of `π`. For `n ≤ k` this is the full set. -/
@[expose] public def prefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n => i.val < k).image π

/-- An element belongs to the prefix exactly when its position is less than the prefix length. -/
public theorem mem_prefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) :
    x ∈ prefixSet π k ↔ (π.symm x).val < k := by
  simp [prefixSet, Finset.mem_image, ← Equiv.eq_symm_apply]

/-- A prefix of length at most `n` contains exactly that many elements. -/
public theorem card_prefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    (prefixSet π k).card = k := by
  rw [prefixSet, Finset.card_image_of_injective _ π.injective,
    Fin.card_filter_val_lt, Nat.min_eq_right hk]

/-- Erasing the newest element from a nonempty prefix gives the preceding prefix. -/
public theorem erase_prefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (prefixSet π (i.val + 1)).erase (π i) = prefixSet π i.val := by
  ext x
  simp only [Finset.mem_erase, mem_prefixSet]
  have he : x = π i ↔ π.symm x = i := by
    constructor
    · rintro rfl
      exact π.symm_apply_apply i
    · intro h
      apply π.symm.injective
      simpa using h
  simp only [ne_eq, he, ← Fin.val_inj]
  omega

/-- A law on insertion orders is backwards `α`-efficient when every nonnegative insertion cost
with total cost at most `Y.card` over prospective last elements of each prefix set `Y` has
expected accumulated cost at most `α * n`. The cost at position `i` uses the prefix including
the element inserted at that position. -/
@[expose] public def BackwardsEfficient {n : ℕ} (p : PMF (Equiv.Perm (Fin n))) (α : ℝ) : Prop :=
  ∀ c : Fin n → Finset (Fin n) → ℝ,
    (∀ Y x, x ∈ Y → 0 ≤ c x Y) →
    (∀ Y, ∑ x ∈ Y, c x Y ≤ (Y.card : ℝ)) →
    (∑ π, (p π).toReal * ∑ i : Fin n, c (π i) (prefixSet π (i.val + 1))) ≤ α * n

/-- Backwards efficiency is equivalent to the finite cost condition: every nonnegative cost
with per-set sums at most the set size has expected accumulated cost at most `α * n`. -/
public theorem backwardsEfficient_iff {n : ℕ} (p : PMF (Equiv.Perm (Fin n))) (α : ℝ) :
    BackwardsEfficient p α ↔
      ∀ c : Fin n → Finset (Fin n) → ℝ,
        (∀ Y x, x ∈ Y → 0 ≤ c x Y) →
        (∀ Y, ∑ x ∈ Y, c x Y ≤ (Y.card : ℝ)) →
        (∑ π, (p π).toReal * ∑ i : Fin n, c (π i) (prefixSet π (i.val + 1))) ≤ α * n :=
  Iff.rfl

private noncomputable def entropyNats {Ω : Type*} [Fintype Ω] (D : Ω → ℝ) : ℝ :=
  ∑ ω, Real.negMulLog (D ω)

namespace FiniteInfo

attribute [local instance] Classical.propDecidable

private def IsProb {A : Type*} [Fintype A] (P : A → ℝ) : Prop :=
  (∀ a, 0 ≤ P a) ∧ ∑ a, P a = 1

private noncomputable def mass {A B : Type*} [Fintype A] (P : A → ℝ) (f : A → B)
    (b : B) : ℝ := by
  classical
  exact ∑ a, if f a = b then P a else 0

private noncomputable def expect {A : Type*} [Fintype A] (P F : A → ℝ) : ℝ :=
  ∑ a, P a * F a

private lemma mass_nonneg {A B : Type*} [Fintype A] {P : A → ℝ} (hP : ∀ a, 0 ≤ P a) (f : A → B)
    (b : B) :
    0 ≤ mass P f b := by
  classical
  unfold mass
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> simp_all

private lemma mass_total {A B : Type*} [Fintype A] [Fintype B] (P : A → ℝ) (f : A → B)
    : ∑ b, mass P f b = ∑ a, P a := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  simp

private lemma mass_prob {A B : Type*} [Fintype A] [Fintype B] {P : A → ℝ} (hP : IsProb P)
    (f : A → B) : IsProb (mass P f) :=
  ⟨mass_nonneg hP.1 f, (mass_total P f).trans hP.2⟩

private lemma atom_le_mass {A B : Type*} [Fintype A] {P : A → ℝ} (hP : ∀ a, 0 ≤ P a)
    (f : A → B) (a : A) :
    P a ≤ mass P f (f a) := by
  classical
  unfold mass
  calc
    P a = (if f a = f a then P a else 0) := by simp
    _ ≤ ∑ x, if f x = f a then P x else 0 :=
      Finset.single_le_sum (f := fun x => if f x = f a then P x else 0)
        (fun x _ => by split_ifs <;> simp_all) (Finset.mem_univ a)

private lemma prob_le_one {A : Type*} [Fintype A] {P : A → ℝ} (hP : IsProb P) (a : A)
    : P a ≤ 1 := by
  rw [← hP.2]
  exact Finset.single_le_sum (fun a _ => hP.1 a) (Finset.mem_univ a)

private lemma entropy_nonneg {A : Type*} [Fintype A] {P : A → ℝ} (hP : IsProb P)
    : 0 ≤ entropyNats P :=
  Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (hP.1 a) (prob_le_one hP a)

private lemma expect_mass {A B : Type*} [Fintype A] [Fintype B] (P : A → ℝ) (f : A → B)
    (F : B → ℝ) :
    expect (mass P f) F = expect P (fun a => F (f a)) := by
  classical
  unfold expect mass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

private lemma mass_comp {A B C : Type*} [Fintype A] [Fintype B] (P : A → ℝ) (f : A → B)
    (g : B → C) :
    mass (mass P f) g = mass P (g ∘ f) := by
  classical
  funext c
  have h := expect_mass P f (fun b => if g b = c then 1 else 0)
  simpa [expect, mass, Function.comp_def, mul_ite] using h

private lemma expect_one {A : Type*} [Fintype A] {P : A → ℝ} (hP : IsProb P) (c : ℝ)
    : expect P (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, hP.2]

private lemma expect_add {A : Type*} [Fintype A] (P F G : A → ℝ) :
    expect P (fun a => F a + G a) = expect P F + expect P G := by
  simp [expect, mul_add, Finset.sum_add_distrib]

private lemma expect_sub {A : Type*} [Fintype A] (P F G : A → ℝ) :
    expect P (fun a => F a - G a) = expect P F - expect P G := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

private lemma expect_mul {A : Type*} [Fintype A] (P F : A → ℝ) (c : ℝ) :
    expect P (fun a => c * F a) = c * expect P F := by
  simp [expect, ← Finset.mul_sum, mul_left_comm]

private lemma entropy_eq_expect {A : Type*} [Fintype A] (P : A → ℝ) :
    entropyNats P = expect P (fun a => -Real.log (P a)) := by
  simp [entropyNats, expect, Real.negMulLog, neg_mul, mul_neg]

private lemma entropy_mass_le {A B : Type*} [Fintype A] [Fintype B] {P : A → ℝ} (hP : IsProb P)
    (f : A → B) :
    entropyNats (mass P f) ≤ entropyNats P := by
  rw [entropy_eq_expect, expect_mass, entropy_eq_expect]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : P a = 0
  · simp [ha]
  · have hp : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm ha)
    exact mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.log_le_log hp (atom_le_mass hP.1 f a))) (hP.1 a)

private lemma mass_pos_exists {A B : Type*} [Fintype A] {P : A → ℝ} (f : A → B) {b : B}
    (hb : 0 < mass P f b) :
    ∃ a, f a = b ∧ 0 < P a := by
  classical
  by_contra h
  have hn : mass P f b ≤ 0 := by
    apply Finset.sum_nonpos
    intro a _
    by_cases he : f a = b
    · simp only [he, ite_true]
      exact le_of_not_gt fun hp => h ⟨a, he, hp⟩
    · simp [he]
  exact (not_le_of_gt hb) hn

private noncomputable def conditional {A B C : Type*} [Fintype A] (P : A → ℝ) (f : A → B)
    (g : A → C)
    (b : B) (c : C) : ℝ :=
  mass P (fun a => (f a, g a)) (b, c) / mass P f b

private lemma joint_nonneg {A B C : Type*} [Fintype A] {P : A → ℝ} (hP : ∀ a, 0 ≤ P a)
    (f : A → B) (g : A → C) (b : B) (c : C) :
    0 ≤ conditional P f g b c :=
  div_nonneg (mass_nonneg hP _ _) (mass_nonneg hP _ _)

private lemma joint_le_mass {A B C : Type*} [Fintype A] {P : A → ℝ} (hP : ∀ a, 0 ≤ P a)
    (f : A → B) (g : A → C) (b : B) (c : C) :
    mass P (fun a => (f a, g a)) (b, c) ≤ mass P f b := by
  classical
  apply Finset.sum_le_sum
  intro a _
  by_cases h : f a = b <;> by_cases h' : g a = c <;>
    simp [h, h', hP a]

private lemma mass_mul_conditional {A B C : Type*} [Fintype A] {P : A → ℝ} (hP : ∀ a, 0 ≤ P a)
    (f : A → B) (g : A → C) (b : B) (c : C) :
    mass P f b * conditional P f g b c = mass P (fun a => (f a, g a)) (b, c) := by
  by_cases hb : mass P f b = 0
  · have hz := joint_le_mass hP f g b c
    rw [hb] at hz
    have hz' := le_antisymm hz (mass_nonneg hP _ _)
    simp [conditional, hb, hz']
  · unfold conditional
    field_simp

private lemma sum_joint {A B C : Type*} [Fintype A] [Fintype C] (P : A → ℝ) (f : A → B)
    (g : A → C) (b : B) :
    ∑ c, mass P (fun a => (f a, g a)) (b, c) = mass P f b := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = b <;> simp [h]

private lemma conditional_total {A B C : Type*} [Fintype A] [Fintype C] (P : A → ℝ) (f : A → B)
    (g : A → C) (b : B)
    (hb : mass P f b ≠ 0) : ∑ c, conditional P f g b c = 1 := by
  simp only [conditional, ← Finset.sum_div, sum_joint, div_self hb]

private lemma conditional_total_le {A B C : Type*} [Fintype A] [Fintype C] (P : A → ℝ)
    (f : A → B) (g : A → C) (b : B) :
    ∑ c, conditional P f g b c ≤ 1 := by
  by_cases hb : mass P f b = 0
  · simp [conditional, hb]
  · rw [conditional_total P f g b hb]

private lemma conditional_collision {A B C : Type*} [Fintype A] [Fintype C] [Finite B]
    {P : A → ℝ} (hP : IsProb P) (f : A → B) (g : A → C) :
    expect P (fun a => conditional P f g (f a) (g a)) =
      expect P (fun a => ∑ c, (conditional P f g (f a) c) ^ 2) := by
  let _ := Fintype.ofFinite B
  rw [← expect_mass P (fun a => (f a, g a)) (fun z => conditional P f g z.1 z.2),
    ← expect_mass P f (fun b => ∑ c, (conditional P f g b c) ^ 2)]
  unfold expect
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← mass_mul_conditional hP.1 f g b c]
  ring

private lemma entropy_extend {A B : Type*} [Fintype A] [Fintype B] (P : A → ℝ) (K : A → B → ℝ)
    (hK : ∀ a, P a ≠ 0 → ∑ b, K a b = 1) :
    entropyNats (fun z : A × B => P z.1 * K z.1 z.2) =
      entropyNats P + expect P (fun a => entropyNats (K a)) := by
  unfold entropyNats expect
  rw [Fintype.sum_prod_type]
  simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : P a = 0
  · simp [ha]
  · rw [hK a ha, one_mul]

private lemma negMulLog_tangent {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    x * (1 + Real.log b) - b * x ^ 2 ≤ Real.negMulLog x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have h := Real.log_le_sub_one_of_pos (mul_pos hb hx')
  rw [Real.log_mul hb.ne' hx0] at h
  have h' := mul_le_mul_of_nonneg_left h hx
  unfold Real.negMulLog
  nlinarith

private lemma entropy_extend_lower {A B : Type*} [Fintype A] [Fintype B] {P : A → ℝ}
    (hP : IsProb P) (K : A → B → ℝ)
    (hK0 : ∀ a b, 0 ≤ K a b) (hK : ∀ a, P a ≠ 0 → ∑ b, K a b = 1)
    {b : ℝ} (hb : 0 < b) :
    entropyNats P + (1 + Real.log b) -
        b * expect P (fun a => ∑ x, (K a x) ^ 2) ≤
      entropyNats (fun z : A × B => P z.1 * K z.1 z.2) := by
  rw [entropy_extend P K hK]
  have h : (1 + Real.log b) - b * expect P (fun a => ∑ x, (K a x) ^ 2) ≤
      expect P (fun a => entropyNats (K a)) := by
    rw [← expect_one hP (1 + Real.log b), ← expect_mul, ← expect_sub]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : P a = 0
    · simp [ha]
    · apply mul_le_mul_of_nonneg_left _ (hP.1 a)
      calc
        _ = ∑ x, (K a x * (1 + Real.log b) - b * (K a x) ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hK a ha]
          ring
        _ ≤ entropyNats (K a) := Finset.sum_le_sum fun x _ =>
          negMulLog_tangent hb (hK0 a x)
  linarith

private lemma cross_entropy {A : Type*} [Fintype A] {P Q : A → ℝ} (hP : IsProb P)
    (hQ : ∀ a, 0 ≤ Q a)
    (hQsum : ∑ a, Q a ≤ 1) (hpos : ∀ a, P a ≠ 0 → 0 < Q a) :
    entropyNats P ≤ expect P (fun a => -Real.log (Q a)) := by
  have ht : ∀ a, Real.negMulLog (P a) ≤
      P a * (-Real.log (Q a)) + (Q a - P a) := by
    intro a
    by_cases hp : P a = 0
    · simpa [hp] using hQ a
    · have hp' : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm hp)
      have h := Real.log_le_sub_one_of_pos (div_pos (hpos a hp) hp')
      rw [Real.log_div (hpos a hp).ne' hp] at h
      have h' := mul_le_mul_of_nonneg_left h (hP.1 a)
      simp only [mul_sub, mul_div_cancel₀ _ hp, mul_one] at h'
      unfold Real.negMulLog
      linarith
  have h := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => ht a)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hP.2] at h
  unfold entropyNats expect
  linarith

private lemma sum_by_fibers {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (R : A → Prop)
    (f : A → B) (g : A → C) (F : B → C → ℝ) :
    (∑ a, if R a then F (f a) (g a) else 0) =
      ∑ b, ∑ c, ((Finset.univ.filter fun a => R a ∧ f a = b ∧ g a = c).card : ℝ) *
        F b c := by
  classical
  have hc : ∀ b c,
      ((Finset.univ.filter fun a => R a ∧ f a = b ∧ g a = c).card : ℝ) * F b c =
        ∑ a, if R a ∧ f a = b ∧ g a = c then F b c else 0 := by
    intro b c
    rw [← Finset.sum_filter]
    simp
  simp_rw [hc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b a =>
    if R a ∧ f a = b ∧ g a = _ then F b _ else 0)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : R a <;> simp [ha, ite_and]

private lemma entropy_fiber_bound {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {P : A → ℝ} (hP : IsProb P) (R : A → Prop)
    (hsupp : ∀ a, P a ≠ 0 → R a) (f : A → B) (g : A → C) (N : ℕ)
    (hN : 0 < N)
    (hcard : ∀ b c, (Finset.univ.filter fun a => R a ∧ f a = b ∧ g a = c).card ≤ N) :
    entropyNats P ≤ entropyNats (mass P f) + entropyNats (mass P g) +
      Real.log N := by
  classical
  let Q : A → ℝ := fun a => if R a then mass P f (f a) * mass P g (g a) / N else 0
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq0 : ∀ a, 0 ≤ Q a := by
    intro a
    dsimp [Q]
    split_ifs
    · exact div_nonneg (mul_nonneg (mass_nonneg hP.1 _ _) (mass_nonneg hP.1 _ _)) hn.le
    · rfl
  have hqsum : ∑ a, Q a ≤ 1 := by
    dsimp [Q]
    rw [sum_by_fibers R f g (fun b c => mass P f b * mass P g c / N)]
    calc
      _ ≤ ∑ b, ∑ c, (N : ℝ) * (mass P f b * mass P g c / N) := by
        apply Finset.sum_le_sum
        intro b _
        apply Finset.sum_le_sum
        intro c _
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard b c))
          (div_nonneg (mul_nonneg (mass_nonneg hP.1 _ _) (mass_nonneg hP.1 _ _)) hn.le)
      _ = 1 := by
        simp_rw [mul_div_cancel₀ _ hn.ne']
        simp_rw [← Finset.mul_sum, mass_total, hP.2, mul_one]
        exact (mass_prob hP f).2
  have hqpos : ∀ a, P a ≠ 0 → 0 < Q a := by
    intro a ha
    have hp : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm ha)
    dsimp [Q]
    rw [ite_eq_left (hsupp a ha)]
    exact div_pos (mul_pos (hp.trans_le (atom_le_mass hP.1 f a))
      (hp.trans_le (atom_le_mass hP.1 g a))) hn
  apply (cross_entropy hP hq0 hqsum hqpos).trans_eq
  rw [entropy_eq_expect, entropy_eq_expect, expect_mass, expect_mass]
  rw [← expect_add, ← expect_one hP (Real.log N), ← expect_add]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : P a = 0
  · simp [ha]
  · have hp : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm ha)
    have hf : mass P f (f a) ≠ 0 := (hp.trans_le (atom_le_mass hP.1 f a)).ne'
    have hg : mass P g (g a) ≠ 0 := (hp.trans_le (atom_le_mass hP.1 g a)).ne'
    dsimp [Q]
    rw [ite_eq_left (hsupp a ha), Real.log_div (mul_ne_zero hf hg) hn.ne', Real.log_mul hf hg]
    ring

private lemma extend_prob {A B : Type*} [Fintype A] [Fintype B] {P : A → ℝ} (hP : IsProb P)
    (K : A → B → ℝ)
    (hK0 : ∀ a b, 0 ≤ K a b) (hK : ∀ a, P a ≠ 0 → ∑ b, K a b = 1) :
    IsProb (fun z : A × B => P z.1 * K z.1 z.2) := by
  refine ⟨fun z => mul_nonneg (hP.1 _) (hK0 _ _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  calc
    _ = ∑ a, P a := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : P a = 0
      · simp [ha]
      · rw [hK a ha, mul_one]
    _ = 1 := hP.2

private lemma mass_extend_fst {A B : Type*} [Fintype A] [Fintype B] (P : A → ℝ) (K : A → B → ℝ)
    (hK : ∀ a, P a ≠ 0 → ∑ b, K a b = 1) :
    mass (fun z : A × B => P z.1 * K z.1 z.2) Prod.fst = P := by
  classical
  funext a
  unfold mass
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  by_cases ha : P a = 0
  · simp [ha]
  · rw [hK a ha, mul_one]

private lemma mass_extend_joint {A B C : Type*} [Fintype A] [Fintype C] (P : A → ℝ) (f : A → B)
    (K : B → C → ℝ) :
    mass (fun z : A × C => P z.1 * K (f z.1) z.2) (fun z => (f z.1, z.2)) =
      fun z : B × C => mass P f z.1 * K z.1 z.2 := by
  classical
  funext ⟨b, c⟩
  unfold mass
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : f a = b <;> simp [ha]

private lemma mass_id {A : Type*} [Fintype A] (P : A → ℝ) : mass P id = P := by
  classical
  funext a
  simp [mass]

end FiniteInfo

private theorem pmf_isProb {A : Type*} [Fintype A] (p : PMF A) :
    FiniteInfo.IsProb (fun a => (p a).toReal) := by
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
  have hsum : ∑ a, p a = 1 := (tsum_fintype (fun a => p a)).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), hsum, ENNReal.toReal_one]

namespace DeletionTrace

attribute [local instance] Classical.propDecidable

private abbrev Trace (E : Type*) : ℕ → Type _
  | 0 => Finset E
  | q + 1 => Trace E q × E

@[instance_reducible]
private def traceFintype {E : Type*} [Fintype E] (q : ℕ) : Fintype (Trace E q) := by
  induction q with
  | zero => exact inferInstanceAs (Fintype (Finset E))
  | succ q ih => exact inferInstanceAs (Fintype (Trace E q × E))

attribute [local instance] traceFintype

private def first {E : Type*} : {q : ℕ} → Trace E q → Finset E
  | 0, s => s
  | _ + 1, p => first p.1

private def last {E : Type*} [DecidableEq E] : {q : ℕ} → Trace E q → Finset E
  | 0, s => s
  | _ + 1, p => (last p.1).erase p.2

private def Valid {E : Type*} [DecidableEq E] : {q : ℕ} → Trace E q → Prop
  | 0, _ => True
  | _ + 1, p => Valid p.1 ∧ p.2 ∈ last p.1

private def entries {E : Type*} : {q : ℕ} → Trace E q → (Fin q → E)
  | 0, _ => Fin.elim0
  | _ + 1, p => Fin.snoc (entries p.1) p.2

private lemma last_subset_first {E : Type*} [DecidableEq E] {q : ℕ} (p : Trace E q)
    : last p ⊆ first p := by
  induction q with
  | zero => exact Finset.Subset.refl _
  | succ q ih => exact (Finset.erase_subset _ _).trans (ih p.1)

private lemma valid_card {E : Type*} [DecidableEq E] {q : ℕ} (p : Trace E q) (hp : Valid p) :
    (last p).card + q = (first p).card := by
  induction q with
  | zero => simp [last, first]
  | succ q ih =>
    have h := ih p.1 hp.1
    have h' := Finset.card_erase_add_one hp.2
    change ((last p.1).erase p.2).card + (q + 1) = (first p.1).card
    omega

private lemma entries_mem {E : Type*} [DecidableEq E] {q : ℕ} (p : Trace E q) (hp : Valid p)
    (i : Fin q) :
    entries p i ∈ first p \ last p := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [entries, Fin.snoc_last, first, last]
      exact Finset.mem_sdiff.mpr ⟨last_subset_first p.1 hp.2, Finset.notMem_erase _ _⟩
    · simp only [entries, Fin.snoc_castSucc, first, last]
      have h := Finset.mem_sdiff.mp (ih p.1 hp.1 j)
      exact Finset.mem_sdiff.mpr ⟨h.1, fun he => h.2 (Finset.mem_of_mem_erase he)⟩

private lemma ext {E : Type*} {q : ℕ} {p p' : Trace E q} (hf : first p = first p')
    (he : entries p = entries p') : p = p' := by
  induction q with
  | zero => exact hf
  | succ q ih =>
    apply Prod.ext
    · apply ih hf
      funext i
      have h := congrFun he i.castSucc
      simpa only [entries, Fin.snoc_castSucc] using h
    · have h := congrFun he (Fin.last q)
      simpa only [entries, Fin.snoc_last] using h

private lemma fiber_card {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ} (s t : Finset E) :
    (Finset.univ.filter fun p : Trace E q => Valid p ∧ first p = s ∧ last p = t).card ≤
      q ^ q := by
  classical
  let F := Finset.univ.filter fun p : Trace E q => Valid p ∧ first p = s ∧ last p = t
  change F.card ≤ q ^ q
  by_cases hF : F.Nonempty
  · obtain ⟨p, hp⟩ := hF
    have hp' := (Finset.mem_filter.mp hp).2
    have hc : (s \ t).card = q := by
      have h := valid_card p hp'.1
      have hsub := last_subset_first p
      rw [hp'.2.1, hp'.2.2] at h hsub
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    let code : {p // p ∈ F} → (Fin q → {x // x ∈ s \ t}) := fun p i =>
      ⟨entries p.val i, by
        have h := (Finset.mem_filter.mp p.property).2
        simpa only [h.2.1, h.2.2] using entries_mem p.val h.1 i⟩
    have hinj : Function.Injective code := by
      intro p p' h
      apply Subtype.ext
      have hp := (Finset.mem_filter.mp p.property).2
      have hp' := (Finset.mem_filter.mp p'.property).2
      apply ext (hp.2.1.trans hp'.2.1.symm)
      funext i
      exact congrArg Subtype.val (congrFun h i)
    have h := Fintype.card_le_of_injective code hinj
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hc] using h
  · have hz : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [hz]

end DeletionTrace

attribute [local instance] DeletionTrace.traceFintype

namespace ReverseLaw

attribute [local instance] Classical.propDecidable

private def state {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) : Finset (Fin n) := prefixSet π (n - j)

private def element {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) (j : ℕ) : Fin n :=
  π ⟨n - j - 1, by omega⟩

private lemma state_card {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) :
    (state π j).card = n - j := card_prefixSet π _ (Nat.sub_le _ _)

private lemma element_mem {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) {j : ℕ} (hj : j < n) :
    element hn π j ∈ state π j := by
  rw [state, mem_prefixSet]
  simp only [element, Equiv.symm_apply_apply]
  omega

private lemma state_succ {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) {j : ℕ} (hj : j < n) :
    (state π j).erase (element hn π j) = state π (j + 1) := by
  have he : n - j = (n - j - 1) + 1 := by omega
  have he' : n - (j + 1) = n - j - 1 := by omega
  unfold state element
  rw [show prefixSet π (n - j) = prefixSet π ((n - j - 1) + 1) from
    congrArg (prefixSet π) he, he']
  exact erase_prefixSet π ⟨n - j - 1, by omega⟩

private noncomputable def kernel {n : ℕ} (D : Equiv.Perm (Fin n) → ℝ) (hn : 0 < n) (j : ℕ)
    (s : Finset (Fin n)) (x : Fin n) : ℝ :=
  FiniteInfo.conditional D (fun π => state π j) (fun π => element hn π j) s x

private noncomputable def law {n : ℕ} (D : Equiv.Perm (Fin n) → ℝ) (hn : 0 < n) (a : ℕ) :
    (q : ℕ) → DeletionTrace.Trace (Fin n) q → ℝ
  | 0, s => FiniteInfo.mass D (fun π => state π a) s
  | q + 1, z => law D hn a q z.1 * kernel D hn (a + q) (DeletionTrace.last z.1) z.2

private lemma kernel_nonneg {n : ℕ}
    {D : Equiv.Perm (Fin n) → ℝ} (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (j : ℕ) (s : Finset (Fin n)) (x : Fin n) : 0 ≤ kernel D hn j s x :=
  FiniteInfo.joint_nonneg hD.1 _ _ _ _

private lemma kernel_total {n : ℕ} {D : Equiv.Perm (Fin n) → ℝ} (hn : 0 < n) (j : ℕ)
    (s : Finset (Fin n)) (hs : FiniteInfo.mass D (fun π => state π j) s ≠ 0) :
    ∑ x, kernel D hn j s x = 1 := FiniteInfo.conditional_total _ _ _ _ hs

private lemma law_nonneg {n : ℕ}
    {D : Equiv.Perm (Fin n) → ℝ} (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (a q : ℕ) (z : DeletionTrace.Trace (Fin n) q) : 0 ≤ law D hn a q z := by
  induction q with
  | zero => exact FiniteInfo.mass_nonneg hD.1 _ _
  | succ q ih => exact mul_nonneg (ih z.1) (kernel_nonneg hD hn _ _ _)

private lemma law_last {n : ℕ}
    {D : Equiv.Perm (Fin n) → ℝ} (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (a q : ℕ) (haq : a + q ≤ n) :
    FiniteInfo.mass (law D hn a q) DeletionTrace.last =
      FiniteInfo.mass D (fun π => state π (a + q)) := by
  induction q with
  | zero =>
    exact FiniteInfo.mass_id (FiniteInfo.mass D (fun π => state π a))
  | succ q ih =>
    have hi := ih (by omega)
    have hstep := FiniteInfo.mass_extend_joint (law D hn a q) DeletionTrace.last
      (kernel D hn (a + q))
    rw [hi] at hstep
    have hstep' : FiniteInfo.mass (law D hn a (q + 1))
        (fun z : DeletionTrace.Trace (Fin n) (q + 1) => (DeletionTrace.last z.1, z.2)) =
        FiniteInfo.mass D (fun π => (state π (a + q), element hn π (a + q))) := by
      calc
        _ = (fun z : Finset (Fin n) × Fin n =>
            FiniteInfo.mass D (fun π => state π (a + q)) z.1 * kernel D hn (a + q) z.1 z.2) := hstep
        _ = _ := by
          funext z
          exact FiniteInfo.mass_mul_conditional hD.1 _ _ _ _
    have hmap := congrArg (fun P => FiniteInfo.mass P
      (fun z : Finset (Fin n) × Fin n => z.1.erase z.2)) hstep'
    rw [FiniteInfo.mass_comp, FiniteInfo.mass_comp] at hmap
    change FiniteInfo.mass (law D hn a (q + 1)) DeletionTrace.last = _ at hmap
    rw [hmap]
    apply congrArg (FiniteInfo.mass D)
    funext π
    exact state_succ hn π (by omega)

private lemma law_kernel_total {n : ℕ}
    {D : Equiv.Perm (Fin n) → ℝ} (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (a q : ℕ) (haq : a + q ≤ n) (z : DeletionTrace.Trace (Fin n) q)
    (hz : law D hn a q z ≠ 0) :
    ∑ x, kernel D hn (a + q) (DeletionTrace.last z) x = 1 := by
  apply kernel_total
  have hzpos := lt_of_le_of_ne (law_nonneg hD hn a q z) (Ne.symm hz)
  have h := hzpos.trans_le (FiniteInfo.atom_le_mass (law_nonneg hD hn a q) DeletionTrace.last z)
  rw [law_last hD hn a q haq] at h
  exact h.ne'

private lemma law_prob {n : ℕ}
    {D : Equiv.Perm (Fin n) → ℝ} (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (a q : ℕ) (haq : a + q ≤ n) : FiniteInfo.IsProb (law D hn a q) := by
  induction q with
  | zero => exact FiniteInfo.mass_prob hD _
  | succ q ih =>
    have h := FiniteInfo.extend_prob (ih (by omega))
      (fun z x => kernel D hn (a + q) (DeletionTrace.last z) x)
      (fun z x => kernel_nonneg hD hn _ _ _)
      (fun z hz => law_kernel_total hD hn a q (by omega) z hz)
    exact h

private lemma law_first {n : ℕ}
    {D : Equiv.Perm (Fin n) → ℝ} (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (a q : ℕ) (haq : a + q ≤ n) :
    FiniteInfo.mass (law D hn a q) DeletionTrace.first =
      FiniteInfo.mass D (fun π => state π a) := by
  induction q with
  | zero => exact FiniteInfo.mass_id (FiniteInfo.mass D (fun π => state π a))
  | succ q ih =>
    have h := FiniteInfo.mass_extend_fst (law D hn a q)
      (fun z x => kernel D hn (a + q) (DeletionTrace.last z) x)
      (law_kernel_total hD hn a q (by omega))
    have hmap := congrArg (fun P => FiniteInfo.mass P DeletionTrace.first) h
    rw [FiniteInfo.mass_comp] at hmap
    exact hmap.trans (ih (by omega))

private lemma kernel_pos_mem {n : ℕ}
    {D : Equiv.Perm (Fin n) → ℝ} (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    {j : ℕ} (hj : j < n) {s : Finset (Fin n)} {x : Fin n}
    (hx : 0 < kernel D hn j s x) : x ∈ s := by
  have hnum : 0 < FiniteInfo.mass D (fun π => (state π j, element hn π j)) (s, x) := by
    by_contra h
    have hz := le_antisymm (le_of_not_gt h) (FiniteInfo.mass_nonneg hD.1 _ _)
    simp [kernel, FiniteInfo.conditional, hz] at hx
  obtain ⟨π, hπ, _⟩ := FiniteInfo.mass_pos_exists _ hnum
  have he := element_mem hn π hj
  rw [Prod.mk.inj hπ |>.1, Prod.mk.inj hπ |>.2] at he
  exact he

private lemma law_valid {n : ℕ}
    {D : Equiv.Perm (Fin n) → ℝ} (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (a q : ℕ) (haq : a + q ≤ n) (z : DeletionTrace.Trace (Fin n) q)
    (hz : law D hn a q z ≠ 0) : DeletionTrace.Valid z := by
  induction q with
  | zero => trivial
  | succ q ih =>
    have hz' : law D hn a q z.1 ≠ 0 ∧ kernel D hn (a + q) (DeletionTrace.last z.1) z.2 ≠ 0 :=
      mul_ne_zero_iff.mp hz
    exact ⟨ih (by omega) z.1 hz'.1,
      kernel_pos_mem hD hn (by omega)
        (lt_of_le_of_ne (kernel_nonneg hD hn _ _ _) (Ne.symm hz'.2))⟩

private lemma entropy_upper {n : ℕ}
    {D : Equiv.Perm (Fin n) → ℝ} (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (a q : ℕ) (hq : 0 < q) (haq : a + q ≤ n) :
    entropyNats (law D hn a q) ≤ 2 * entropyNats D + (q : ℝ) * Real.log q := by
  have h := FiniteInfo.entropy_fiber_bound (law_prob hD hn a q haq) DeletionTrace.Valid
    (law_valid hD hn a q haq) DeletionTrace.first DeletionTrace.last (q ^ q) (pow_pos hq _)
    (fun s t => by
      convert DeletionTrace.fiber_card (E := Fin n) (q := q) s t using 1
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  rw [law_first hD hn a q haq, law_last hD hn a q haq] at h
  have h1 := FiniteInfo.entropy_mass_le hD (fun π => state π a)
  have h2 := FiniteInfo.entropy_mass_le hD (fun π => state π (a + q))
  rw [Nat.cast_pow, Real.log_pow] at h
  linarith

private noncomputable def collision {n : ℕ} (D : Equiv.Perm (Fin n) → ℝ) (hn : 0 < n) (j : ℕ) : ℝ :=
  FiniteInfo.expect D (fun π => ∑ x, (kernel D hn j (state π j) x) ^ 2)

private lemma collision_nonneg {n : ℕ}
    {D : Equiv.Perm (Fin n) → ℝ} (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (j : ℕ) : 0 ≤ collision D hn j := by
  exact Finset.sum_nonneg fun π _ =>
    mul_nonneg (hD.1 _) (Finset.sum_nonneg fun x _ => sq_nonneg _)

private lemma law_collision {n : ℕ}
    {D : Equiv.Perm (Fin n) → ℝ} (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (a q : ℕ) (haq : a + q ≤ n) :
    FiniteInfo.expect (law D hn a q)
        (fun z => ∑ x, (kernel D hn (a + q) (DeletionTrace.last z) x) ^ 2) =
      collision D hn (a + q) := by
  rw [← FiniteInfo.expect_mass (law D hn a q) DeletionTrace.last
      (fun s => ∑ x, (kernel D hn (a + q) s x) ^ 2),
    law_last hD hn a q haq, FiniteInfo.expect_mass]
  rfl

private lemma entropy_lower {n : ℕ}
    {D : Equiv.Perm (Fin n) → ℝ} (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (a q : ℕ) (haq : a + q ≤ n) {b : ℝ} (hb : 0 < b) :
    (q : ℝ) * (1 + Real.log b) - b * ∑ r ∈ Finset.range q, collision D hn (a + r) ≤
      entropyNats (law D hn a q) := by
  induction q with
  | zero => simpa using FiniteInfo.entropy_nonneg (law_prob hD hn a 0 haq)
  | succ q ih =>
    have h := FiniteInfo.entropy_extend_lower (law_prob hD hn a q (by omega))
      (fun z x => kernel D hn (a + q) (DeletionTrace.last z) x)
      (fun z x => kernel_nonneg hD hn _ _ _) (law_kernel_total hD hn a q (by omega)) hb
    rw [law_collision hD hn a q (by omega)] at h
    have hi := ih (by omega)
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    change _ ≤ entropyNats (fun z : DeletionTrace.Trace (Fin n) q × Fin n =>
      law D hn a q z.1 * kernel D hn (a + q) (DeletionTrace.last z.1) z.2)
    linarith

private noncomputable def collisionCost {n : ℕ} (D : Equiv.Perm (Fin n) → ℝ) (hn : 0 < n)
    (x : Fin n) (s : Finset (Fin n)) : ℝ :=
  (s.card : ℝ) * kernel D hn (n - s.card) s x

private lemma collisionCost_nonneg {n : ℕ} {D : Equiv.Perm (Fin n) → ℝ}
    (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (s : Finset (Fin n)) (x : Fin n) : 0 ≤ collisionCost D hn x s :=
  mul_nonneg (Nat.cast_nonneg _) (kernel_nonneg hD hn _ _ _)

private lemma collisionCost_average {n : ℕ} {D : Equiv.Perm (Fin n) → ℝ}
    (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    (s : Finset (Fin n)) : ∑ x ∈ s, collisionCost D hn x s ≤ (s.card : ℝ) := by
  unfold collisionCost
  rw [← Finset.mul_sum]
  have h : ∑ x ∈ s, kernel D hn (n - s.card) s x ≤ 1 := by
    calc
      _ ≤ ∑ x : Fin n, kernel D hn (n - s.card) s x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => kernel_nonneg hD hn _ _ _)
      _ ≤ 1 := FiniteInfo.conditional_total_le _ _ _ _
  simpa using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)

private lemma collisionCost_level {n : ℕ} {D : Equiv.Perm (Fin n) → ℝ}
    (hD : FiniteInfo.IsProb D) (hn : 0 < n)
    {j : ℕ} (hj : j < n) :
    FiniteInfo.expect D (fun π => collisionCost D hn (element hn π j) (state π j)) =
      ((n - j : ℕ) : ℝ) * collision D hn j := by
  have hc : ∀ π, collisionCost D hn (element hn π j) (state π j) =
      ((n - j : ℕ) : ℝ) * kernel D hn j (state π j) (element hn π j) := by
    intro π
    simp only [collisionCost, state_card, Nat.sub_sub_self hj.le]
  simp_rw [hc]
  rw [FiniteInfo.expect_mul]
  congr 1
  exact FiniteInfo.conditional_collision hD _ _

private lemma reverse_sum {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n))
    (c : Fin n → Finset (Fin n) → ℝ) :
    (∑ i : Fin n, c (π i) (prefixSet π (i.val + 1))) =
      ∑ j ∈ Finset.range n, c (element hn π j) (state π j) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine (Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ ?_)
  intro i
  have he : element hn π (Fin.rev i).val = π i := by
    unfold element
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  rw [show (Fin.revPerm i) = Fin.rev i from rfl, he]
  unfold state
  congr 2
  simp only [Fin.val_rev]
  omega

private lemma efficiency_collision {n : ℕ} {p : PMF (Equiv.Perm (Fin n))} {α : ℝ}
    (heff : BackwardsEfficient p α) (hn : 0 < n) :
    ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * collision (fun π => (p π).toReal) hn j ≤ α * n := by
  let D : Equiv.Perm (Fin n) → ℝ := fun π => (p π).toReal
  have hD : FiniteInfo.IsProb D := pmf_isProb p
  have h := heff (collisionCost D hn) (fun s x _ => collisionCost_nonneg hD hn s x)
    (collisionCost_average hD hn)
  simp_rw [reverse_sum hn, Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  calc
    _ = ∑ j ∈ Finset.range n,
        FiniteInfo.expect D (fun π => collisionCost D hn (element hn π j) (state π j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (collisionCost_level hD hn (Finset.mem_range.mp hj)).symm
    _ ≤ α * n := h

end ReverseLaw

/-- Under the backwards-efficiency hypothesis for `p`, the constant-one insertion cost forces `1 ≤ α` on a nonempty ground set. -/
public theorem BackwardsEfficient.one_le {n : ℕ} {p : PMF (Equiv.Perm (Fin n))}
    {α : ℝ} (heff : BackwardsEfficient p α) (hn : 0 < n) : 1 ≤ α := by
  have hD := (pmf_isProb p).2
  have h := heff (fun _ _ => 1) (by intros; exact zero_le_one) (by simp)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.sum_mul, hD, one_mul] at h
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  nlinarith

namespace BlockBounds

private lemma sum_blocks (t : ℕ → ℝ) (q m : ℕ) :
    (∑ k ∈ Finset.range m, ∑ r ∈ Finset.range q, t (k * q + r)) =
      ∑ j ∈ Finset.range (m * q), t j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

private lemma small_block {t : ℕ → ℝ} {n q : ℕ} {α : ℝ}
    (ht : ∀ j, 0 ≤ t j) (hα : 0 ≤ α) (hq : 0 < q) (hqn : 2 * q ≤ n)
    (hsum : ∑ j ∈ Finset.range n, t j ≤ α * n) :
    ∃ a, 2 * (a + q) ≤ n ∧ ∑ r ∈ Finset.range q, t (a + r) ≤ 4 * α * q := by
  let m := n / (2 * q)
  have hm : 0 < m := Nat.div_pos hqn (by omega)
  have hmn : m * (2 * q) ≤ n := Nat.div_mul_le_self _ _
  have hmqn : m * q ≤ n := by nlinarith
  have hnext : n < (m + 1) * (2 * q) := by
    have h := Nat.mod_lt n (show 0 < 2 * q by omega)
    have h' := Nat.mod_add_div n (2 * q)
    dsimp [m]
    nlinarith
  have hn4 : n ≤ 4 * m * q := by
    have h := Nat.mul_le_mul_right (2 * q) (show m + 1 ≤ 2 * m by omega)
    nlinarith
  have hb : ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range q, t (k * q + r) ≤ α * n := by
    rw [sum_blocks]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmqn)
      (fun j _ _ => ht j)).trans hsum
  have hav : α * n ≤ (m : ℝ) * (4 * α * q) := by
    have hn4' : (n : ℝ) ≤ 4 * (m : ℝ) * q := by exact_mod_cast hn4
    nlinarith [mul_le_mul_of_nonneg_left hn4' hα]
  have hex : ∃ k < m, (∑ r ∈ Finset.range q, t (k * q + r)) ≤ 4 * α * q := by
    by_contra h
    have hlt : ∀ k ∈ Finset.range m, 4 * α * q < ∑ r ∈ Finset.range q, t (k * q + r) := by
      intro k hk
      exact lt_of_not_ge fun hk' => h ⟨k, Finset.mem_range.mp hk, hk'⟩
    have hs := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne') hlt
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  obtain ⟨k, hk, hcost⟩ := hex
  refine ⟨k * q, ?_, hcost⟩
  have h := Nat.mul_le_mul_right (2 * q) (show k + 1 ≤ m by omega)
  nlinarith

private lemma unweight {t u : ℕ → ℝ} {n a q : ℕ} {α : ℝ}
    (hu : ∀ j, 0 ≤ u j) (htu : ∀ j < n, t j = ((n - j : ℕ) : ℝ) * u j)
    (haq : 2 * (a + q) ≤ n)
    (ht : ∑ r ∈ Finset.range q, t (a + r) ≤ 4 * α * q) :
    (n : ℝ) * (∑ r ∈ Finset.range q, u (a + r)) ≤ 8 * α * q := by
  have h : (n : ℝ) * (∑ r ∈ Finset.range q, u (a + r)) ≤
      2 * (∑ r ∈ Finset.range q, t (a + r)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hj : a + r < n := by omega
    have hj2 : n ≤ 2 * (n - (a + r)) := by omega
    have hj2' : (n : ℝ) ≤ 2 * ((n - (a + r) : ℕ) : ℝ) := by exact_mod_cast hj2
    rw [htu _ hj]
    nlinarith [mul_le_mul_of_nonneg_right hj2' (hu (a + r))]
  linarith

end BlockBounds

private lemma entropy_half_of_scale {n : ℕ} {α : ℝ} {p : PMF (Equiv.Perm (Fin n))}
    (heff : BackwardsEfficient p α) (hn : 0 < n) (q : ℕ) (hq : 0 < q)
    (hscale : 24 * α * (q : ℝ) ≤ n) :
    (q : ℝ) ≤ 2 * entropyNats (fun π => (p π).toReal) := by
  let D : Equiv.Perm (Fin n) → ℝ := fun π => (p π).toReal
  have hD : FiniteInfo.IsProb D := pmf_isProb p
  have hα := heff.one_le hn
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqn : 2 * q ≤ n := by
    have hqα := mul_le_mul_of_nonneg_right hα hqpos.le
    have h : 2 * (q : ℝ) ≤ n := by nlinarith
    exact_mod_cast h
  obtain ⟨a, haq, hcost⟩ := BlockBounds.small_block
    (t := fun j => ((n - j : ℕ) : ℝ) * ReverseLaw.collision D hn j)
    (fun j => mul_nonneg (Nat.cast_nonneg _) (ReverseLaw.collision_nonneg hD hn j))
    hαpos.le hq hqn (ReverseLaw.efficiency_collision heff hn)
  have hu := BlockBounds.unweight (ReverseLaw.collision_nonneg hD hn)
    (fun _ _ => rfl) haq hcost
  let S := ∑ r ∈ Finset.range q, ReverseLaw.collision D hn (a + r)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => ReverseLaw.collision_nonneg hD hn _
  have hS : 3 * S ≤ 1 := by
    have hm : 0 < 8 * α * (q : ℝ) := by positivity
    apply (mul_le_mul_iff_left₀ hm).mp
    calc
      (3 * S) * (8 * α * (q : ℝ)) = (24 * α * (q : ℝ)) * S := by ring
      _ ≤ (n : ℝ) * S := mul_le_mul_of_nonneg_right hscale hS0
      _ ≤ 8 * α * q := hu
      _ = 1 * (8 * α * q) := by ring
  have hb : 0 < 3 * (q : ℝ) := by positivity
  have hlo := ReverseLaw.entropy_lower hD hn a q (by omega) hb
  have hhi := ReverseLaw.entropy_upper hD hn a q hq (by omega)
  have hlog : (1 : ℝ) ≤ Real.log 3 := by
    have h := Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    simpa using h
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hqpos.ne'] at hlo
  have hcost' : (3 * (q : ℝ)) * S ≤ q := by
    nlinarith [mul_le_mul_of_nonneg_left hS hqpos.le]
  have hlog' := mul_le_mul_of_nonneg_left hlog hqpos.le
  change (q : ℝ) * (1 + (Real.log 3 + Real.log q)) - (3 * (q : ℝ)) * S ≤ _ at hlo
  nlinarith

/-- Backwards `α`-efficiency forces entropy at least `⌊n / (48 * α)⌋` in nats.
The factor `Real.log 2` converts Shannon entropy in bits to nats. For `n = 0`, Lean's
totalized division gives a zero lower bound even at `α = 0`. -/
public theorem floor_div_le_shannonEntropy {n : ℕ} {α : ℝ} {p : PMF (Equiv.Perm (Fin n))}
    (heff : BackwardsEfficient p α) :
    (⌊(n : ℝ) / (48 * α)⌋ : ℝ) ≤ InformationTheory.shannonEntropy p * Real.log 2 := by
  rw [InformationTheory.shannonEntropy, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  let D : Equiv.Perm (Fin n) → ℝ := fun π => (p π).toReal
  change _ ≤ entropyNats D
  have hD : FiniteInfo.IsProb D := pmf_isProb p
  have hH := FiniteInfo.entropy_nonneg hD
  by_cases hn : n = 0
  · subst n
    simpa using hH
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hα := heff.one_le hnpos
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hx : 0 ≤ (n : ℝ) / (48 * α) := by positivity
  rw [← natCast_floor_eq_intCast_floor hx]
  let k := ⌊(n : ℝ) / (48 * α)⌋₊
  change (k : ℝ) ≤ entropyNats D
  by_cases hk : k = 0
  · simpa [hk] using hH
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hf : (k : ℝ) ≤ (n : ℝ) / (48 * α) := Nat.floor_le hx
  have hs : 24 * α * ((2 * k : ℕ) : ℝ) ≤ n := by
    have h := (le_div_iff₀ (show 0 < 48 * α by positivity)).mp hf
    push_cast
    nlinarith
  have h := entropy_half_of_scale heff hnpos (2 * k) (by omega) hs
  push_cast at h
  linarith

/-- For nonnegative real weights of total mass one, under the expected-cost bound for every
normalised cost at level `α`, the natural-log entropy sum satisfies `⌊n / (48 * α)⌋ ≤ ∑ π, Real.negMulLog (D π)`. -/
public theorem floor_div_le_entropy_of_weights {n : ℕ} {α : ℝ}
    (D : Equiv.Perm (Fin n) → ℝ) (hD_nonneg : ∀ π, 0 ≤ D π) (hD_sum : ∑ π, D π = 1)
    (heff : ∀ c : Fin n → Finset (Fin n) → ℝ,
      (∀ Y x, x ∈ Y → 0 ≤ c x Y) →
      (∀ Y, ∑ x ∈ Y, c x Y ≤ (Y.card : ℝ)) →
      (∑ π, D π * ∑ i : Fin n, c (π i) (prefixSet π (i.val + 1))) ≤ α * n) :
    (⌊(n : ℝ) / (48 * α)⌋ : ℝ) ≤ ∑ π, Real.negMulLog (D π) := by
  let p : PMF (Equiv.Perm (Fin n)) := PMF.ofFintype (fun π => ENNReal.ofReal (D π)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ => hD_nonneg π), hD_sum, ENNReal.ofReal_one])
  have hweight (π : Equiv.Perm (Fin n)) : (p π).toReal = D π := by
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hD_nonneg π)]
  have hp : BackwardsEfficient p α := by
    rw [backwardsEfficient_iff]
    simpa only [hweight] using heff
  have h := floor_div_le_shannonEntropy hp
  simpa only [InformationTheory.shannonEntropy, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
    hweight] using h

end Cslib.Algorithms.Lean.BackwardsAnalysis
