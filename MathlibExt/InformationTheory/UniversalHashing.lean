/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalEntropy
public import MathlibExt.Complexity.AffineHash
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Algebra.Basic

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Universal hashing and conditional entropy

For a field of order `2^n` given by a linear bit representation, the first `ℓ` bits of the
product `a x` with a uniform multiplier `a` fail to isolate an input `x` within its fiber of
size `N` with probability at most `2^(-(ℓ - log₂ N))` whenever `ℓ > log₂ N`. For `(x, i, a, r)`
uniform, the conditional entropy, in bits, of the inner product `x ⊙ r` given `(f x, i, a,
(a x)|_(i+1), r)` is at most `(E log₂ N + 2) / n`.

Source: T. Holenstein, "Pseudorandom Generators from One-Way Functions: A Simple
Construction for Any Hardness", TCC 2006, Section 3.1, equation (1), and Section 4,
equations (4) and (5), Lemma 3 and its proof.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Complexity.AffineHash (Bits)
open Cslib.Probability.PMF (uniformOfFintype)

namespace InformationTheory
namespace UniversalHashing

open scoped BigOperators ENNReal

open Classical in
/-- The number of inputs `x'` with `f x' = f x`, counting `x` itself. -/
noncomputable def fiberSize {In Im : Type*} [Fintype In] (f : In → Im) (x : In) : ℕ :=
  (Finset.univ.filter fun x' => f x' = f x).card

/-- Another input gives the same function value and hash value. -/
def ambiguous {In Im S Out : Type*} (f : In → Im) (h : S → In → Out)
    (s : S) (x : In) : Prop :=
  ∃ x', x' ≠ x ∧ f x' = f x ∧ h s x' = h s x

open Classical in
/-- Non-isolation probability over the seed law `q`, with the input fixed. -/
noncomputable def ambiguityProbability {In Im S Out : Type*} [Fintype S]
    (f : In → Im) (h : S → In → Out) (q : PMF S) (x : In) : ℝ :=
  ∑ s with ambiguous f h s x, (q s).toReal

/-- Binary inner product, with its sum taken modulo two. -/
def innerProduct {n : ℕ} (x r : Bits n) : ZMod 2 :=
  ∑ j, x j * r j

/-- The first `i + 1` bits of the product in the field specified by `repr`. -/
def truncatedProduct {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (i : Fin n) (a x : Bits n) : Bits (i.val + 1) :=
  fun j => repr (repr.symm a * repr.symm x)
    (Fin.castLE (Nat.succ_le_of_lt i.isLt) j)

/-- Samples `(x, i, a, r)` with `x`, `a` and `r` `n`-bit strings and `i ∈ {0, …, n - 1}`, the
index of the hash length `i + 1`. -/
abbrev FieldSample (n : ℕ) := Bits n × Fin n × Bits n × Bits n

/-- Observations `(y, i, a, z, r)` with `y` an `m`-bit string, `i ∈ {0, …, n - 1}`, `a` and `r`
`n`-bit strings and `z` an `(i + 1)`-bit string; the index `i` records the hash length. -/
abbrev FieldObservation (n m : ℕ) :=
  Bits m × (Σ i : Fin n, Bits n × Bits (i.val + 1) × Bits n)

/-- The observation `g(x,i,a,r) = (f(x),i,a,(ax)|_i,r)`, with length `i.val + 1`. -/
def fieldObservation {n m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m)
    (w : FieldSample n) : FieldObservation n m :=
  (f w.1, ⟨w.2.1, (w.2.2.1, truncatedProduct repr w.2.1 w.2.2.1 w.1, w.2.2.2)⟩)

/-- The joint law of `g(W)` and `P(W) = X ⊙ R`, the binary inner product of `X` and `R`, for
`W = (X, I, A, R)` uniform on samples, that is with `X`, `I`, `A` and `R` independent and
uniform. -/
noncomputable def fieldLaw {n m : ℕ} [NeZero n] {K : Type*}
    [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m) :
    PMF (FieldObservation n m × ZMod 2) :=
  (uniformOfFintype (FieldSample n)).map fun w =>
    (fieldObservation repr f w, innerProduct w.1 w.2.2.2)

end UniversalHashing

open UniversalHashing
open scoped BigOperators ENNReal

private def zeroPrefixEquiv (n ℓ : ℕ) (hle : ℓ ≤ n) :
    {v : Bits n // ∀ j : Fin ℓ, v (Fin.castLE hle j) = 0} ≃
      ({j : Fin n // ℓ ≤ j.val} → ZMod 2) where
  toFun v j := v.val j.val
  invFun v := ⟨fun j => if h : j.val < ℓ then 0 else v ⟨j, Nat.le_of_not_gt h⟩,
    by intro j; simp⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    by_cases h : j.val < ℓ
    · simp only [h, dite_true]
      exact (v.property ⟨j.val, h⟩).symm
    · simp [h]
  right_inv v := by
    funext j
    simp [Nat.not_lt.mpr j.property]
open Classical in
private theorem zeroPrefix_card (n ℓ : ℕ) (hle : ℓ ≤ n) :
    Fintype.card {v : Bits n // ∀ j : Fin ℓ, v (Fin.castLE hle j) = 0} = 2 ^ (n - ℓ) := by
  classical
  rw [Fintype.card_congr (zeroPrefixEquiv n ℓ hle), Fintype.card_fun, ZMod.card]
  congr 1
  let e : {j : Fin n // ℓ ≤ j.val} ≃ Fin (n - ℓ) :=
    { toFun := fun j => ⟨j.val.val - ℓ, by omega⟩
      invFun := fun j => ⟨⟨j.val + ℓ, by omega⟩, by simp⟩
      left_inv := fun j => by apply Subtype.ext; apply Fin.ext; simp; omega
      right_inv := fun j => by apply Fin.ext; simp }
  simpa using Fintype.card_congr e
open Classical in
private theorem collision_card {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (i : Fin n) (x' x : Bits n) (hxx : x' ≠ x) :
    (Finset.univ.filter fun a => truncatedProduct repr i a x' =
      truncatedProduct repr i a x).card = 2 ^ (n - (i.val + 1)) := by
  classical
  have hd : repr.symm x' - repr.symm x ≠ 0 :=
    sub_ne_zero.mpr fun h => hxx (repr.symm.injective h)
  let e : Bits n ≃ Bits n :=
    (repr.toEquiv.symm.trans (Equiv.mulRight₀ (repr.symm x' - repr.symm x) hd)).trans
      repr.toEquiv
  have he (a : Bits n) : e a = repr (repr.symm a * (repr.symm x' - repr.symm x)) := rfl
  have hp (a : Bits n) : truncatedProduct repr i a x' = truncatedProduct repr i a x ↔
      ∀ j : Fin (i.val + 1), (e a) (Fin.castLE (Nat.succ_le_of_lt i.isLt) j) = 0 := by
    rw [funext_iff]
    simp only [truncatedProduct, he, mul_sub, map_sub, Pi.sub_apply, sub_eq_zero]
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.subtypeEquiv (q := fun v : Bits n =>
    ∀ j : Fin (i.val + 1), v (Fin.castLE (Nat.succ_le_of_lt i.isLt) j) = 0) e hp)]
  exact zeroPrefix_card n (i.val + 1) (Nat.succ_le_of_lt i.isLt)
open Classical in
private theorem uniform_filtered_sum {S : Type*} [Fintype S] [Nonempty S] (p : S → Prop) :
    (∑ s with p s, ((uniformOfFintype S) s).toReal) =
      (Finset.univ.filter p).card / (Fintype.card S : ℝ) := by
  simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, div_eq_mul_inv]
open Classical in
private theorem ambiguity_count_le {In Im S Out : Type*} [Fintype In] [Fintype S]
    (f : In → Im) (h : S → In → Out) (x : In) :
    (Finset.univ.filter fun s => ambiguous f h s x).card ≤
      ∑ x' ∈ (Finset.univ.filter fun x' => x' ≠ x ∧ f x' = f x),
        (Finset.univ.filter fun s => h s x' = h s x).card := by
  classical
  have he : (Finset.univ.filter fun s => ambiguous f h s x) =
      (Finset.univ.filter fun x' => x' ≠ x ∧ f x' = f x).biUnion
        (fun x' => Finset.univ.filter fun s => h s x' = h s x) := by
    ext s
    constructor
    · intro hs
      obtain ⟨x', hne, hf, hh⟩ := (Finset.mem_filter.mp hs).2
      exact Finset.mem_biUnion.mpr ⟨x', by simp [hne, hf], by simp [hh]⟩
    · intro hs
      obtain ⟨x', hx', hh⟩ := Finset.mem_biUnion.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s,
        x', (Finset.mem_filter.mp hx').2.1, (Finset.mem_filter.mp hx').2.2,
        (Finset.mem_filter.mp hh).2⟩
  rw [he]
  exact Finset.card_biUnion_le
open Classical in
private theorem fiberSize_pos {In Im : Type*} [Fintype In] (f : In → Im) (x : In) :
    0 < fiberSize f x := by
  classical
  exact Finset.card_pos.mpr ⟨x, by simp⟩
open Classical in
private theorem ambiguity_le_ratio {n m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m) (x : Bits n) (i : Fin n) :
    ambiguityProbability f (truncatedProduct repr i) (uniformOfFintype (Bits n)) x ≤
      (fiberSize f x : ℝ) / (2 : ℝ) ^ (i.val + 1) := by
  classical
  let t := Finset.univ.filter fun x' => x' ≠ x ∧ f x' = f x
  have ht : t.card ≤ fiberSize f x :=
    Finset.card_le_card (by
      intro x' hx'
      simpa only [fiberSize, Finset.mem_filter, Finset.mem_univ, true_and] using
        (Finset.mem_filter.mp hx').2.2)
  have hcount := ambiguity_count_le f (truncatedProduct repr i) x
  have hc : (Finset.univ.filter fun a => ambiguous f (truncatedProduct repr i) a x).card ≤
      fiberSize f x * 2 ^ (n - (i.val + 1)) := by
    calc
      _ ≤ ∑ x' ∈ t, (Finset.univ.filter fun a => truncatedProduct repr i a x' =
          truncatedProduct repr i a x).card := by
        convert hcount using 1; congr 1 <;> ext <;> try simp [t]
        apply congrArg Finset.card
        exact (Finset.filter_congr_decidable _ _ (fun _ => Classical.propDecidable _)).symm
      _ = t.card * 2 ^ (n - (i.val + 1)) := by
        rw [Finset.sum_congr rfl (fun x' hx' =>
          collision_card repr i x' x (Finset.mem_filter.mp hx').2.1)]
        simp
      _ ≤ _ := Nat.mul_le_mul_right _ ht
  unfold ambiguityProbability
  rw [uniform_filtered_sum, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]
  have hden : 0 < (2 : ℝ) ^ n := by positivity
  calc
    _ ≤ ((fiberSize f x * 2 ^ (n - (i.val + 1)) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) hden.le
    _ = _ := by
      push_cast
      have hp : (2 : ℝ) ^ (n - (i.val + 1)) * 2 ^ (i.val + 1) = 2 ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt i.isLt)]
      field_simp
      nlinarith [hp]
open Classical in
private theorem isolation_bound {n m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m) (x : Bits n) (i : Fin n) :
    ambiguityProbability f (truncatedProduct repr i) (uniformOfFintype (Bits n)) x ≤
      (2 : ℝ) ^ (-((i.val + 1 : ℕ) - Real.logb 2 (fiberSize f x))) := by
  have hn : 0 < (fiberSize f x : ℝ) := by exact_mod_cast fiberSize_pos f x
  rw [neg_sub, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    Real.rpow_logb (by norm_num) (by norm_num) hn, Real.rpow_natCast]
  exact ambiguity_le_ratio repr f x i

private theorem bit_row_le (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    -(u * Real.logb 2 (u / (u + v)) + v * Real.logb 2 (v / (u + v))) ≤ u + v := by
  by_cases hz : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0]
  · have hr : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm hz)
    have hfrac : 1 - u / (u + v) = v / (u + v) := by field_simp; ring
    have hb := Real.binEntropy_le_log_two (p := u / (u + v))
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hfrac,
      Real.negMulLog, Real.negMulLog] at hb
    have hm := mul_le_mul_of_nonneg_left hb hr.le
    have he : (u + v) * (-(u / (u + v)) * Real.log (u / (u + v)) +
        -(v / (u + v)) * Real.log (v / (u + v))) =
          -(u * Real.log (u / (u + v)) + v * Real.log (v / (u + v))) := by
      field_simp
      ring
    rw [he] at hm
    unfold Real.logb
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← neg_div,
      div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    exact hm
private theorem bit_row_pmf_le {G : Type*} [Finite G] (p : PMF (G × ZMod 2)) (g : G) :
    -(∑ b, (p (g, b)).toReal * Real.logb 2 ((p (g, b)).toReal /
      ((p.map Prod.fst) g).toReal)) ≤ ((p.map Prod.fst) g).toReal := by
  rw [PMF.toReal_map_fst_apply]
  have hsum (t : ZMod 2 → ℝ) : ∑ b, t b = t 0 + t 1 := by
    have hb : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hb]
    simp
  simp only [hsum]
  exact bit_row_le _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
private theorem bit_row_zero {G : Type*} [Finite G] (p : PMF (G × ZMod 2))
    (g : G) (b₀ : ZMod 2) (h : ∀ b, b ≠ b₀ → p (g, b) = 0) :
    -(∑ b, (p (g, b)).toReal * Real.logb 2 ((p (g, b)).toReal /
      ((p.map Prod.fst) g).toReal)) = 0 := by
  classical
  have hm : ((p.map Prod.fst) g).toReal = (p (g, b₀)).toReal := by
    rw [PMF.toReal_map_fst_apply]
    exact Finset.sum_eq_single b₀ (fun b _ hb => by simp [h b hb]) (by simp)
  rw [hm]
  rw [Finset.sum_eq_zero]
  · simp
  · intro b _
    by_cases hb : b = b₀
    · subst b
      by_cases hz : (p (g, b₀)).toReal = 0
      · simp [hz]
      · simp [hz]
    · simp [h b hb]
open Classical in
private theorem entropy_le_bad {W G : Type*} [Finite W] [Fintype G]
    (p : PMF W) (g : W → G) (φ : W → ZMod 2) (B : G → Prop)
    (hgood : ∀ a, ¬ B a → ∃ b, ∀ w, g w = a → φ w = b) :
    finiteConditionalEntropy (p.map fun w => (g w, φ w)) ≤
      ∑ a with B a, ((p.map g) a).toReal := by
  classical
  let := Fintype.ofFinite W
  let q := p.map fun w => (g w, φ w)
  have hmap : q.map Prod.fst = p.map g := by simp [q, PMF.map_comp, Function.comp_def]
  rw [finiteConditionalEntropy, ← Finset.sum_neg_distrib, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : B a
  · simp only [ha, ite_true]
    simpa only [q, hmap] using bit_row_pmf_le q a
  · simp only [ha, ite_false]
    obtain ⟨b, hb⟩ := hgood a ha
    have hzero : ∀ b', b' ≠ b → q (a, b') = 0 := by
      intro b' hb'
      simp only [q, PMF.map_apply, tsum_fintype]
      apply Finset.sum_eq_zero
      intro w _
      rw [ite_eq_right]
      intro hw
      exact hb' ((congrArg Prod.snd hw).trans (hb w (congrArg Prod.fst hw).symm))
    rw [bit_row_zero q a b hzero]
open Classical in
private theorem map_bad_sum {W G : Type*} [Fintype W] [Fintype G]
    (p : PMF W) (g : W → G) (B : G → Prop) :
    (∑ a with B a, ((p.map g) a).toReal) = ∑ w with B (g w), (p w).toReal := by
  classical
  have hreal (a : G) : ((p.map g) a).toReal = ∑ w, if a = g w then (p w).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    · intro w _
      split_ifs <;> simp [PMF.apply_ne_top]
  simp_rw [hreal, Finset.sum_filter]
  have hs (a : G) : (if B a then ∑ w, if a = g w then (p w).toReal else 0 else 0) =
      ∑ w, if B a then (if a = g w then (p w).toReal else 0) else 0 := by
    by_cases ha : B a <;> simp [ha]
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (g w) (fun a _ hne => by simp [hne]) (by simp)]
  simp
private theorem field_fiber_bit {n m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m) (w w' : FieldSample n)
    (hisolated : ¬ ambiguous f (truncatedProduct repr w.2.1) w.2.2.1 w.1)
    (heq : fieldObservation repr f w' = fieldObservation repr f w) :
    innerProduct w'.1 w'.2.2.2 = innerProduct w.1 w.2.2.2 := by
  rcases w with ⟨x, i, a, r⟩
  rcases w' with ⟨x', i', a', r'⟩
  have hi := congrArg (fun o : FieldObservation n m => o.2.1) heq
  change i' = i at hi
  subst i'
  have hp : f x' = f x ∧ a' = a ∧ truncatedProduct repr i a' x' =
      truncatedProduct repr i a x ∧ r' = r := by
    simpa only [fieldObservation, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
      and_assoc] using heq
  rcases hp with ⟨hf, rfl, hh, rfl⟩
  have hx : x' = x := by
    by_contra hne
    exact hisolated ⟨x', hne, hf, hh⟩
  subst x'
  rfl
open Classical in
private theorem field_entropy_le_ambiguity {n m : ℕ} [NeZero n] {K : Type*}
    [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m) :
    finiteConditionalEntropy (fieldLaw repr f) ≤
      ∑ w : FieldSample n with ambiguous f (truncatedProduct repr w.2.1) w.2.2.1 w.1,
        ((uniformOfFintype (FieldSample n)) w).toReal := by
  classical
  let g := fieldObservation repr f
  let φ : FieldSample n → ZMod 2 := fun w => innerProduct w.1 w.2.2.2
  let B : FieldObservation n m → Prop := fun a =>
    ¬ ∃ b, ∀ w, g w = a → φ w = b
  have h := entropy_le_bad (uniformOfFintype (FieldSample n)) g φ B (by
    intro a ha
    exact Classical.not_not.mp ha)
  rw [map_bad_sum] at h
  refine h.trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    by_contra hnot
    exact hw ⟨φ w, fun w' hw' => field_fiber_bit repr f w w' hnot hw'⟩
  · intro _ _ _
    exact ENNReal.toReal_nonneg
open Classical in
private theorem field_entropy_le_average {n m : ℕ} [NeZero n] {K : Type*}
    [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m) :
    finiteConditionalEntropy (fieldLaw repr f) ≤
      (∑ x : Bits n, ((uniformOfFintype (Bits n)) x).toReal *
        ∑ i : Fin n, ambiguityProbability f (truncatedProduct repr i)
          (uniformOfFintype (Bits n)) x) / (n : ℝ) := by
  classical
  refine (field_entropy_le_ambiguity repr f).trans_eq ?_
  let q := uniformOfFintype (Bits n)
  let t := uniformOfFintype (Fin n)
  have ht (i : Fin n) : (t i).toReal = (n : ℝ)⁻¹ := by
    simp [t, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  have hsum : ∑ r : Bits n, (q r).toReal = 1 := by
    simp [q, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  have hw (x : Bits n) (i : Fin n) (a r : Bits n) :
      ((uniformOfFintype (FieldSample n)) (x, i, a, r)).toReal =
        (q x).toReal * (t i).toReal * (q a).toReal * (q r).toReal := by
    simp [q, t, FieldSample, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_prod, ENNReal.toReal_inv, mul_inv_rev]
    ring
  rw [Finset.sum_filter]
  simp only [FieldSample, Fintype.sum_prod_type]
  simp_rw [hw]
  have hi (x : Bits n) (i : Fin n) (a r : Bits n) :
      (if ambiguous f (truncatedProduct repr i) a x then
        (q x).toReal * (t i).toReal * (q a).toReal * (q r).toReal else 0) =
      (q x).toReal * (t i).toReal *
        (if ambiguous f (truncatedProduct repr i) a x then (q a).toReal else 0) *
          (q r).toReal := by
    split_ifs <;> ring
  simp_rw [hi, ← Finset.mul_sum, hsum, mul_one, ← Finset.mul_sum, ht]
  simp only [ambiguityProbability, Finset.sum_filter]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [q]
  ring

private theorem length_sum_le (N : ℝ) (hN : 1 ≤ N) (n : ℕ) (u : ℕ → ℝ)
    (hu : ∀ j, u j ≤ 1) (hr : ∀ j, u j ≤ N / (2 : ℝ) ^ (j + 1)) :
    ∑ j ∈ Finset.range n, u j ≤ Real.logb 2 N + 2 := by
  let k := Nat.ceil (Real.logb 2 N)
  have hlog : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) hN
  have hk : (k : ℝ) < Real.logb 2 N + 1 := Nat.ceil_lt_add_one hlog
  have hpow : N ≤ (2 : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by linarith)).mp (Nat.le_ceil _)
  by_cases hnk : n ≤ k
  · have hs : ∑ j ∈ Finset.range n, u j ≤ (n : ℝ) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hu j
        _ = _ := by simp
    have hnk' : (n : ℝ) ≤ k := by exact_mod_cast hnk
    linarith
  · have hkn : k ≤ n := Nat.le_of_not_ge hnk
    rw [← Nat.add_sub_of_le hkn, Finset.sum_range_add]
    have hhead : ∑ j ∈ Finset.range k, u j ≤ (k : ℝ) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun j _ => hu j
        _ = _ := by simp
    have hterm (j : ℕ) : u (k + j) ≤ (1 / 2 : ℝ) ^ (j + 1) := by
      calc
        _ ≤ N / (2 : ℝ) ^ (k + j + 1) := hr (k + j)
        _ ≤ 2 ^ k / (2 : ℝ) ^ (k + j + 1) :=
          div_le_div_of_nonneg_right hpow (by positivity)
        _ = _ := by
          rw [show k + j + 1 = k + (j + 1) by omega, pow_add, div_pow]
          field_simp
          simp
    have htail : ∑ j ∈ Finset.range (n - k), (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
      have hg := geom_sum_mul (1 / 2 : ℝ) (n - k)
      have hp : 0 ≤ (1 / 2 : ℝ) ^ (n - k) := by positivity
      simp_rw [pow_succ]
      rw [← Finset.sum_mul]
      nlinarith
    have hs := (Finset.sum_le_sum fun j (_ : j ∈ Finset.range (n - k)) => hterm j).trans htail
    linarith

open Classical in
private theorem ambiguity_le_one {n m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m) (x : Bits n) (i : Fin n) :
    ambiguityProbability f (truncatedProduct repr i) (uniformOfFintype (Bits n)) x ≤ 1 := by
  classical
  unfold ambiguityProbability
  rw [uniform_filtered_sum]
  apply (div_le_one (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card (Bits n))).mpr
  exact_mod_cast Finset.card_filter_le _ _
open Classical in
private theorem ambiguity_length_sum {n m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m) (x : Bits n) :
    (∑ i : Fin n, ambiguityProbability f (truncatedProduct repr i)
      (uniformOfFintype (Bits n)) x) ≤ Real.logb 2 (fiberSize f x) + 2 := by
  classical
  let u : ℕ → ℝ := fun j => if hj : j < n then
    ambiguityProbability f (truncatedProduct repr ⟨j, hj⟩) (uniformOfFintype (Bits n)) x else 0
  have hu (j : ℕ) : u j ≤ 1 := by
    dsimp only [u]
    split_ifs with hj
    · exact ambiguity_le_one repr f x ⟨j, hj⟩
    · norm_num
  have hr (j : ℕ) : u j ≤ (fiberSize f x : ℝ) / (2 : ℝ) ^ (j + 1) := by
    dsimp only [u]
    split_ifs with hj
    · exact ambiguity_le_ratio repr f x ⟨j, hj⟩
    · positivity
  have h := length_sum_le (fiberSize f x) (by exact_mod_cast fiberSize_pos f x) n u hu hr
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [u, dite_eq_ite, Fin.isLt, dite_true] using h

open Classical in
/-- Universal hashing isolates preimages and bounds the remaining entropy, in bits.
For positive `n`, `repr` fixes a linear bit representation of a finite field of order
`2^n`; for the index `i`, the hash length is `ℓ = i + 1`, ranging from one through `n`. For
every input and length `ℓ` exceeding the base-two logarithm of its fiber size `N`, the field hash
fails to isolate that input with probability at most `2^(-(ℓ - log₂ N))`. The independent
uniform experiment with observation `g` and binary inner-product predicate `P` has
conditional entropy at most `(E log₂ N + 2) / n`.

Source: T. Holenstein, "Pseudorandom Generators from One-Way Functions: A Simple
Construction for Any Hardness", TCC 2006, Section 3.1, equation (1), and Section 4,
equations (4) and (5), Lemma 3 and its proof. -/
public theorem universalHashingIsolationEntropy
    {n m : ℕ} [NeZero n] {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m) :
    (∀ (x : Bits n) (i : Fin n),
      Real.logb 2 (fiberSize f x) < (i.val + 1 : ℕ) →
        ambiguityProbability f (truncatedProduct repr i) (uniformOfFintype (Bits n)) x ≤
          (2 : ℝ) ^ (-((i.val + 1 : ℕ) - Real.logb 2 (fiberSize f x)))) ∧
    (finiteConditionalEntropy (fieldLaw repr f) ≤
      ((∑ x : Bits n, ((uniformOfFintype (Bits n)) x).toReal * Real.logb 2 (fiberSize f x)) + 2) /
        (n : ℝ))
    := by
  constructor
  · intro x i _
    exact isolation_bound repr f x i
  · have h := field_entropy_le_average repr f
    refine h.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
    calc
      _ ≤ ∑ x : Bits n, ((uniformOfFintype (Bits n)) x).toReal *
          (Real.logb 2 (fiberSize f x) + 2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (ambiguity_length_sum repr f x) ENNReal.toReal_nonneg
      _ = _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        have hs : ∑ x : Bits n, ((uniformOfFintype (Bits n)) x).toReal = 1 := by
          simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
        rw [hs, one_mul]

end InformationTheory
