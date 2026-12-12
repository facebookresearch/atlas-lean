/-
Forall LeanEval. Copyright 2026 Astrio Labs; Copyright 2026 Astrio, Inc.
Benchmark material from leanprover/lean-eval: Copyright 2026 Lean FRO, LLC.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from `proofs/rcf_quantifier_elimination/Submission.lean` in
https://github.com/astrio-labs/forall-lean-eval at 7650b121f37adc88b413f9fdffb52d951f13dff9.
Proof by Forall (Astrio). The source proofs are reorganized and adapted to the ATLAS syntax,
module boundaries, and pinned Mathlib. See N. O. Lwin, FORALL-LEAN-AGENT, arXiv:2610.00885.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic.Positivity

/-!
# Cauchy indices of real polynomial quotients

The index sums the signed changes at poles. Reciprocity computes the sum of the indices of
`q / p` and `p / q` from a leading coefficient and a degree. Applied to `p' * q / p`, the index
sums the sign of `q` over the distinct real roots of `p`, including multiple roots only once.
-/

namespace RealPolynomialIndex

open scoped Polynomial
open Polynomial

/-- The first nonzero Taylor coefficient at a point. It is zero for the zero polynomial. -/
private noncomputable def localCoeff (p : ℝ[X]) (a : ℝ) : ℝ :=
  (p.comp (X + C a)).trailingCoeff

private theorem localCoeff_eq_coeff (p : ℝ[X]) (a : ℝ) :
    localCoeff p a = (p.comp (X + C a)).coeff (p.rootMultiplicity a) := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  rfl

private theorem localCoeff_eq_div (p : ℝ[X]) (a : ℝ) :
    localCoeff p a = (p /ₘ (X - C a) ^ p.rootMultiplicity a).eval a :=
  eval_divByMonic_eq_trailingCoeff_comp.symm

@[simp] private theorem localCoeff_zero (a : ℝ) : localCoeff 0 a = 0 := by
  simp [localCoeff]

private theorem localCoeff_ne_zero {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) : localCoeff p a ≠ 0 := by
  rw [localCoeff_eq_div]
  exact eval_divByMonic_pow_rootMultiplicity_ne_zero a hp

private theorem localCoeff_mul (p q : ℝ[X]) (a : ℝ) :
    localCoeff (p * q) a = localCoeff p a * localCoeff q a := by
  simp only [localCoeff, mul_comp, trailingCoeff_mul]

@[simp] private theorem localCoeff_C (c a : ℝ) : localCoeff (C c) a = c := by
  simp [localCoeff, trailingCoeff]

private noncomputable def localCoeffHom (a : ℝ) : ℝ[X] →*₀ ℝ where
  toFun p := localCoeff p a
  map_zero' := localCoeff_zero a
  map_one' := by simp [localCoeff, trailingCoeff]
  map_mul' p q := localCoeff_mul p q a

private theorem localCoeff_pow (p : ℝ[X]) (n : ℕ) (a : ℝ) :
    localCoeff (p ^ n) a = localCoeff p a ^ n := (localCoeffHom a).map_pow p n

private theorem localCoeff_prod {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (a : ℝ) :
    localCoeff (∏ i ∈ s, p i) a = ∏ i ∈ s, localCoeff (p i) a :=
  map_prod (localCoeffHom a) p s

private theorem localCoeff_of_eval_ne_zero {p : ℝ[X]} {a : ℝ} (ha : p.eval a ≠ 0) :
    localCoeff p a = p.eval a := by
  rw [localCoeff_eq_div, rootMultiplicity_eq_zero ha, pow_zero, divByMonic_one]

private theorem localCoeff_derivative {p : ℝ[X]} (hp : p ≠ 0) {a : ℝ} (ha : p.IsRoot a) :
    localCoeff p.derivative a = (p.rootMultiplicity a : ℝ) * localCoeff p a := by
  have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
  have hc : p.derivative.comp (X + C a) = (p.comp (X + C a)).derivative := by
    simp [derivative_comp]
  rw [localCoeff_eq_coeff, derivative_rootMultiplicity_of_root ha, hc, coeff_derivative,
    Nat.sub_add_cancel hm, ← localCoeff_eq_coeff]
  have hcast : ((p.rootMultiplicity a - 1 : ℕ) : ℝ) + 1 = (p.rootMultiplicity a : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hm
  rw [hcast]
  ring

/-- A local Cauchy index. A pole contributes its sign when its order is odd. -/
private noncomputable def localIndex (p q : ℝ[X]) (a : ℝ) : ℚ :=
  if q.rootMultiplicity a < p.rootMultiplicity a ∧
      Odd (p.rootMultiplicity a + q.rootMultiplicity a) then
    (SignType.sign (localCoeff p a * localCoeff q a) : ℚ)
  else 0

@[simp] private theorem localIndex_zero_left (q : ℝ[X]) (a : ℝ) : localIndex 0 q a = 0 := by
  simp [localIndex]

@[simp] private theorem localIndex_zero_right (p : ℝ[X]) (a : ℝ) : localIndex p 0 a = 0 := by
  simp [localIndex]

/-- The logarithmic derivative has one signed contribution at every distinct root. -/
private theorem localIndex_derivative_mul {p : ℝ[X]} (hp : p ≠ 0) (q : ℝ[X])
    {a : ℝ} (ha : p.IsRoot a) :
    localIndex p (p.derivative * q) a = (SignType.sign (q.eval a) : ℚ) := by
  have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
  have hlc : localCoeff p a ≠ 0 := localCoeff_ne_zero hp a
  have hd : p.derivative ≠ 0 := by
    intro hz
    have hh := localCoeff_derivative hp ha
    rw [hz, localCoeff_zero] at hh
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hlc hh.symm
  by_cases hq : q = 0
  · simp [hq]
  have hmprod : (p.derivative * q).rootMultiplicity a =
      p.rootMultiplicity a - 1 + q.rootMultiplicity a := by
    rw [rootMultiplicity_mul (mul_ne_zero hd hq), derivative_rootMultiplicity_of_root ha]
  by_cases hqa : q.eval a = 0
  · have hmq : 0 < q.rootMultiplicity a := (rootMultiplicity_pos hq).mpr hqa
    simp [localIndex, hmprod, show ¬ (p.rootMultiplicity a - 1 + q.rootMultiplicity a <
      p.rootMultiplicity a) by omega, hqa]
  · have hmq : q.rootMultiplicity a = 0 := rootMultiplicity_eq_zero hqa
    have hlt : p.rootMultiplicity a - 1 < p.rootMultiplicity a := by omega
    have hodd : Odd (p.rootMultiplicity a + (p.rootMultiplicity a - 1)) := by
      refine ⟨p.rootMultiplicity a - 1, ?_⟩
      omega
    rw [localIndex, hmprod, hmq, add_zero, ite_eq_left ⟨hlt, hodd⟩,
      localCoeff_mul, localCoeff_derivative hp ha, localCoeff_of_eval_ne_zero hqa]
    have hpos : 0 < (p.rootMultiplicity a : ℝ) * localCoeff p a ^ 2 :=
      mul_pos (Nat.cast_pos.mpr hm) (sq_pos_of_ne_zero hlc)
    rw [show localCoeff p a * ((p.rootMultiplicity a : ℝ) * localCoeff p a * q.eval a) =
        ((p.rootMultiplicity a : ℝ) * localCoeff p a ^ 2) * q.eval a by ring,
      sign_mul, sign_pos hpos, one_mul]

/-- The Cauchy index of $q/p$ is the sum over distinct real roots $a$ of $p$. A pole of
odd order contributes the sign of the product of the first nonzero Taylor coefficients of $p$
and $q$ at $a$; other roots contribute zero. The index is zero if either polynomial is zero.

Sources: Astrio Labs, `forall-lean-eval`, `proofs/rcf_quantifier_elimination/Submission.lean`,
revision `7650b121f37adc88b413f9fdffb52d951f13dff9` (Apache 2.0). -/
public noncomputable def cauchyIndex (p q : ℝ[X]) : ℚ :=
  ∑ a ∈ p.roots.toFinset, localIndex p q a

private theorem localData_add_of_order_lt {p q : ℝ[X]} (hp : p ≠ 0) (a : ℝ)
    (h : p.rootMultiplicity a < q.rootMultiplicity a) :
    (p + q).rootMultiplicity a = p.rootMultiplicity a ∧
      localCoeff (p + q) a = localCoeff p a := by
  have hqcoeff : (q.comp (X + C a)).coeff (p.rootMultiplicity a) = 0 := by
    apply coeff_eq_zero_of_lt_natTrailingDegree
    rwa [← rootMultiplicity_eq_natTrailingDegree]
  have hcoeff : ((p + q).comp (X + C a)).coeff (p.rootMultiplicity a) = localCoeff p a := by
    simp only [add_comp, coeff_add, hqcoeff, add_zero, ← localCoeff_eq_coeff]
  have hn : ((p + q).comp (X + C a)).coeff (p.rootMultiplicity a) ≠ 0 := by
    rw [hcoeff]
    exact localCoeff_ne_zero hp a
  have hpq : p + q ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hupper : (p + q).rootMultiplicity a ≤ p.rootMultiplicity a := by
    rw [rootMultiplicity_eq_natTrailingDegree]
    exact natTrailingDegree_le_of_ne_zero hn
  have hlower : p.rootMultiplicity a ≤ (p + q).rootMultiplicity a := by
    simpa only [min_eq_left h.le] using rootMultiplicity_add a hpq
  have hm := le_antisymm hupper hlower
  exact ⟨hm, by rw [localCoeff_eq_coeff, hm, hcoeff]⟩

private theorem localIndex_mul_right (p r : ℝ[X]) (a : ℝ) : localIndex p (p * r) a = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hr : r = 0
  · simp [hr]
  have hm := rootMultiplicity_mul (mul_ne_zero hp hr) (x := a)
  simp [localIndex, hm, show ¬ (p.rootMultiplicity a + r.rootMultiplicity a <
    p.rootMultiplicity a) by omega]

/-- Adding a polynomial to a rational function does not change its local pole contribution. -/
private theorem localIndex_add_mul (p q r : ℝ[X]) (a : ℝ) :
    localIndex p (q + p * r) a = localIndex p q a := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hr : r = 0
  · simp [hr]
  by_cases hq : q = 0
  · simp [hq, localIndex_mul_right]
  have hm := rootMultiplicity_mul (mul_ne_zero hp hr) (x := a)
  by_cases hlt : q.rootMultiplicity a < p.rootMultiplicity a
  · have hlt' : q.rootMultiplicity a < (p * r).rootMultiplicity a := by
      rw [hm]
      omega
    obtain ⟨ho, hc⟩ := localData_add_of_order_lt hq a hlt'
    simp only [localIndex, ho, hc]
  · have hge : p.rootMultiplicity a ≤ q.rootMultiplicity a := Nat.le_of_not_gt hlt
    by_cases hsum : q + p * r = 0
    · simp [hsum, localIndex, show ¬ (q.rootMultiplicity a < p.rootMultiplicity a) from hlt]
    · have hnew : p.rootMultiplicity a ≤ (q + p * r).rootMultiplicity a := by
        apply le_trans (le_min hge ?_) (rootMultiplicity_add a hsum)
        rw [hm]
        omega
      simp [localIndex, hlt, not_lt.mpr hnew]

private theorem localIndex_C_mul_pos (p q : ℝ[X]) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    localIndex p (C c * q) a = localIndex p q a := by
  by_cases hq : q = 0
  · simp [hq]
  have hm : (C c * q).rootMultiplicity a = q.rootMultiplicity a := by
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc.ne') hq), rootMultiplicity_C,
      zero_add]
  simp only [localIndex, hm]
  split_ifs
  · rw [localCoeff_mul, localCoeff_C,
      mul_left_comm (localCoeff p a) c (localCoeff q a), sign_mul, sign_pos hc, one_mul]
  · rfl

/-- Scaling the numerator by a positive real constant preserves the Cauchy index.

Sources: Astrio Labs, `forall-lean-eval`, `proofs/rcf_quantifier_elimination/Submission.lean`,
revision `7650b121f37adc88b413f9fdffb52d951f13dff9` (Apache 2.0). -/
public theorem cauchyIndex_C_mul_pos (p q : ℝ[X]) {c : ℝ} (hc : 0 < c) :
    cauchyIndex p (C c * q) = cauchyIndex p q :=
  Finset.sum_congr rfl (fun a _ => localIndex_C_mul_pos p q hc a)

/-- Adding a polynomial multiple of the denominator to the numerator preserves the Cauchy index.

Sources: Astrio Labs, `forall-lean-eval`, `proofs/rcf_quantifier_elimination/Submission.lean`,
revision `7650b121f37adc88b413f9fdffb52d951f13dff9` (Apache 2.0). -/
public theorem cauchyIndex_add_mul (p q r : ℝ[X]) :
    cauchyIndex p (q + p * r) = cauchyIndex p q :=
  Finset.sum_congr rfl (fun a _ => localIndex_add_mul p q r a)

/-- A denominator of natural degree zero, including the zero polynomial, has Cauchy index zero.

Sources: Astrio Labs, `forall-lean-eval`, `proofs/rcf_quantifier_elimination/Submission.lean`,
revision `7650b121f37adc88b413f9fdffb52d951f13dff9` (Apache 2.0). -/
public theorem cauchyIndex_of_natDegree_zero {p : ℝ[X]} (hp : p.natDegree = 0) (q : ℝ[X]) :
    cauchyIndex p q = 0 := by
  rw [eq_C_of_natDegree_eq_zero hp]
  simp [cauchyIndex]

/-- Half the change of sign of a polynomial across a real root. -/
private noncomputable def polyJump (p : ℝ[X]) (a : ℝ) : ℚ :=
  if Odd (p.rootMultiplicity a) then (SignType.sign (localCoeff p a) : ℚ) else 0

private theorem localIndex_reciprocal (p q : ℝ[X]) (a : ℝ) :
    localIndex p q a + localIndex q p a = polyJump (p * q) a := by
  by_cases hp : p = 0
  · simp [hp, polyJump]
  by_cases hq : q = 0
  · simp [hq, polyJump]
  rw [polyJump, rootMultiplicity_mul (mul_ne_zero hp hq), localCoeff_mul]
  rcases lt_trichotomy (p.rootMultiplicity a) (q.rootMultiplicity a) with hlt | heq | hgt
  · simp [localIndex, hlt, hlt.not_gt, Nat.add_comm, mul_comm]
  · have he : ¬ Odd (q.rootMultiplicity a + q.rootMultiplicity a) :=
      Nat.not_odd_iff_even.mpr ⟨_, rfl⟩
    simp [localIndex, heq, he]
  · simp [localIndex, hgt, hgt.not_gt]

private noncomputable def polyJumpSum (p : ℝ[X]) : ℚ := ∑ a ∈ p.roots.toFinset, polyJump p a

/-- Reciprocity reduces the two Cauchy indices to the total sign change of a polynomial. -/
private theorem cauchyIndex_reciprocal (p q : ℝ[X]) :
    cauchyIndex p q + cauchyIndex q p = polyJumpSum (p * q) := by
  classical
  by_cases hp : p = 0
  · simp [hp, cauchyIndex, polyJumpSum]
  by_cases hq : q = 0
  · simp [hq, cauchyIndex, polyJumpSum]
  have hpq := mul_ne_zero hp hq
  have hs₁ : p.roots.toFinset ⊆ (p * q).roots.toFinset := by
    rw [roots_mul hpq, Multiset.toFinset_add]
    exact Finset.subset_union_left
  have hs₂ : q.roots.toFinset ⊆ (p * q).roots.toFinset := by
    rw [roots_mul hpq, Multiset.toFinset_add]
    exact Finset.subset_union_right
  have hsum₁ : cauchyIndex p q = ∑ a ∈ (p * q).roots.toFinset, localIndex p q a := by
    apply Finset.sum_subset hs₁
    intro a _ ha
    have hn : ¬ p.IsRoot a := fun h => ha (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))
    simp [localIndex, rootMultiplicity_eq_zero hn]
  have hsum₂ : cauchyIndex q p = ∑ a ∈ (p * q).roots.toFinset, localIndex q p a := by
    apply Finset.sum_subset hs₂
    intro a _ ha
    have hn : ¬ q.IsRoot a := fun h => ha (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h))
    simp [localIndex, rootMultiplicity_eq_zero hn]
  rw [hsum₁, hsum₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => localIndex_reciprocal p q a)

private noncomputable def orderSign (a b : ℝ) : ℚ := if a < b then -1 else 1

private noncomputable def orderSignSum (s : Finset ℝ) : ℚ :=
  ∑ a ∈ s, ∏ b ∈ s, orderSign a b

/-- Alternating signs of a finite ordered set telescope to its parity. -/
private theorem orderSignSum_eq (s : Finset ℝ) :
    orderSignSum s = if Odd s.card then 1 else 0 := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp [orderSignSum]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => (hlt a h).false
    have htop : (∏ b ∈ s, orderSign a b) = 1 := by
      apply Finset.prod_eq_one
      intro b hb
      exact ite_eq_right (hlt b hb).not_gt
    have hrest : (∑ b ∈ s, orderSign b a * ∏ c ∈ s, orderSign b c) =
        -orderSignSum s := by
      rw [orderSignSum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      simp only [orderSign, ite_eq_left (hlt b hb), neg_one_mul]
    have hrec : orderSignSum (insert a s) = 1 - orderSignSum s := by
      simp only [orderSignSum, Finset.sum_insert ha, Finset.prod_insert ha]
      rw [show orderSign a a = 1 by simp [orderSign], one_mul, htop, hrest]
      simp only [sub_eq_add_neg, orderSignSum]
    rw [hrec, ih, Finset.card_insert_of_notMem ha]
    have hpar : Odd (s.card + 1) ↔ ¬ Odd s.card := by
      simp only [Nat.odd_iff]
      omega
    simp only [hpar]
    by_cases h : Odd s.card <;> simp [h]

private theorem sign_eval_of_roots_empty {p : ℝ[X]} (hp : p ≠ 0) (hr : p.roots = 0) (x : ℝ) :
    SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  have hn : ∀ y, ¬ p.IsRoot y := by
    intro y hy
    have hm := (mem_roots hp).mpr hy
    simp only [hr, Multiset.notMem_zero] at hm
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hneg | hpos
  · have he : p.eval x < 0 := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
      (fun y hy => (hn y hy).elim) hneg.le
    rw [sign_neg he, sign_neg hneg]
  · have he : 0 < p.eval x := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (fun y hy => (hn y hy).elim) hpos.le
    rw [sign_pos he, sign_pos hpos]

private theorem even_natDegree_of_roots_empty {p : ℝ[X]} (hp : p ≠ 0) (hr : p.roots = 0) :
    Even p.natDegree := by
  have hn : ∀ y, ¬ p.IsRoot y := by
    intro y hy
    have hm := (mem_roots hp).mpr hy
    simp only [hr, Multiset.notMem_zero] at hm
  by_contra he
  have ho : Odd p.natDegree := Nat.not_even_iff_odd.mp he
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hneg | hpos
  · have h₁ : p.eval 0 < 0 := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
      (fun y hy => (hn y hy).elim) hneg.le
    have h₂ : Int.negOnePow p.natDegree * p.eval 0 < 0 :=
      negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos
        (fun y hy => (hn y hy).elim) hneg.le
    rw [Int.negOnePow_odd _ (by exact_mod_cast ho)] at h₂
    norm_num at h₂
    linarith
  · have h₁ : 0 < p.eval 0 := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (fun y hy => (hn y hy).elim) hpos.le
    have h₂ : 0 < Int.negOnePow p.natDegree * p.eval 0 :=
      zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
        (fun y hy => (hn y hy).elim) hpos.le
    rw [Int.negOnePow_odd _ (by exact_mod_cast ho)] at h₂
    norm_num at h₂
    linarith

private noncomputable def activeRoots (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset.filter (fun a => Odd (p.rootMultiplicity a))

private theorem sign_localCoeff_linear (a b : ℝ) :
    SignType.sign (localCoeff (X - C b) a) = if a < b then -1 else 1 := by
  by_cases he : a = b
  · subst b
    simp [localCoeff, sub_comp, trailingCoeff, natTrailingDegree_X]
  have hn : (X - C b : ℝ[X]).eval a ≠ 0 := by simpa using sub_ne_zero.mpr he
  rw [localCoeff_of_eval_ne_zero hn]
  simp only [eval_sub, eval_X, eval_C]
  rcases lt_or_gt_of_ne he with hlt | hgt
  · rw [ite_eq_left hlt, sign_neg (sub_neg.mpr hlt)]
  · rw [ite_eq_right hgt.not_gt, sign_pos (sub_pos.mpr hgt)]

private theorem sign_localCoeff_roots {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) :
    SignType.sign (localCoeff p a) = SignType.sign p.leadingCoeff *
      ∏ b ∈ activeRoots p, (if a < b then (-1 : SignType) else 1) := by
  classical
  obtain ⟨r, hfac, _, hr⟩ := exists_prod_multiset_X_sub_C_mul p
  have hrne : r ≠ 0 := by
    intro hz
    exact hp (by simpa [hz] using hfac.symm)
  have hrlead : r.leadingCoeff = p.leadingCoeff := by
    have hh := congrArg leadingCoeff hfac
    simpa only [leadingCoeff_mul, (monic_multisetProd_X_sub_C p.roots).leadingCoeff, one_mul]
      using hh
  have hran : r.eval a ≠ 0 := by
    intro hz
    have hm := (mem_roots hrne).mpr hz
    simp only [hr, Multiset.notMem_zero] at hm
  have hrlocal : SignType.sign (localCoeff r a) = SignType.sign p.leadingCoeff := by
    rw [localCoeff_of_eval_ne_zero hran, sign_eval_of_roots_empty hrne hr, hrlead]
  rw [prod_multiset_root_eq_finset_root] at hfac
  conv_lhs => rw [← hfac, localCoeff_mul, sign_mul, hrlocal]
  rw [mul_comm]
  congr 1
  rw [localCoeff_prod]
  change signHom (∏ b ∈ p.roots.toFinset, localCoeff ((X - C b) ^ p.rootMultiplicity b) a) = _
  rw [map_prod]
  simp only [signHom_apply, localCoeff_pow, sign_pow]
  rw [activeRoots, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro b _
  by_cases ho : Odd (p.rootMultiplicity b)
  · rw [ite_eq_left ho, SignType.pow_odd _ ho, sign_localCoeff_linear]
  · rw [ite_eq_right ho, SignType.pow_even _ (Nat.not_odd_iff_even.mp ho)
      (sign_ne_zero.mpr (localCoeff_ne_zero (X_sub_C_ne_zero b) a))]

private theorem odd_activeRoots_iff {p : ℝ[X]} (hp : p ≠ 0) :
    Odd (activeRoots p).card ↔ Odd p.natDegree := by
  classical
  obtain ⟨r, hfac, hdeg, hr⟩ := exists_prod_multiset_X_sub_C_mul p
  have hrne : r ≠ 0 := by
    intro hz
    exact hp (by simpa [hz] using hfac.symm)
  have hre := even_natDegree_of_roots_empty hrne hr
  have hc : (∑ a ∈ p.roots.toFinset, p.rootMultiplicity a) = p.roots.card := by
    simpa only [← count_roots] using Multiset.toFinset_sum_count_eq p.roots
  have hs : Odd p.roots.card ↔ Odd (activeRoots p).card := by
    rw [← hc]
    exact Finset.odd_sum_iff_odd_card_odd _
  apply hs.symm.trans
  rw [← hdeg, Nat.odd_add]
  simp [hre]

/-- Total sign change of a polynomial, expressed only using its degree and leading coefficient. -/
private theorem polyJumpSum_eq (p : ℝ[X]) :
    polyJumpSum p = if Odd p.natDegree then (SignType.sign p.leadingCoeff : ℚ) else 0 := by
  classical
  by_cases hp : p = 0
  · simp [hp, polyJumpSum]
  have hlocal (a : ℝ) : (SignType.sign (localCoeff p a) : ℚ) =
      (SignType.sign p.leadingCoeff : ℚ) * ∏ b ∈ activeRoots p, orderSign a b := by
    rw [sign_localCoeff_roots hp a, SignType.coe_mul]
    congr 1
    change SignType.castHom (∏ b ∈ activeRoots p, if a < b then (-1 : SignType) else 1) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro b _
    by_cases hab : a < b <;> simp [orderSign, hab]
  simp only [polyJumpSum, polyJump, hlocal]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  change (SignType.sign p.leadingCoeff : ℚ) * orderSignSum (activeRoots p) = _
  rw [orderSignSum_eq]
  simp only [odd_activeRoots_iff hp]
  split_ifs <;> simp

/-- The sum of the indices of $q/p$ and $p/q$ is zero if $pq$ has even degree and is the sign
of the leading coefficient of $pq$ otherwise (with the zero polynomial of natural degree zero).

Sources: Astrio Labs, `forall-lean-eval`, `proofs/rcf_quantifier_elimination/Submission.lean`,
revision `7650b121f37adc88b413f9fdffb52d951f13dff9` (Apache 2.0). -/
public theorem cauchyIndex_add_swap (p q : ℝ[X]) :
    cauchyIndex p q + cauchyIndex q p =
      if Odd (p * q).natDegree then (SignType.sign (p * q).leadingCoeff : ℚ) else 0 :=
  (cauchyIndex_reciprocal p q).trans (polyJumpSum_eq _)

/-- The index of $p'q/p$ is the sum of the signs of $q$ at the distinct real roots of $p$.
For the zero polynomial the root list is empty and both sides are zero.

Sources: Astrio Labs, `forall-lean-eval`, `proofs/rcf_quantifier_elimination/Submission.lean`,
revision `7650b121f37adc88b413f9fdffb52d951f13dff9` (Apache 2.0). -/
public theorem cauchyIndex_derivative_mul (p q : ℝ[X]) :
    cauchyIndex p (p.derivative * q) = ∑ x ∈ p.roots.toFinset, (SignType.sign (q.eval x) : ℚ) := by
  classical
  by_cases hp : p = 0
  · simp [hp, cauchyIndex]
  apply Finset.sum_congr rfl
  intro a ha
  exact localIndex_derivative_mul hp q ((mem_roots hp).mp (Multiset.mem_toFinset.mp ha))

end RealPolynomialIndex
