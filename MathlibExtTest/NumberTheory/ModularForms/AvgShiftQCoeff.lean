/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.AvgShiftQCoeff
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

open UpperHalfPlane

/-- For `p > 0`, the average of the translates of a constant function is that constant. -/
example {p : ℕ} (hp : 0 < p) (c : ℂ) (τ : ℍ) : ModularForm.avgFun p (fun _ => c) τ = c := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp [ModularForm.avgFun, hp']

/-- For `p > 0`, one averaging step on a function with a `q`-expansion. -/
example {p : ℕ} (hp : 0 < p) {F : ℍ → ℂ} {a : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun n => a n * Function.Periodic.qParam 1 τ ^ n) (F τ)) (τ : ℍ) :
    HasSum (fun n => (if ¬ p ∣ n then a n else 0) * Function.Periodic.qParam 1 τ ^ n)
      ((F - ModularForm.avgFun p F) τ) :=
  ModularForm.hasSum_sub_avgFun hp hF τ

/-- The `q`-expansion of `f ∈ S_k(Γ₀(N))`, `N > 0`, after removing the averages for the members
of a list `l` of positive integers. -/
example {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) (l : List ℕ)
    (hl : ∀ p ∈ l, 0 < p) (τ : ℍ) :
    HasSum (fun n : ℕ => (if ∀ p ∈ l, ¬ p ∣ n then ModularFormClass.qCoeff f n else 0) *
        Function.Periodic.qParam 1 τ ^ n)
      (l.foldr (fun p F => F - ModularForm.avgFun p F) (⇑f) τ) :=
  ModularForm.hasSum_foldr_sub_avgFun f (CongruenceSubgroup.one_mem_strictPeriods_Gamma0 N) l hl τ

/-- For `N > 0`, a cusp form on `Γ₀(N)` whose coefficients vanish at every index prime to `N` is
killed by removing the averages over the prime factors of `N`. -/
example {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) k)
    (hf : ∀ n : ℕ, n.Coprime N → ModularFormClass.qCoeff f n = 0) :
    N.primeFactors.toList.foldr (fun p F => F - ModularForm.avgFun p F) (⇑f) = 0 :=
  CuspForm.foldr_sub_avgFun_eq_zero f hf
