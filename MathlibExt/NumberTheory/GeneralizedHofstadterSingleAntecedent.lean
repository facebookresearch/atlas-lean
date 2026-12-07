/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventuallyLtOfRootPowLt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion
import all MathlibExt.NumberTheory.GeneralizedHofstadterOrder
import all MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventuallyLtOfRootPowLt

/-!
# Unique preimages of the generalised Hofstadter functions

The zero fibre is a singleton. The other fibres are intervals between successive image lengths;
each has one or two elements. Summing their lengths gives the number of singleton fibres, and the
existing limit for iterates gives the limiting proportion.

## References

* Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized Hofstadter
  Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
  Proposition 6.5 (pp. 17–18).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Letouzey/letouzey3.pdf
-/

open Filter Topology

namespace MetaMathlibExt

open Classical in
/-- **Values with exactly one preimage under a Hofstadter function.** Let $k \ge 1$, let
$\alpha > 0$ satisfy $\alpha^k + \alpha - 1 = 0$ and let $\beta > 0$ satisfy
$\beta^k - \beta^{k-1} - 1 = 0$. Write $f^j$ for the $j$-fold iterate of a function $f$ and let
$F_k$ be the generalized Hofstadter function. Let $\tau_k$ be the substitution on letters with
$\tau_k(k) = k\,1$ and $\tau_k(i) = i + 1$ for $1 \le i < k$, let $x_k$ be the infinite word fixed
by $\tau_k$ that is the limit of the words $\tau_k^m(k)$, write $x_k[0:n)$ for its prefix of
length $n$ and let $L_k(n) = |\tau_k(x_k[0:n))|$. Let $U_k(n)$ be the number of $j$ with
$0 \le j < n$ for which exactly one natural number $m$ satisfies $F_k(m) = j$. Then for every
$n \ge 1$, $U_k(n) = 2n - 1 - L_k(n - 1)$ and $U_k(n) = n - F_k^{k-1}(n - 1)$. Moreover
$U_k(n)/n \to 1 - \alpha^{k-1}$ as $n \to \infty$, and $1 - \alpha^{k-1} = 2 - \beta$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Proposition 18 (`jis-2026-26.3.3-prop-18`). -/
public theorem hofstadter_single_antecedent_count {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : 0 < α ∧ α ^ k + α - 1 = 0) (hβ : 0 < β ∧ β ^ k - β ^ (k - 1) - 1 = 0) :
    (∀ n, 0 < n →
      ((Finset.range n).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card =
          2 * n - 1 - hofL k (n - 1) ∧
        ((Finset.range n).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card =
          n - (hofstadterF k)^[k - 1] (n - 1)) ∧
      Tendsto (fun n : ℕ =>
          (((Finset.range n).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card : ℝ) /
            n) atTop (𝓝 (1 - α ^ (k - 1))) ∧
      1 - α ^ (k - 1) = 2 - β := by
  classical
  let U (n : ℕ) := ((Finset.range n).filter fun j =>
    Nat.card {m // hofstadterF k m = j} = 1).card
  have hzero : Nat.card {m // hofstadterF k m = 0} = 1 := by
    have hset : {m : ℕ | hofstadterF k m = 0} = {0} := by
      ext m
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        by_contra! hm
        have hp := (hofstadterF_iterate_basic (j := 1) le_rfl hk).2.2.1 m (by omega)
        rw [Function.iterate_one] at hp
        omega
      · rintro rfl
        exact hofstadterF_zero k
    change Nat.card ↥({m : ℕ | hofstadterF k m = 0} : Set ℕ) = 1
    rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hfibre (m : ℕ) : Nat.card {j // hofstadterF k j = m + 1} =
      hofL k (m + 1) - hofL k m := by
    have h := (hofstadterF_iterate_preimage_eq_Ioc hk 1).1 (m + 1) (by omega)
    simp only [Function.iterate_one, Nat.add_sub_cancel] at h
    change Nat.card ↥(hofstadterF k ⁻¹' ({m + 1} : Set ℕ)) = _
    rw [h, Nat.card_coe_set_eq, Set.ncard_Ioc, Nat.card_Ioc]
  have hLstep (m : ℕ) : hofL k (m + 1) = hofL k m + 1 ∨ hofL k (m + 1) = hofL k m + 2 := by
    rw [(hofL_eq_add_hofCount hk (m + 1)).2, (hofL_eq_add_hofCount hk m).2]
    by_cases h : k - 1 = 0
    · right
      simp only [h, Function.iterate_zero_apply]
      omega
    · have step := (hofstadterF_iterate_basic (j := k - 1) (by omega) hk).2.2.2.2.2.1 m
      rcases step with he | he
      · left; omega
      · right; omega
  have hUstep (m : ℕ) : U (m + 1) = U m +
      (if Nat.card {j // hofstadterF k j = m} = 1 then 1 else 0) := by
    simp only [U, Finset.card_filter, Finset.sum_range_succ]
  -- A new fibre contributes one to this count precisely when its interval has length one.
  have hbalance (m : ℕ) : U (m + 1) + hofL k m = 2 * m + 1 := by
    induction m with
    | zero =>
      have hU₀ : U 0 = 0 := by simp [U]
      have hL₀ : hofL k 0 = 0 := by simp [hofL, hofPrefix, hofTauList]
      rw [hUstep 0, hzero, hU₀, hL₀] <;> simp
    | succ m ih =>
      change U ((m + 1) + 1) + hofL k (m + 1) = 2 * (m + 1) + 1
      rw [hUstep (m + 1), hfibre]
      rcases hLstep m with hs | hs
      · rw [hs, if_pos (by omega : hofL k m + 1 - hofL k m = 1)]
        omega
      · rw [hs, if_neg (by omega : hofL k m + 2 - hofL k m ≠ 1)]
        omega
  have hcount (n : ℕ) (hn : 0 < n) : U n = 2 * n - 1 - hofL k (n - 1) ∧
      U n = n - (hofstadterF k)^[k - 1] (n - 1) := by
    have hb := hbalance (n - 1)
    rw [Nat.sub_add_cancel hn] at hb
    have hl := (hofL_eq_add_hofCount hk (n - 1)).2
    constructor <;> omega
  change (∀ n : ℕ, 0 < n → U n = 2 * n - 1 - hofL k (n - 1) ∧
      U n = n - (hofstadterF k)^[k - 1] (n - 1)) ∧
    Tendsto (fun n : ℕ => (U n : ℝ) / n) atTop (𝓝 (1 - α ^ (k - 1))) ∧
    1 - α ^ (k - 1) = 2 - β
  refine ⟨hcount, ?_, ?_⟩
  · have hratio : Tendsto (fun m : ℕ => (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have htail := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub htail
      rw [sub_zero] at h
      refine h.congr fun m => ?_
      change 1 - 1 / ((m + 1 : ℕ) : ℝ) = (m : ℝ) / ((m + 1 : ℕ) : ℝ)
      have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hm] <;> ring
    apply (tendsto_add_atTop_iff_nat 1).mp
    have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
      ((iterate_limit hk hα (k - 1)).mul hratio)
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hle : (hofstadterF k)^[k - 1] m ≤ m + 1 := by
      have hb := hbalance m
      have hl := (hofL_eq_add_hofCount hk m).2
      omega
    have hU := (hcount (m + 1) (Nat.succ_pos m)).2
    rw [Nat.add_sub_cancel] at hU
    change 1 - (((hofstadterF k)^[k - 1] m : ℝ) / m) *
      ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) = (U (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ)
    rw [hU, Nat.cast_sub hle]
    have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans_le hm).ne'
    have hm₁ : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hm₀, hm₁] <;> ring
  · have hinv := hofstadter_root_inv hk hα.1 hα.2 hβ.1 hβ.2
    have hpow : α ^ (k - 1) * α = α ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have he : α ^ (k - 1) = β - 1 := by
      apply mul_right_cancel₀ hα.1.ne'
      rw [hpow, hinv, sub_mul, inv_mul_cancel₀ hα.1.ne', one_mul]
      linarith only [hα.2]
    linarith only [he]

end MetaMathlibExt
