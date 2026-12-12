/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reductions for the Roth number

Two reductions for `rothNumberNat`, the largest size of a subset of `{0, …, n-1}` with no
nontrivial three-term arithmetic progression.

* A quantitative lower bound on the number of ordered three-term progressions in every nonempty
  subset of an interval gives a stretched-exponential upper bound on the Roth number.
* Such a stretched-exponential bound gives an inverse logarithmic power bound for every exponent.

The progression count that starts the chain is not proved here: it is the quantitative core of
the Kelley–Meka argument and stays a hypothesis of the first reduction.
-/

namespace AdditiveCombinatorics

open Filter Finset
open scoped Topology

private theorem tendsto_log_rpow_mul_stretched_exp {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (s : ℝ) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ s *
      Real.exp (-c * Real.log (n : ℝ) ^ b)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => (Real.log (n : ℝ) ^ b) ^ (s / b) *
      Real.exp (-c * Real.log (n : ℝ) ^ b)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / b) c hc).comp
      ((tendsto_rpow_atTop hb).comp hlog)
  apply h.congr'
  filter_upwards [hlog.eventually_ge_atTop 0] with n hn
  have hb' : b * (s / b) = s := by field_simp
  simp only [← Real.rpow_mul hn, hb']

private theorem eventual_log_power_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hexp : ∀ᶠ n : ℕ in atTop,
      (rothNumberNat n : ℝ) ≤ n * Real.exp (-c * Real.log (n : ℝ) ^ b)) (s : ℝ) :
    ∀ᶠ n : ℕ in atTop, (rothNumberNat n : ℝ) ≤ n / Real.log (n : ℝ) ^ s := by
  have h := (tendsto_log_rpow_mul_stretched_exp hb hc s).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hexp, h, eventually_ge_atTop (2 : ℕ)] with n he hn htwo
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hp : 0 < Real.log (n : ℝ) ^ s := Real.rpow_pos_of_pos (Real.log_pos hn1) _
  apply (le_div_iff₀ hp).2
  calc
    _ ≤ ((n : ℝ) * Real.exp (-c * Real.log (n : ℝ) ^ b)) * Real.log (n : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right he hp.le
    _ = (n : ℝ) * (Real.log (n : ℝ) ^ s * Real.exp (-c * Real.log (n : ℝ) ^ b)) := by ring
    _ ≤ n := by
      have hle : Real.log (n : ℝ) ^ s * Real.exp (-c * Real.log (n : ℝ) ^ b) ≤ 1 := hn.le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n)

/-- **Logarithmic bounds from a stretched-exponential Roth bound.** Let $r_3(n)$ be the largest
size of a subset of $\{0,\ldots,n-1\}$ containing no nontrivial three-term arithmetic progression.
Suppose $b,c>0$ and $r_3(n)\le n\exp(-c(\log n)^b)$ for all sufficiently large natural numbers $n$.
For each $s>0$ there is a constant $K$ such that $r_3(n)\le Kn/(\log n)^s$ for every $n\ge2$.

The bounded range below the asymptotic cutoff uses $r_3(n)\le n$. This is the analytical deduction
from the form of the bound in Kelley and Meka, *Strong bounds for 3-progressions*, FOCS 2023,
[arXiv:2302.05537](https://arxiv.org/abs/2302.05537). -/
public theorem rothNumberNat_le_const_mul_div_log_rpow_of_stretched_exp {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c)
    (hexp : ∀ᶠ n : ℕ in atTop,
      (rothNumberNat n : ℝ) ≤ n * Real.exp (-c * Real.log (n : ℝ) ^ b))
    {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → (rothNumberNat n : ℝ) ≤ K * n / Real.log (n : ℝ) ^ s := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (eventual_log_power_bound hb hc hexp s)
  let K : ℝ := max 1 (Real.log (m : ℝ) ^ s)
  refine ⟨K, ?_⟩
  intro n hn
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hp : 0 < Real.log (n : ℝ) ^ s := Real.rpow_pos_of_pos hlog _
  have hone : 1 ≤ K := le_max_left _ _
  by_cases hmn : m ≤ n
  · refine (hm n hmn).trans ((div_le_div_iff_of_pos_right hp).2 ?_)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hone (Nat.cast_nonneg (α := ℝ) n)
  · have hlog_le : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hmn)))
    have hpK : Real.log (n : ℝ) ^ s ≤ K :=
      (Real.rpow_le_rpow hlog.le hlog_le hs.le).trans (le_max_right _ _)
    have hr : (rothNumberNat n : ℝ) ≤ n := by exact_mod_cast rothNumberNat_le n
    apply (le_div_iff₀ hp).2
    calc
      _ ≤ (n : ℝ) * Real.log (n : ℝ) ^ s := mul_le_mul_of_nonneg_right hr hp.le
      _ ≤ (n : ℝ) * K := mul_le_mul_of_nonneg_left hpK (Nat.cast_nonneg n)
      _ = _ := mul_comm _ _

private theorem card_le_stretched_of_progression_count {M a K : ℝ}
    (hM : 1 ≤ M) (ha : 0 < a) (haM : a ≤ M) (hK : 0 < K)
    (hlarge : 2 ≤ Real.log M ^ ((12 : ℝ)⁻¹) / K ^ ((12 : ℝ)⁻¹))
    (hcount : M ^ 2 * Real.exp (-K * (1 + Real.log (M / a)) ^ (12 : ℕ)) ≤ a) :
    a ≤ M * Real.exp (-(Real.log M ^ ((12 : ℝ)⁻¹) / K ^ ((12 : ℝ)⁻¹) / 2)) := by
  let L := 1 + Real.log (M / a)
  let b : ℝ := (12 : ℝ)⁻¹
  let Q := Real.log M ^ b / K ^ b
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hL : 0 ≤ L := by
    have : 1 ≤ M / a := (le_div_iff₀ ha).2 (by simpa using haM)
    dsimp [L]
    linarith only [Real.log_nonneg this]
  have hnum : M * Real.exp (-K * L ^ (12 : ℕ)) ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_left hM0).1
    calc
      _ = M ^ 2 * Real.exp (-K * L ^ (12 : ℕ)) := by ring
      _ ≤ a := hcount
      _ ≤ M * 1 := by simpa only [mul_one] using haM
  have hlog : Real.log M ≤ K * L ^ (12 : ℕ) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hnum
    apply (Real.log_le_iff_le_exp hM0).2
    simpa only [one_mul] using (div_le_iff₀ (Real.exp_pos _)).1 hnum
  have hr := Real.rpow_le_rpow (Real.log_nonneg hM) hlog (show 0 ≤ b by positivity)
  rw [Real.mul_rpow hK.le (pow_nonneg hL _), ← Real.rpow_natCast L 12,
    ← Real.rpow_mul hL, show (↑(12 : ℕ) : ℝ) * b = 1 by norm_num [b], Real.rpow_one] at hr
  have hQ : Q ≤ L := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hK _)).2
    simpa only [mul_comm] using hr
  have hhalf : Q / 2 ≤ Real.log (M / a) := by
    change 2 ≤ Q at hlarge
    dsimp [L] at hQ
    linarith only [hQ, hlarge]
  have h := (Real.le_log_iff_exp_le (div_pos hM0 ha)).1 hhalf
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).2
  simpa only [mul_comm] using (le_div_iff₀ ha).1 h

/-- On a progression-free integer set all solutions to $x+z=2y$ are diagonal. -/
private theorem card_progression_triples_eq_card (A : Finset ℕ) (hA : ThreeAPFree (A : Set ℕ)) :
    ((A ×ˢ (A ×ˢ A)).filter (fun p => p.1 + p.2.2 = p.2.1 + p.2.1)).card = A.card := by
  classical
  let diag : ℕ ↪ ℕ × (ℕ × ℕ) := ⟨fun x => (x, x, x), fun _ _ h => congrArg Prod.fst h⟩
  have he : (A ×ˢ (A ×ˢ A)).filter (fun p => p.1 + p.2.2 = p.2.1 + p.2.1) = A.map diag := by
    ext p
    rcases p with ⟨x, y, z⟩
    simp only [mem_filter, mem_product, Finset.mem_map]
    constructor
    · rintro ⟨⟨hx, hy, hz⟩, hsum⟩
      have hxy := hA hx hy hz hsum
      have hxz : x = z := add_left_cancel (by simpa only [hxy] using hsum.symm)
      exact ⟨x, hx, Prod.ext rfl (Prod.ext hxy hxz)⟩
    · rintro ⟨a, ha, heq⟩
      change (a, a, a) = (x, y, z) at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨⟨ha, ha, ha⟩, rfl⟩
  rw [he, card_map]

/-- **A Roth number bound from a progression-count lower bound.** Suppose there is a real
$K>0$ such that for all sufficiently large $n$, every nonempty $A\subseteq\{0,\ldots,n-1\}$
contains at least $n^2\exp(-K(1+\log(n/|A|))^{12})$ ordered triples $(x,y,z)$ with $x+z=2y$,
including the diagonal triples. Then for some $c>0$ and all sufficiently large $n$ the largest
progression-free subset has size at most $n\exp(-c(\log n)^{1/12})$.

This is the deduction of Theorem 1 from Theorem 21 of T. F. Bloom and O. Sisask,
*The Kelley–Meka bounds for sets free of three-term arithmetic progressions*,
[arXiv:2302.07211v3](https://arxiv.org/abs/2302.07211v3), §5.1, using the interval translated
by $-1$. The quantitative lower bound on the number of triples is a hypothesis, not a conclusion. -/
public theorem rothNumberNat_le_stretched_of_progression_count {K : ℝ} (hK : 0 < K)
    (hcount : ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ range n → A.Nonempty →
      (n : ℝ) ^ 2 * Real.exp (-K * (1 + Real.log ((n : ℝ) / A.card)) ^ (12 : ℕ)) ≤
        (((A ×ˢ (A ×ˢ A)).filter (fun p => p.1 + p.2.2 = p.2.1 + p.2.1)).card : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (rothNumberNat n : ℝ) ≤ n * Real.exp (-c * Real.log (n : ℝ) ^ ((12 : ℝ)⁻¹)) := by
  let b : ℝ := (12 : ℝ)⁻¹
  have hb : 0 < b := by positivity
  let c : ℝ := (2 * K ^ b)⁻¹
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  have hKb : 0 < K ^ b := Real.rpow_pos_of_pos hK _
  have hpow : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hcount, eventually_ge_atTop (2 : ℕ),
      hpow.eventually_ge_atTop (2 * K ^ b)] with n hcount hn hlarge
  obtain ⟨A, hA, hcard, hfree⟩ := rothNumberNat_spec n
  rw [← hcard]
  by_cases hne : A.Nonempty
  · have hA0 : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 hne
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hAn : (A.card : ℝ) ≤ n := by exact_mod_cast (card_le_card hA).trans_eq (card_range n)
    have hlarge' : 2 ≤ Real.log (n : ℝ) ^ b / K ^ b := (le_div_iff₀ hKb).2 hlarge
    have ht := hcount A hA hne
    rw [card_progression_triples_eq_card A hfree] at ht
    have h := card_le_stretched_of_progression_count hn1 hA0 hAn hK hlarge' ht
    change _ ≤ (n : ℝ) * Real.exp (-c * Real.log (n : ℝ) ^ b)
    convert h using 3
    dsimp [c, b]
    have hKn : K ^ ((12 : ℝ)⁻¹) ≠ 0 := hKb.ne'
    field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [card_empty, Nat.cast_zero]
    positivity

end AdditiveCombinatorics
