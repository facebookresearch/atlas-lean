/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupGrowthGenerators
public import MathlibExt.GroupTheory.GrowthComparison
public import MathlibExt.GroupTheory.GeneratorsGrowthRate
import Mathlib.Analysis.Subadditive
import Mathlib.Tactic

/-!
# The exponential growth rate of a finite generating family

For a finite generating family `P` of a group, with growth function `β(n) = P.growth n`, the
roots `β(n) ^ (1 / n)` converge to the growth rate `growthRate P`, which is also their infimum
over `n ≥ 1`; and the growth rate exceeds `1` exactly when `β` has the growth type of the
exponential function (`growthRate_tendsto_inf_and_exponential_iff`).

## Proof

The growth function is submultiplicative, `β(m + n) ≤ β(m) β(n)`, since a word of length at most
`m + n` splits into a word of length at most `m` followed by one of length at most `n`. So
`log β` is subadditive, and Fekete's lemma (`Subadditive.tendsto_lim`) gives the limit of
`log β(n) / n` and identifies it with the infimum. For the growth type, `ρ ^ n ≤ β(n) ≤ β(1) ^ n`
gives both comparisons with the exponential function when `ρ > 1`; when `ρ = 1`, `log β(n) / n`
tends to `0`, which no quasi-domination of the exponential function allows.

## References

* C. Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022,
  version of July 29, 2022, Proposition 5.1.3(1) (submultiplicativity) and Proposition 5.4.1
  (the exponential growth rate), pp. 127 and 147–148.
  <https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ExponentialGrowthRateWanted

open MathlibExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted
open scoped NNReal

/-- The growth function `n ↦ P.growth n` of a finite generating family, as a monotone map. -/
noncomputable def growthOrderHom {G : Type*} [Group G] {k : ℕ}
    (P : Group.Generators G (Fin k)) : ℕ →o ℕ where
  toFun := P.growth
  monotone' := by
    intro m n hmn
    have := P.finite_wordLength_le n
    exact Nat.card_le_card_of_injective
      (fun g : {g : G // P.wordLength g ≤ m} =>
        (⟨g.1, g.2.trans hmn⟩ : {g : G // P.wordLength g ≤ n}))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))

/-- The exponential function `r ↦ exp r`, as a generalized growth function. -/
noncomputable def exponentialGrowth : GrowthComparison.GrowthFunction :=
  ⟨⟨fun r => ⟨Real.exp (r : ℝ), (Real.exp_pos _).le⟩,
    fun _ _ h => Real.exp_le_exp.mpr h⟩⟩

variable {G ι : Type*} [Group G] [Finite ι]

-- The growth function is submultiplicative: split a word of length at most `m + n` after its
-- first `m` letters.
private theorem growth_add_le (P : Group.Generators G ι) (m n : ℕ) :
    P.growth (m + n) ≤ P.growth m * P.growth n := by
  have := P.finite_wordLength_le m
  have := P.finite_wordLength_le n
  have hw (g : {g : G // P.wordLength g ≤ m + n}) :
      ∃ l : List (ι × Bool), l.length ≤ m + n ∧ P.wordProd l = g.1 :=
    (P.wordLength_le_iff g.1).1 g.2
  choose l hl hlg using hw
  let a : {g : G // P.wordLength g ≤ m + n} → G := fun g => P.wordProd ((l g).take m)
  have ha (g) : P.wordLength (a g) ≤ m :=
    (P.wordLength_le_iff _).2 ⟨_, by rw [List.length_take]; exact min_le_left _ _, rfl⟩
  have hb (g) : P.wordLength ((a g)⁻¹ * g.1) ≤ n := by
    have h : (a g)⁻¹ * g.1 = P.wordProd ((l g).drop m) := by
      rw [inv_mul_eq_iff_eq_mul, ← hlg g]
      conv_lhs => rw [← List.take_append_drop m (l g)]
      rw [P.wordProd_append]
    rw [h]
    refine (P.wordLength_le_iff _).2 ⟨_, ?_, rfl⟩
    have := hl g
    rw [List.length_drop]
    omega
  have hinj : Function.Injective (fun g : {g : G // P.wordLength g ≤ m + n} =>
      ((⟨a g, ha g⟩ : {g : G // P.wordLength g ≤ m}),
        (⟨(a g)⁻¹ * g.1, hb g⟩ : {g : G // P.wordLength g ≤ n}))) := by
    intro x y hxy
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    rw [h1] at h2
    exact Subtype.ext (mul_left_cancel h2)
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod] at this
  exact this

-- The ball of every radius contains the identity.
private theorem one_le_growth (P : Group.Generators G ι) (n : ℕ) : 1 ≤ P.growth n :=
  P.growth_pos_of_finite P.finite_wordLength_le n

-- Iterated submultiplicativity: `β(n) ≤ β(1) ^ n`.
private theorem growth_le_pow (P : Group.Generators G ι) (n : ℕ) :
    P.growth n ≤ P.growth 1 ^ n := by
  induction n with
  | zero => rw [P.growth_zero, pow_zero]
  | succ n ih =>
    calc P.growth (n + 1) ≤ P.growth n * P.growth 1 := growth_add_le P n 1
      _ ≤ P.growth 1 ^ n * P.growth 1 := Nat.mul_le_mul_right _ ih
      _ = P.growth 1 ^ (n + 1) := (pow_succ _ _).symm

/-- **Growth rate and exponential growth type.** Let `G` be a group with a finite generating
family `P` indexed by `Fin k`, and let `β(n) = P.growth n` count its closed word ball of
natural radius `n`. The real root sequence `β(n) ^ (1 / n)` converges along natural numbers
to `ρ = growthRate P`, and `ρ` is its infimum over `n ≥ 1`. The exponent uses real division
(so its value at `n = 0` is zero); radius zero is excluded from the infimum.

Moreover, `1 < ρ` if and only if the growth function extended to nonnegative real radii by
`r ↦ β(⌈r⌉₊)` is quasi-equivalent to `r ↦ exp r`. A finite generating family already makes
`G` finitely generated; no nonemptiness of the family or infinitude of `G` is required.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg, summer semester 2022,
version of July 29, 2022, Proposition 5.4.1(1–2) and Proposition 5.1.3(1),
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
theorem growthRate_tendsto_inf_and_exponential_iff
    (G : Type*) [Group G] (k : ℕ) (P : Group.Generators G (Fin k)) :
    Filter.Tendsto (fun n : ℕ => (P.growth n : ℝ) ^ ((1 : ℝ) / n))
      Filter.atTop (nhds (growthRate P)) ∧
    growthRate P =
      (⨅ n : {n : ℕ // 1 ≤ n}, (P.growth n.1 : ℝ) ^ ((1 : ℝ) / n.1)) ∧
    (1 < growthRate P ↔
      GrowthComparison.QuasiEquivalent
        (GrowthComparison.ofNatCeil (growthOrderHom P)) exponentialGrowth) := by
  have hβ1 (n : ℕ) : (1 : ℝ) ≤ P.growth n := by exact_mod_cast one_le_growth P n
  have hβpos (n : ℕ) : (0 : ℝ) < P.growth n := one_pos.trans_le (hβ1 n)
  -- Fekete's lemma for the subadditive sequence `log β(n)`
  let u : ℕ → ℝ := fun n => Real.log (P.growth n)
  have hsub : Subadditive u := fun m n => by
    change Real.log (P.growth (m + n)) ≤ Real.log (P.growth m) + Real.log (P.growth n)
    rw [← Real.log_mul (hβpos m).ne' (hβpos n).ne']
    exact Real.log_le_log (hβpos _) (by exact_mod_cast growth_add_le P m n)
  have hbdd : BddBelow (Set.range fun n => u n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (Real.log_nonneg (hβ1 n)) n.cast_nonneg⟩
  have htend := hsub.tendsto_lim hbdd
  have hroot (n : ℕ) : (P.growth n : ℝ) ^ ((1 : ℝ) / n) = Real.exp (u n / n) := by
    rw [Real.rpow_def_of_pos (hβpos n), mul_one_div]
  have hρ : growthRate P = Real.exp hsub.lim := by
    have hlim : Filter.Tendsto (fun n : ℕ => (P.growth n : ℝ) ^ ((1 : ℝ) / n)) Filter.atTop
        (nhds (Real.exp hsub.lim)) := by
      simp_rw [hroot]
      exact (Real.continuous_exp.tendsto _).comp htend
    exact hlim.limsup_eq
  have htend' : Filter.Tendsto (fun n : ℕ => (P.growth n : ℝ) ^ ((1 : ℝ) / n)) Filter.atTop
      (nhds (growthRate P)) := by
    rw [hρ]
    simp_rw [hroot]
    exact (Real.continuous_exp.tendsto _).comp htend
  have hle (n : ℕ) (hn : n ≠ 0) : growthRate P ≤ (P.growth n : ℝ) ^ ((1 : ℝ) / n) := by
    rw [hρ, hroot]
    exact Real.exp_le_exp.2 (hsub.lim_le_div hbdd hn)
  -- the limit is the infimum
  have hinf : growthRate P =
      ⨅ n : {n : ℕ // 1 ≤ n}, (P.growth n.1 : ℝ) ^ ((1 : ℝ) / n.1) := by
    have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
    have hbdd' : BddBelow (Set.range fun n : {n : ℕ // 1 ≤ n} =>
        (P.growth n.1 : ℝ) ^ ((1 : ℝ) / n.1)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
    refine le_antisymm (le_ciInf fun n => hle n.1 (by have := n.2; omega)) ?_
    exact ge_of_tendsto htend'
      (Filter.eventually_atTop.2 ⟨1, fun n hn => ciInf_le hbdd' ⟨n, hn⟩⟩)
  refine ⟨htend', hinf, ?_⟩
  have hF (r : ℝ≥0) : ((GrowthComparison.ofNatCeil (growthOrderHom P) r : ℝ≥0) : ℝ) =
      P.growth ⌈(r : ℝ)⌉₊ := NNReal.coe_natCast _
  have hE (r : ℝ≥0) : ((exponentialGrowth r : ℝ≥0) : ℝ) = Real.exp r := rfl
  constructor
  · intro hρ1
    have hρ0 : 0 < growthRate P := one_pos.trans hρ1
    have hlow (n : ℕ) : growthRate P ^ n ≤ P.growth n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [pow_zero, P.growth_zero, Nat.cast_one]
      · have h := pow_le_pow_left₀ hρ0.le (hle n hn.ne') n
        rwa [one_div, Real.rpow_inv_natCast_pow (hβpos n).le hn.ne'] at h
    refine ⟨?_, ?_⟩
    · -- `β(⌈r⌉) ≤ a ^ ⌈r⌉ ≤ exp (a r + a)` with `a = β(1)`
      set a : ℝ := ((P.growth 1 : ℕ) : ℝ) with ha
      have ha1 : 1 ≤ a := hβ1 1
      have ha0 : 0 < a := one_pos.trans_le ha1
      refine ⟨⟨a, ha0.le⟩, ⟨a, ha0.le⟩, ha0, ha0, fun r => ?_⟩
      rw [← NNReal.coe_le_coe]
      change (P.growth ⌈(r : ℝ)⌉₊ : ℝ) ≤ a * Real.exp (a * r + a) + a
      have hr0 : (0 : ℝ) ≤ r := r.2
      have hceil : (⌈(r : ℝ)⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
      have hla : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith)
      have hl0 : 0 ≤ Real.log a := Real.log_nonneg ha1
      have h1 := mul_le_mul_of_nonneg_right hceil hl0
      have h2 := mul_le_mul_of_nonneg_left hla (by linarith : (0 : ℝ) ≤ r + 1)
      have h3 := le_mul_of_one_le_left (Real.exp_pos (a * r + a)).le ha1
      calc (P.growth ⌈(r : ℝ)⌉₊ : ℝ) ≤ a ^ ⌈(r : ℝ)⌉₊ := by
            rw [ha]; exact_mod_cast growth_le_pow P _
        _ = Real.exp (⌈(r : ℝ)⌉₊ * Real.log a) := by rw [Real.exp_nat_mul, Real.exp_log ha0]
        _ ≤ Real.exp (a * r + a) := Real.exp_le_exp.2 (by nlinarith)
        _ ≤ a * Real.exp (a * r + a) + a := by linarith
    · -- `exp r ≤ ρ ^ ⌈c r + 1⌉ ≤ β(⌈c r + 1⌉)` with `c = 1 / log ρ + 1`
      have ht0 : 0 < Real.log (growthRate P) := Real.log_pos hρ1
      have hc0 : 0 < 1 / Real.log (growthRate P) + 1 := by positivity
      refine ⟨⟨_, hc0.le⟩, 1, hc0, one_pos, fun r => ?_⟩
      rw [← NNReal.coe_le_coe]
      change Real.exp r ≤ (1 / Real.log (growthRate P) + 1) *
        (P.growth ⌈(1 / Real.log (growthRate P) + 1) * r + 1⌉₊ : ℝ) + 1
      set t := Real.log (growthRate P) with ht
      set c : ℝ := 1 / t + 1 with hc
      set x : ℝ := c * r + 1 with hx
      have hr0 : (0 : ℝ) ≤ r := r.2
      have hc1 : 1 ≤ c := by rw [hc]; linarith [one_div_pos.2 ht0]
      have htc : 1 ≤ t * c := by rw [hc, mul_add, mul_one_div_cancel ht0.ne']; linarith
      have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil x) ht0.le
      have h2 : t * x = t * c * r + t := by rw [hx]; ring
      have h3 := le_mul_of_one_le_left hr0 htc
      calc Real.exp r ≤ Real.exp (t * ⌈x⌉₊) := Real.exp_le_exp.2 (by linarith)
        _ = growthRate P ^ ⌈x⌉₊ := by rw [mul_comm, Real.exp_nat_mul, ht, Real.exp_log hρ0]
        _ ≤ P.growth ⌈x⌉₊ := hlow _
        _ ≤ c * P.growth ⌈x⌉₊ + 1 := by nlinarith [hβ1 ⌈x⌉₊]
  · -- if `ρ ≤ 1` then `ρ = 1`, so `log β(m) / m → 0`, against `exp N ≤ c β(⌈c N + b⌉) + b`
    rintro ⟨-, c, b, hc, hb, hbound⟩
    by_contra hρ1
    push Not at hρ1
    have hge1 : 1 ≤ growthRate P := ge_of_tendsto htend'
      (Filter.Eventually.of_forall fun n => Real.one_le_rpow (hβ1 n) (by positivity))
    have hL : hsub.lim = 0 :=
      Real.exp_eq_one_iff _ |>.1 (by rw [← hρ]; exact le_antisymm hρ1 hge1)
    rw [hL] at htend
    have hC : (0 : ℝ) < c := by exact_mod_cast hc
    have hB : (0 : ℝ) < b := by exact_mod_cast hb
    set C : ℝ := ((c : ℝ≥0) : ℝ) with hCdef
    set B : ℝ := ((b : ℝ≥0) : ℝ) with hBdef
    set ε : ℝ := 1 / (2 * C) with hε
    have hε0 : 0 < ε := div_pos one_pos (by linarith)
    have hεC : ε * C = 1 / 2 := by rw [hε]; field_simp
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (htend.eventually (gt_mem_nhds hε0))
    obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * (Real.log (C + B) + ε * (B + 1))) (M / C))
    have h := hbound N
    rw [← NNReal.coe_le_coe] at h
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hF, hE] at h
    set m := ⌈C * N + B⌉₊ with hm
    have hmle : (m : ℝ) ≤ C * N + B + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hMN : (M : ℝ) < C * N := by
      have := (le_max_right _ _).trans_lt hN
      rwa [div_lt_iff₀ hC, mul_comm] at this
    have hMm : M ≤ m := by
      have := Nat.le_ceil (C * N + B)
      exact_mod_cast (show (M : ℝ) ≤ m by linarith)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.ceil_pos.2 (by positivity)
    have hum : u m < ε * m := (div_lt_iff₀ hm0).1 (hM m hMm)
    have h2 : Real.exp N ≤ (C + B) * P.growth m := by nlinarith [hβ1 m]
    have h3 : (N : ℝ) ≤ Real.log (C + B) + u m := by
      have := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp, Real.log_mul (add_pos hC hB).ne' (hβpos m).ne'] at this
    have h4 : ε * m ≤ ε * (C * N + B + 1) := mul_le_mul_of_nonneg_left hmle hε0.le
    have h5 : ε * (C * N + B + 1) = ε * C * N + ε * (B + 1) := by ring
    rw [h5, hεC] at h4
    have hK := (le_max_left _ _).trans_lt hN
    linarith

end MathlibExt.GroupTheory.ExponentialGrowthRateWanted
