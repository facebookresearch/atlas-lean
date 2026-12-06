/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
public import MathlibExt.Data.Set.Density
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Count
import MathlibExt.Combinatorics.Enumerative.A005717ZeroDensity
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinPrimeSymmetry
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinZeroDigitPrimeMinusTwo

/-!
# Zero density of OEIS A005773 modulo a prime

This module relates A005773 to consecutive central trinomial coefficients and proves
that its zero residues have density one when a central trinomial digit vanishes.
For primes greater than two with no zero digit, it computes the density from signed
digit counts using a counting recurrence at scale `p²` and proves the lower bound.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Proposition 8.
-/

namespace MetaMathlibExt

open LaurentPolynomial Filter Topology

private theorem hasDensity_one_of_consecutive
    (S T : Set ℕ) (hS : S.HasDensity 1)
    (hST : ∀ n, n ∈ S → n + 1 ∈ S → n + 2 ∈ S → n ∈ T) : T.HasDensity 1 := by
  classical
  have hpartition (U : Set ℕ) (N : ℕ) :
      Nat.count (fun n => n ∈ U) N + Nat.count (fun n => n ∉ U) N = N := by
    simp only [Nat.count_eq_card_filter_range]
    simpa using Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun n => n ∈ U)
  have hcounts (U : Set ℕ) (N : ℕ) :
      Nat.count (fun n => n ∈ U) N = (U ∩ Set.Iio N).ncard := by
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [and_comm]
  have hgood : Tendsto (fun N : ℕ => (Nat.count (fun n => n ∈ S) N : ℝ) / N)
      atTop (𝓝 1) := by
    simpa only [hcounts] using Set.hasDensity_nat_iff.mp hS
  have hbad : Tendsto (fun N : ℕ => (Nat.count (fun n => n ∉ S) N : ℝ) / N)
      atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => 1 -
        (Nat.count (fun n => n ∈ S) N : ℝ) / N) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hgood
    simp only [sub_self] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    have he := congrArg (Nat.cast : ℕ → ℝ) (hpartition S N)
    push_cast at he
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    linarith
  have hshift (N j : ℕ) (hj : j ≤ 2) :
      Nat.count (fun n => n + j ∉ S) N ≤ Nat.count (fun n => n ∉ S) N + 2 := by
    have ha := Nat.count_add' (fun n => n ∉ S) N j
    have hm := Nat.count_monotone (fun n => n ∉ S) (show N + j ≤ N + 2 by omega)
    have hb := Nat.count_add (fun n => n ∉ S) N 2
    have hc := Nat.count_le (fun n => N + n ∉ S) (n := 2)
    omega
  have hbound (N : ℕ) :
      Nat.count (fun n => n ∉ T) N ≤ 3 * (Nat.count (fun n => n ∉ S) N + 2) := by
    have hm : Nat.count (fun n => n ∉ T) N ≤
        Nat.count (fun n => n ∉ S ∨ n + 1 ∉ S ∨ n + 2 ∉ S) N := by
      apply Nat.count_mono_left
      intro n _ hn
      by_contra h
      push Not at h
      exact hn (hST n h.1 h.2.1 h.2.2)
    have hu : Nat.count (fun n => n ∉ S ∨ n + 1 ∉ S ∨ n + 2 ∉ S) N ≤
        Nat.count (fun n => n ∉ S) N + Nat.count (fun n => n + 1 ∉ S) N +
          Nat.count (fun n => n + 2 ∉ S) N := by
      simp only [Nat.count_eq_card_filter_range, Finset.filter_or]
      have h₁ := Finset.card_union_le
        ((Finset.range N).filter (fun n => n + 1 ∉ S))
        ((Finset.range N).filter (fun n => n + 2 ∉ S))
      have h₂ := Finset.card_union_le ((Finset.range N).filter (fun n => n ∉ S))
        (((Finset.range N).filter (fun n => n + 1 ∉ S)) ∪
          ((Finset.range N).filter (fun n => n + 2 ∉ S)))
      omega
    have h₁ := hshift N 1 (by omega)
    have h₂ := hshift N 2 (by omega)
    omega
  rw [Set.hasDensity_nat_iff]
  simp only [← hcounts]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun N : ℕ => 1 - 3 * ((Nat.count (fun n => n ∉ S) N : ℝ) / N + 2 / N))
    (h := fun _ : ℕ => (1 : ℝ))
  · simpa using tendsto_const_nhds.sub
      ((hbad.add (tendsto_const_div_atTop_nhds_zero_nat 2)).const_mul 3)
  · exact tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hp := congrArg (Nat.cast : ℕ → ℝ) (hpartition T N)
    push_cast at hp
    have hb : (Nat.count (fun n => n ∉ T) N : ℝ) ≤
        3 * ((Nat.count (fun n => n ∉ S) N : ℝ) + 2) := by exact_mod_cast hbound N
    apply (le_div_iff₀ hNr).mpr
    field_simp
    nlinarith
  · apply Filter.Eventually.of_forall
    intro N
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.count_le (fun n => n ∈ T))
      (Nat.cast_nonneg N)

private theorem hasDensity_of_count_scale
    (P : ℕ → Prop) [DecidablePred P] (q A : ℕ) (hq : 1 < q) (hA : A ≤ q - 1)
    (hrec : ∀ N, Nat.count P (N * q) = N * A + Nat.count P N) :
    {n | P n}.HasDensity ((A : ℝ) / (q - 1 : ℕ)) := by
  let D : ℝ := (A : ℝ) / (q - 1 : ℕ)
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub hq.le, Nat.cast_one]
  have hqsubpos : (0 : ℝ) < (q - 1 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hq
  have hD0 : 0 ≤ D := by positivity
  have hD1 : D ≤ 1 := by
    apply div_le_one_of_le₀ (by exact_mod_cast hA) (by positivity)
  have hDA : D * ((q : ℝ) - 1) = A := by
    dsimp [D]
    rw [← hqsub]
    exact div_mul_cancel₀ _ hqsubpos.ne'
  have happrox (ε : ℝ) (hε : 0 < ε) :
      ∃ B : ℝ, ∀ N : ℕ,
        D * N - (ε * N + B) ≤ Nat.count P N ∧
          (Nat.count P N : ℝ) ≤ D * N + (ε * N + B) := by
    obtain ⟨K, hK⟩ := exists_nat_ge ((q : ℝ) / (ε * (q - 1)))
    have hK' : (q : ℝ) ≤ ε * (q - 1) * K := by
      have hp : 0 < ε * ((q : ℝ) - 1) := by positivity
      simpa [mul_comm] using (div_le_iff₀ hp).mp hK
    let B : ℝ := q * (K + 1 : ℕ)
    refine ⟨B, ?_⟩
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      have hCN : (Nat.count P N : ℝ) ≤ N := by exact_mod_cast Nat.count_le P
      have hCN0 : (0 : ℝ) ≤ Nat.count P N := by positivity
      by_cases hsmall : N < q * (K + 1)
      · have hNB : (N : ℝ) ≤ B := by
          dsimp [B]
          exact_mod_cast hsmall.le
        have hDN : D * N ≤ N := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
        constructor <;> nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      · let M := N / q
        have hNq : q ≤ N :=
          (Nat.le_mul_of_pos_right q (Nat.succ_pos K)).trans (le_of_not_gt hsmall)
        have hNpos : 0 < N := by omega
        have hMlt : M < N := Nat.div_lt_self hNpos hq
        obtain ⟨hlo, hhi⟩ := ih M hMlt
        have hMK : K ≤ M := by
          dsimp [M]
          have hdiv : K + 1 ≤ N / q :=
            (Nat.le_div_iff_mul_le (by omega)).mpr
              (by simpa [mul_comm] using le_of_not_gt hsmall)
          omega
        have hKM : (K : ℝ) ≤ M := by exact_mod_cast hMK
        have hmargin : (q : ℝ) ≤ ε * (q - 1) * M :=
          hK'.trans (mul_le_mul_of_nonneg_left hKM (by positivity))
        have hmod : ((N % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt N (by omega : 0 < q)
        have heq : (N : ℝ) = M * q + (N % q : ℕ) := by
          dsimp [M]
          exact_mod_cast (Nat.div_add_mod' N q).symm
        have hrecR : (Nat.count P (M * q) : ℝ) = M * A + Nat.count P M := by
          exact_mod_cast hrec M
        have hlow : (Nat.count P (M * q) : ℝ) ≤ Nat.count P N := by
          exact_mod_cast Nat.count_monotone P (Nat.div_mul_le_self N q)
        have hhigh : (Nat.count P N : ℝ) ≤ Nat.count P (M * q) + q := by
          have hc := Nat.count_add P (M * q) (N % q)
          have he : M * q + N % q = N := Nat.div_add_mod' N q
          rw [he] at hc
          have hb := Nat.count_le (fun n => P (M * q + n)) (n := N % q)
          have hr := Nat.mod_lt N (by omega : 0 < q)
          exact_mod_cast (show Nat.count P N ≤ Nat.count P (M * q) + q by omega)
        have hM0 : (0 : ℝ) ≤ M := by positivity
        have hr0 : (0 : ℝ) ≤ (N % q : ℕ) := by positivity
        have hAm : (M : ℝ) * A = D * M * q - D * M := by
          rw [← hDA]
          ring
        have hgap : (q : ℝ) ≤ ε * N - ε * M := by
          calc
            (q : ℝ) ≤ ε * (q - 1) * M := hmargin
            _ ≤ ε * (N - M) := by rw [heq]; nlinarith [mul_nonneg hε.le hr0]
            _ = ε * N - ε * M := by ring
        have hDN : D * N = D * M * q + D * (N % q : ℕ) := by rw [heq]; ring
        constructor <;> nlinarith
  rw [Set.hasDensity_nat_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB⟩ := happrox (ε / 2) (by positivity)
  have hlim := tendsto_const_div_atTop_nhds_zero_nat B
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (by positivity)
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsmall := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq] at hsmall ⊢
  simp only [sub_zero] at hsmall
  have hc : ({n | P n} ∩ Set.Iio N).ncard = Nat.count P N := by
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [and_comm]
  rw [hc]
  have hbounds := hB N
  change |(Nat.count P N : ℝ) / N - D| < ε
  apply abs_lt.mpr
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hNpos]
    have hsmall' := (abs_lt.mp hsmall).2
    rw [div_lt_iff₀ hNpos] at hsmall'
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hNpos]
    have hsmall' := (abs_lt.mp hsmall).2
    rw [div_lt_iff₀ hNpos] at hsmall'
    nlinarith

private theorem signed_trinomial_digit_condition
    (p : ℕ) (hp : p.Prime)
    (hT : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p]))
    (z : ZMod p) (u d : ℕ) (hd : d < p) :
    ((centralTrinomial 1 1 (u * p + d + 1) : ZMod p) =
        -z * centralTrinomial 1 1 (u * p + d)) ↔
      if d = p - 1 then
        (centralTrinomial 1 1 (u + 1) : ZMod p) =
          -(z * centralTrinomial 1 1 (p - 1)) * centralTrinomial 1 1 u
      else
        (centralTrinomial 1 1 (d + 1) : ZMod p) =
          -z * centralTrinomial 1 1 d := by
  let : Fact p.Prime := ⟨hp⟩
  have h0 : centralTrinomial 1 1 0 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[0]!) centralTrinomial_one_one_values
  have hu0 : (centralTrinomial 1 1 u : ZMod p) ≠ 0 := by
    have h := centralTrinomial_mod_prime_ne_zero 1 1 p u hp hT
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero] at h
    exact h
  have hprod (v : ℕ) :
      (centralTrinomial 1 1 v : ZMod p) =
        ((Nat.digits p v).map (fun i => (centralTrinomial 1 1 i : ZMod p))).prod := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      (constantTerm_linearLaurent_pow_digits 1 1 1 1 1 p v hp).2
    simpa only [Int.cast_list_prod, List.map_map, Function.comp_def] using h
  have hleft : (centralTrinomial 1 1 (u * p + d) : ZMod p) =
      centralTrinomial 1 1 u * centralTrinomial 1 1 d := by
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp [h0]
    · rw [hprod, show u * p + d = d + p * u by ring,
        Nat.digits_add p hp.one_lt d u hd (Or.inr hu.ne'), List.map_cons, List.prod_cons,
        ← hprod u, mul_comm]
  rw [hleft]
  split_ifs with hend
  · subst d
    have he : u * p + (p - 1) + 1 = (u + 1) * p := by
      have h := Nat.sub_add_cancel hp.one_le
      nlinarith
    rw [he]
    have hright : (centralTrinomial 1 1 ((u + 1) * p) : ZMod p) =
        centralTrinomial 1 1 (u + 1) := by
      rw [hprod, show (u + 1) * p = 0 + p * (u + 1) by ring,
        Nat.digits_add p hp.one_lt 0 (u + 1) hp.pos (Or.inr (by omega)),
        List.map_cons, List.prod_cons, h0, Int.cast_one, one_mul, ← hprod]
    rw [hright]
    ring_nf
  · have hd1 : d + 1 < p := by omega
    have hright : (centralTrinomial 1 1 (u * p + d + 1) : ZMod p) =
        centralTrinomial 1 1 u * centralTrinomial 1 1 (d + 1) := by
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · simp [h0]
      · rw [hprod, Nat.add_assoc,
          show u * p + (d + 1) = (d + 1) + p * u by ring,
          Nat.digits_add p hp.one_lt (d + 1) u hd1 (Or.inr hu.ne'), List.map_cons,
          List.prod_cons, ← hprod u, mul_comm]
    rw [hright, show -z * ((centralTrinomial 1 1 u : ZMod p) *
        centralTrinomial 1 1 d) = centralTrinomial 1 1 u *
          (-z * centralTrinomial 1 1 d) by ring]
    constructor
    · exact mul_left_cancel₀ hu0
    · intro h
      rw [h]

private theorem signed_trinomial_count_blocks
    (p : ℕ) (hp : p.Prime)
    (hT : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p]))
    (z : ZMod p) (N : ℕ) :
    let P := fun (z : ZMod p) (n : ℕ) =>
      (centralTrinomial 1 1 (n + 1) : ZMod p) = -z * centralTrinomial 1 1 n
    Nat.count (P z) (N * p) =
      N * Nat.count (P z) (p - 1) +
        Nat.count (P (z * centralTrinomial 1 1 (p - 1))) N := by
  classical
  intro P
  have hp1 := hp.one_lt
  have hblock (u : ℕ) : Nat.count (fun d => P z (u * p + d)) p =
      Nat.count (P z) (p - 1) +
        if P (z * centralTrinomial 1 1 (p - 1)) u then 1 else 0 := by
    have hp' : p = p - 1 + 1 := by omega
    conv_lhs => arg 2; rw [hp']
    rw [Nat.count_succ]
    congr 1
    · simp only [Nat.count_eq_card_filter_range]
      congr 1
      apply Finset.filter_congr
      intro d hd
      have hdp : d < p - 1 := Finset.mem_range.mp hd
      simpa only [ite_eq_right (by omega : d ≠ p - 1)] using
        signed_trinomial_digit_condition p hp hT z u d (by omega)
    · congr 1
      exact propext (by
        simpa [P] using
          signed_trinomial_digit_condition p hp hT z u (p - 1) (by omega))
  induction N with
  | zero => simp
  | succ N ih =>
    rw [add_mul, one_mul, Nat.count_add, ih, hblock, Nat.count_succ, add_mul, one_mul]
    omega

private theorem signed_trinomial_digit_counts_pos
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hT : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p]))
    (hsq : (centralTrinomial 1 1 (p - 1) : ZMod p) ^ 2 = 1) :
    let P := fun (z : ZMod p) (n : ℕ) =>
      (centralTrinomial 1 1 (n + 1) : ZMod p) = -z * centralTrinomial 1 1 n
    1 ≤ Nat.count (P 1) (p - 1) ∧
      1 ≤ Nat.count (P (centralTrinomial 1 1 (p - 1))) (p - 1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  intro P
  have h0 : centralTrinomial 1 1 0 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[0]!) centralTrinomial_one_one_values
  have h1 : centralTrinomial 1 1 1 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[1]!) centralTrinomial_one_one_values
  have h2 : centralTrinomial 1 1 2 = 3 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
  have hp3 : p ≠ 3 := by
    intro h
    subst p
    exact hT 2 (by omega) (by rw [h2]; decide)
  have hp5 : 5 ≤ p := by
    by_contra h
    have hp4 : p = 4 := by omega
    subst p
    exact (by decide : ¬Nat.Prime 4) hp
  have href1 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
    (centralTrinomial_mod_prime_symmetry 1 1 p 1 hp hp2 (by omega))
  have href2 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
    (centralTrinomial_mod_prime_symmetry 1 1 p 2 hp hp2 (by omega))
  have he1 : p - 1 - 1 = p - 2 := by omega
  have he2 : p - 1 - 2 = p - 3 := by omega
  rw [he1, h1] at href1
  rw [he2, h2] at href2
  push_cast at href1 href2
  norm_num at href1 href2
  have hexp : (p - 1) / 2 - 1 = ((p - 1) / 2 - 2) + 1 := by omega
  have hw : P 1 (p - 3) := by
    dsimp [P]
    rw [show p - 3 + 1 = p - 2 by omega, href1, href2, hexp, pow_succ]
    ring
  have hN2 : 1 ≤ Nat.count (P 1) (p - 1) := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact Nat.count_ne_iff_exists.mpr ⟨p - 3, by omega, hw⟩
  refine ⟨hN2, ?_⟩
  rcases sq_eq_one_iff.mp hsq with hc | hc
  · simpa only [hc] using hN2
  · apply Nat.one_le_iff_ne_zero.mpr
    apply Nat.count_ne_iff_exists.mpr
    refine ⟨0, by omega, ?_⟩
    dsimp [P]
    rw [hc, h0, h1]
    norm_num

private theorem two_mul_a005773 (n : ℕ) :
    2 * a005773 n = centralTrinomial 1 1 (n + 1) + centralTrinomial 1 1 n := by
  have hsym : (trinomialLaurent 1 1 ^ n).coeff 1 =
      (trinomialLaurent 1 1 ^ n).coeff (-1) := by
    have hinv : invert (trinomialLaurent 1 1) = trinomialLaurent 1 1 := by
      simp [trinomialLaurent, add_comm, add_left_comm]
    simpa only [map_pow, hinv] using invert_apply (trinomialLaurent 1 1 ^ n) 1
  have hstep : centralTrinomial 1 1 (n + 1) =
      (trinomialLaurent 1 1 ^ n).coeff 1 + (trinomialLaurent 1 1 ^ n).coeff 0 +
        (trinomialLaurent 1 1 ^ n).coeff (-1) := by
    rw [centralTrinomial, pow_succ]
    nth_rw 2 [trinomialLaurent]
    rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C]
    simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_mul_single_apply]
    norm_num
  simp only [a005773, mul_add, mul_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    T, AddMonoidAlgebra.coeff_mul_single_apply]
  norm_num
  rw [hstep, hsym, centralTrinomial]
  ring

private theorem a005773_eq_zero_of_consecutive_a005717
    (p n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : ∀ i < 3, a005717 (n + i) ≡ 0 [ZMOD p]) :
    a005773 n ≡ 0 [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hsum (m : ℕ) : a005773 m = centralTrinomial 1 1 m + a005717 m := by
    simp only [a005773, centralTrinomial, a005717, mul_add, mul_one,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hstep (i : ℕ) (hi : i < 3) :
      (centralTrinomial 1 1 (n + i + 1) : ZMod p) = centralTrinomial 1 1 (n + i) := by
    have h := congrArg (Int.cast : ℤ → ZMod p) (two_mul_a005773 (n + i))
    rw [hsum] at h
    push_cast at h
    have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hs i hi)
    rw [Int.cast_zero] at hz
    rw [hz] at h
    linear_combination -h
  have h1 := hstep 0 (by omega)
  have h2 := hstep 1 (by omega)
  have h3 := hstep 2 (by omega)
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
  have r0 := congrArg (Int.cast : ℤ → ZMod p) (centralTrinomial_recurrence 1 1 n)
  have r1 := congrArg (Int.cast : ℤ → ZMod p) (centralTrinomial_recurrence 1 1 (n + 1))
  push_cast at r0 r1
  simp only [Nat.add_assoc, Nat.reduceAdd] at r0 r1
  rw [h3, h2, h1] at r1
  rw [h2, h1] at r0
  have hz : (4 : ZMod p) * centralTrinomial 1 1 n = 0 := by
    linear_combination r0 - r1
  have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have hfour : (4 : ZMod p) ≠ 0 := by
    have h := mul_ne_zero htwo htwo
    norm_num at h ⊢
    exact h
  have hT := (mul_eq_zero.mp hz).resolve_left hfour
  have hS := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hs 0 (by omega))
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  simp only [a005773, mul_add, mul_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    Int.cast_add]
  change (centralTrinomial 1 1 n : ZMod p) + (a005717 n : ZMod p) = 0
  simpa [hT] using hS

private theorem a005773_hasDensity_one
    (p : ℕ) (hp : p.Prime)
    (hzero : ∃ r < p, centralTrinomial 1 1 r ≡ 0 [ZMOD p]) :
    ({n | a005773 n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1 := by
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    obtain ⟨r, hr, hzero⟩ := hzero
    have h0 : centralTrinomial 1 1 0 = 1 := by
      simpa using congrArg (fun l : List ℤ => l[0]!) centralTrinomial_one_one_values
    have h1 : centralTrinomial 1 1 1 = 1 := by
      simpa using congrArg (fun l : List ℤ => l[1]!) centralTrinomial_one_one_values
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl <;> simp only [h0, h1] at hzero <;> exact absurd hzero (by decide)
  apply hasDensity_one_of_consecutive {n | a005717 n ≡ 0 [ZMOD p]}
    {n | a005773 n ≡ 0 [ZMOD p]} ((a005717_zero_density p hp).1 hzero)
  intro n h0 h1 h2
  apply a005773_eq_zero_of_consecutive_a005717 p n hp hp2
  intro i hi
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi' with rfl | rfl | rfl
  · simpa using h0
  · exact h1
  · exact h2

private theorem a005773_hasDensity_formula
    (p : ℕ) (hp : p.Prime)
    (hT : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p])) (hp2 : 2 < p) :
    let D₀ :=
      ((((Finset.range (p - 1)).filter (fun m =>
          centralTrinomial 1 1 m ≡
            -(centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1))
            [ZMOD p])).card : ℝ) +
        p * (((Finset.range (p - 1)).filter (fun m =>
          centralTrinomial 1 1 m ≡ -centralTrinomial 1 1 (m + 1)
            [ZMOD p])).card : ℝ)) /
        (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))
    ({n | a005773 n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity D₀ ∧
      1 / ((p - 1 : ℕ) : ℝ) ≤ D₀ := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  intro D₀
  let c : ZMod p := centralTrinomial 1 1 (p - 1)
  let P := fun (z : ZMod p) (n : ℕ) =>
    (centralTrinomial 1 1 (n + 1) : ZMod p) = -z * centralTrinomial 1 1 n
  let N₁ := Nat.count (P c) (p - 1)
  let N₂ := Nat.count (P 1) (p - 1)
  have hdisc : ¬((1 : ℤ) ^ 2 - 4 * 1 ^ 2 ≡ 0 [ZMOD p]) := by
    intro h
    have h2 : centralTrinomial 1 1 2 = 3 := by
      simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
    apply hT 2 hp2
    rw [h2]
    have h' : (-3 : ℤ) ≡ 0 [ZMOD p] := by simpa using h
    simpa using h'.neg
  have hc : c ^ 2 = 1 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      (centralTrinomial_prime_minus_one_sq 1 1 p hp hdisc)
    simpa only [Int.cast_pow, Int.cast_one] using h
  have hset : ({n | a005773 n ≡ 0 [ZMOD p]} : Set ℕ) = {n | P 1 n} := by
    ext n
    have h := congrArg (Int.cast : ℤ → ZMod p) (two_mul_a005773 n)
    push_cast at h
    have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by
      rw [ZMod.ringChar_zmod_n]
      omega)
    change a005773 n ≡ 0 [ZMOD p] ↔ P 1 n
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
    dsimp [P]
    constructor
    · intro hz
      rw [hz] at h
      linear_combination -h
    · intro hz
      have he : (2 : ZMod p) * a005773 n = 0 := by
        rw [hz] at h
        linear_combination h
      exact (mul_eq_zero.mp he).resolve_left htwo
  have hN₁ : N₁ = ((Finset.range (p - 1)).filter (fun m =>
      centralTrinomial 1 1 m ≡
        -(centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1)) [ZMOD p])).card := by
    change Nat.count (P c) (p - 1) = _
    rw [Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro m _
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    change P c m ↔ (centralTrinomial 1 1 m : ZMod p) =
      -(c * centralTrinomial 1 1 (m + 1))
    dsimp [P]
    constructor
    · intro h
      rw [h]
      ring_nf
      rw [hc]
      ring
    · intro h
      rw [h]
      ring_nf
      rw [hc]
      ring
  have hN₂ : N₂ = ((Finset.range (p - 1)).filter (fun m =>
      centralTrinomial 1 1 m ≡ -centralTrinomial 1 1 (m + 1) [ZMOD p])).card := by
    change Nat.count (P 1) (p - 1) = _
    rw [Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro m _
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_neg]
    change P 1 m ↔ (centralTrinomial 1 1 m : ZMod p) = -centralTrinomial 1 1 (m + 1)
    dsimp [P]
    constructor <;> intro h <;> linear_combination h
  have hrec (N : ℕ) :
      Nat.count (P 1) (N * p ^ 2) = N * (p * N₂ + N₁) + Nat.count (P 1) N := by
    have h₁ := signed_trinomial_count_blocks p hp hT 1 (N * p)
    have h₂ := signed_trinomial_count_blocks p hp hT c N
    change Nat.count (P 1) (N * p * p) =
      N * p * N₂ + Nat.count (P (1 * c)) (N * p) at h₁
    change Nat.count (P c) (N * p) = N * N₁ + Nat.count (P (c * c)) N at h₂
    rw [one_mul] at h₁
    rw [← pow_two, hc] at h₂
    rw [h₂] at h₁
    simpa only [pow_two, mul_assoc, mul_add, add_assoc] using h₁
  have hA : p * N₂ + N₁ ≤ p ^ 2 - 1 := by
    have h₁ : N₁ ≤ p - 1 := Nat.count_le _
    have h₂ : N₂ ≤ p - 1 := Nat.count_le _
    have hp1 := hp.one_le
    have hs := Nat.sub_add_cancel hp1
    have hsp : 1 ≤ p ^ 2 := by nlinarith [hp.one_lt]
    have hs' := Nat.sub_add_cancel hsp
    nlinarith
  have hden : ((p ^ 2 - 1 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ) := by
    rw [Nat.cast_sub (by nlinarith [hp.one_lt] : 1 ≤ p ^ 2),
      Nat.cast_sub hp.one_le, Nat.cast_pow, Nat.cast_one]
    ring
  have hD : ((p * N₂ + N₁ : ℕ) : ℝ) / (p ^ 2 - 1 : ℕ) = D₀ := by
    dsimp [D₀]
    rw [hden, Nat.cast_add, Nat.cast_mul, hN₁, hN₂]
    ring
  constructor
  · rw [hset, ← hD]
    exact hasDensity_of_count_scale (P 1) (p ^ 2) (p * N₂ + N₁)
      (by nlinarith [hp.one_lt]) hA hrec
  · obtain ⟨h₂, h₁⟩ := signed_trinomial_digit_counts_pos p hp hp2 hT hc
    change 1 ≤ N₂ at h₂
    change 1 ≤ N₁ at h₁
    rw [← hD, hden]
    have hpR : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (by omega : 0 < p - 1)
    have hpR' : (0 : ℝ) < p + 1 := by positivity
    apply (div_le_div_iff₀ hpR (mul_pos hpR hpR')).mpr
    push_cast
    have h₁R : (1 : ℝ) ≤ N₁ := by exact_mod_cast h₁
    have h₂R : (1 : ℝ) ≤ N₂ := by exact_mod_cast h₂
    have hnum : (p : ℝ) + 1 ≤ p * N₂ + N₁ := by
      nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    nlinarith [mul_le_mul_of_nonneg_right hnum hpR.le]

/-- **Zero density of A005773 modulo a prime.** Let $p$ be a prime, let $T_m$ be the central
trinomial coefficient, the constant term of $(x^{-1} + 1 + x)^m$, and let $a_n$ be the constant
term of $(1 + x)(x^{-1} + 1 + x)^n$ (OEIS A005773). If $T_r \equiv 0 \pmod p$ for some $r < p$,
then the set of $n \in \mathbb{N}$ with $a_n \equiv 0 \pmod p$ has natural density $1$. If
instead $T_r \not\equiv 0 \pmod p$ for every $r < p$ and $p > 2$, let $N_1$ be the number of
$m < p - 1$ with $T_m \equiv -T_{p-1} T_{m+1} \pmod p$ and let $N_2$ be the number of
$m < p - 1$ with $T_m \equiv -T_{m+1} \pmod p$. Then that set has natural density
$D_0 = (N_1 + p N_2) / ((p - 1)(p + 1))$, and $D_0 \ge 1/(p - 1)$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Proposition 8. -/
public theorem a005773_zero_density
    (p : ℕ) (hp : p.Prime) :
    ((∃ r < p, centralTrinomial 1 1 r ≡ 0 [ZMOD p]) →
      ({n | a005773 n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1) ∧
    ((∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p])) → 2 < p →
      let D₀ :=
        ((((Finset.range (p - 1)).filter (fun m =>
            centralTrinomial 1 1 m ≡
              -(centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1))
              [ZMOD p])).card : ℝ) +
          p * (((Finset.range (p - 1)).filter (fun m =>
            centralTrinomial 1 1 m ≡ -centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ)) /
          (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))
      ({n | a005773 n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity D₀ ∧
        1 / ((p - 1 : ℕ) : ℝ) ≤ D₀)
    := by
  constructor
  · exact a005773_hasDensity_one p hp
  · exact a005773_hasDensity_formula p hp

end MetaMathlibExt
