/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Completeness of `{a^k b^l}` (Erdős Problem 246)

Erdős Problem 246: let `(a, b) = 1`. The set `{a^k b^l : k, l ≥ 0}` is complete: every large integer
is a sum of distinct integers of this form.
-/


module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring

/-!
# Completeness of coprime power products

For coprime bases at least two, all sufficiently large natural numbers are sums of
finitely many distinct products of their powers. The proof adapts the construction
of Fang and Chen, *A quantitative form of the Erdős–Birch theorem*, Acta Arith. 178
(2017), 301–311, §2 (doi:10.4064/aa8434-10-2016), without their explicit bounds.

Even second exponents give bounded approximation gaps. After separating equal-sum
exchanges in the exponent grid, translating them to a common origin fills the gaps
in a progression. A shift makes those second exponents odd, reserving the even
ones for the two finite residue corrections. Coprimality ensures different exponent
pairs give different natural numbers.
-/

open scoped BigOperators

namespace MathlibExt.NumberTheory.CoprimePowerProductsCompleteErdosProblem246Wanted

@[expose] public section

/-!
Source: T. F. Bloom, Erdős Problems, Problem #246, https://www.erdosproblems.com/246 (status PROVED
(LEAN)). UnsolvedMath record UM-30006791 (`EP-246`), dataset ulamai/UnsolvedMath v1.8.0.

The statement assumes `a, b ≥ 2`, implicit in the source: for `a = 1` and `b = 3` the sums of
distinct powers of `3` miss every integer with a digit `2` in base `3`. Compared with the
formal-conjectures statement `ErdosProblems/246.lean` (equivalent; no code imported).
-/

open Filter

/-- Erdős Problem 246: for coprime `a, b ≥ 2`, every sufficiently large integer is a sum of
distinct integers of the form `a^k b^l` with `k, l ≥ 0`. -/
def coprimePowerProductsComplete : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → Nat.Coprime a b →
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, (∀ s ∈ S, ∃ k l : ℕ, s = a ^ k * b ^ l) ∧ ∑ s ∈ S, s = n

end

private theorem fst_le_of_pow_mul_pow_eq {p q k l k' l' : ℕ}
    (hp : 2 ≤ p) (hpq : p.Coprime q) (h : p ^ k * q ^ l = p ^ k' * q ^ l') : k ≤ k' := by
  by_contra! hlt
  have hk : k' + (k - k') = k := Nat.add_sub_of_le hlt.le
  have he : p ^ k' * (p ^ (k - k') * q ^ l) = p ^ k' * q ^ l' := by
    rw [← mul_assoc, ← pow_add, hk]
    exact h
  have hh : p ^ (k - k') * q ^ l = q ^ l' :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < p) _) he
  have hd : p ∣ q ^ l' := by
    rw [← hh]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : k - k' ≠ 0)) _
  have hone : p = 1 := Nat.eq_one_of_dvd_coprimes (hpq.pow_right _) dvd_rfl hd
  omega

private theorem pow_mul_pow_injective {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p.Coprime q) : Function.Injective (fun x : ℕ × ℕ ↦ p ^ x.1 * q ^ x.2) := by
  rintro ⟨k, l⟩ ⟨k', l'⟩ h
  change p ^ k * q ^ l = p ^ k' * q ^ l' at h
  have hkk : k = k' := le_antisymm
    (fst_le_of_pow_mul_pow_eq hp hpq h) (fst_le_of_pow_mul_pow_eq hp hpq h.symm)
  subst k'
  have hq' : q ^ l = q ^ l' := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < p) _) h
  have hll : l = l' := by
    rcases lt_trichotomy l l' with hlt | heq | hgt
    · exact False.elim ((pow_lt_pow_right₀ (by omega : 1 < q) hlt).ne hq')
    · exact heq
    · exact False.elim ((pow_lt_pow_right₀ (by omega : 1 < q) hgt).ne' hq')
  subst l'
  rfl

private theorem pow_grid_subset_collision (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ s t : Finset (ℕ × ℕ), s ≠ t ∧
      (∑ x ∈ s, p ^ x.1 * q ^ x.2) = ∑ x ∈ t, p ^ x.1 * q ^ x.2 := by
  let c := p * q + 2
  let N := c + 1
  let U := (2 : ℕ) ^ (c * N)
  let grid := (Finset.range N).product (Finset.range N)
  let weight (x : ℕ × ℕ) := p ^ x.1 * q ^ x.2
  let value (s : Finset (ℕ × ℕ)) := ∑ x ∈ s, weight x
  have hN : 2 ≤ N := by dsimp [N, c]; omega
  have hgap : c * N + 2 ≤ N * N := by
    calc
      c * N + 2 ≤ c * N + N := Nat.add_le_add_left hN _
      _ = N * N := by
        change c * N + N = (c + 1) * N
        simpa only [one_mul] using (Nat.add_mul c 1 N).symm
  have hpow : U * 4 ≤ (2 : ℕ) ^ (N * N) := by
    calc
      U * 4 = (2 : ℕ) ^ (c * N + 2) := by rw [pow_add]; rfl
      _ ≤ _ := pow_le_pow_right₀ (by decide) hgap
  have hU : 0 < U := pow_pos (by decide) _
  have hwidth : U + 1 < (2 : ℕ) ^ (N * N) := by omega
  have hg : grid.card = N * N := by
    change ((Finset.range N) ×ˢ (Finset.range N)).card = N * N
    rw [Finset.card_product, Finset.card_range]
  have hc : (Finset.range (U + 1)).card < grid.powerset.card := by
    rw [Finset.card_range, Finset.card_powerset, hg]
    exact hwidth
  have hbound (s : Finset (ℕ × ℕ)) (hs : s ⊆ grid) : value s ≤ U := by
    calc
      value s ≤ ∑ _x ∈ s, (p * q) ^ N := by
        apply Finset.sum_le_sum
        intro x hx
        rcases Finset.mem_product.mp (hs hx) with ⟨hj, hk⟩
        rw [mul_pow]
        exact Nat.mul_le_mul
          (pow_le_pow_right₀ (by omega) (Finset.mem_range.mp hj).le)
          (pow_le_pow_right₀ (by omega) (Finset.mem_range.mp hk).le)
      _ = s.card * (p * q) ^ N := by simp
      _ ≤ (N * N) * (p * q) ^ N := by
        apply Nat.mul_le_mul_right
        simpa only [hg] using Finset.card_le_card hs
      _ ≤ ((2 : ℕ) ^ N * 2 ^ N) * (2 ^ (p * q)) ^ N := by
        exact Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.lt_two_pow_self (n := N)).le (Nat.lt_two_pow_self (n := N)).le)
          (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := p * q)).le N)
      _ = U := by
        rw [← pow_add, ← pow_mul, ← pow_add]
        change (2 : ℕ) ^ (N + N + (p * q) * N) = 2 ^ ((p * q + 2) * N)
        congr 1
        ring
  have hm : Set.MapsTo value grid.powerset (Finset.range (U + 1)) := by
    intro s hs
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound s (Finset.mem_powerset.mp hs)))
  obtain ⟨s, _, t, _, hst, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  exact ⟨s, t, hst, he⟩

private theorem power_band {p c x : ℕ} (hp : 2 ≤ p) (hc : 0 < c) (hcx : c < x) :
    ∃ k, p ^ k * c < x ∧ x ≤ p * (p ^ k * c) := by
  have hd : 0 < (x - 1) / c := Nat.div_pos (by omega) hc
  let k := Nat.log p ((x - 1) / c)
  have h₁ : p ^ k ≤ (x - 1) / c := Nat.pow_log_le_self _ hd.ne'
  have h₂ : (x - 1) / c < p ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have low : p ^ k * c ≤ x - 1 := (Nat.le_div_iff_mul_le hc).mp h₁
  have high : x - 1 < p ^ (k + 1) * c := (Nat.div_lt_iff_lt_mul hc).mp h₂
  rw [pow_succ, mul_comm (p ^ k) p, mul_assoc] at high
  exact ⟨k, by omega, by omega⟩

private theorem exponent_le_product {p q k l : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    k ≤ p ^ k * q ^ l :=
  (Nat.lt_two_pow_self (n := k)).le.trans ((Nat.pow_le_pow_left hp k).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)))

private def evenBlock (p q n : ℕ) : Finset ℕ :=
  (((Finset.range (n + 1)).product (Finset.range p)).image
    (fun i : ℕ × ℕ ↦ p ^ i.1 * q ^ (2 * i.2))).filter (· ≤ n)

private theorem evenBlock_band_sum {p q n x : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hc : q ^ (2 * p) < x) (hxn : x ≤ n + 1) (hpq : p.Coprime q) :
    x ≤ ∑ y ∈ (evenBlock p q n).filter (· < x), y := by
  classical
  have hb (j : ℕ) (hj : j < p) :
      ∃ k, p ^ k * q ^ (2 * j) < x ∧ x ≤ p * (p ^ k * q ^ (2 * j)) :=
    power_band hp (pow_pos (by omega) _) <|
      (pow_le_pow_right₀ (by omega) (Nat.mul_le_mul_left 2 hj.le)).trans_lt hc
  let k (j : ℕ) : ℕ := if hj : j < p then (hb j hj).choose else 0
  let value (j : ℕ) : ℕ := p ^ k j * q ^ (2 * j)
  have hv (j : ℕ) (hj : j ∈ Finset.range p) :
      value j < x ∧ x ≤ p * value j := by
    have hj' := Finset.mem_range.mp hj
    simpa only [value, k, dite_eq_left hj'] using (hb j hj').choose_spec
  have hinj : Function.Injective value := by
    intro i j hij
    have h : (k i, 2 * i) = (k j, 2 * j) := pow_mul_pow_injective hp hq hpq hij
    have h' := congrArg Prod.snd h
    change 2 * i = 2 * j at h'
    omega
  have hs : (Finset.range p).image value ⊆ (evenBlock p q n).filter (· < x) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hx := (hv j hj).1
    have hyn : value j ≤ n := by omega
    have hk : k j ≤ n := (exponent_le_product hp hq).trans hyn
    rw [Finset.mem_filter]
    refine ⟨?_, hx⟩
    unfold evenBlock
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_image.mpr ⟨(k j, j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hj⟩, rfl⟩, hyn⟩
  have hsum : p * x ≤ p * (∑ j ∈ Finset.range p, value j) := by
    rw [Finset.mul_sum]
    calc
      p * x = ∑ _j ∈ Finset.range p, x := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj ↦ (hv j hj).2
  have hle : x ≤ ∑ j ∈ Finset.range p, value j :=
    Nat.le_of_mul_le_mul_left hsum (by omega)
  have he : (∑ y ∈ (Finset.range p).image value, y) = ∑ j ∈ Finset.range p, value j :=
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)
  rw [← he] at hle
  exact hle.trans (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ Nat.zero_le _)

private theorem evenBlock_step {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p.Coprime q) (x : ℕ) (hx : x ∈ evenBlock p q n) :
    x ≤ (∑ y ∈ (evenBlock p q n).filter (· < x), y) + q ^ (2 * p) := by
  by_cases hc : q ^ (2 * p) < x
  · have hxn : x ≤ n := (Finset.mem_filter.mp hx).2
    have h := evenBlock_band_sum hp hq hc (by omega : x ≤ n + 1) hpq
    omega
  · omega

private theorem evenBlock_le {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p.Coprime q) (hn : q ^ (2 * p) < n) : n ≤ ∑ y ∈ evenBlock p q n, y := by
  have h := evenBlock_band_sum (n := n) (x := n + 1) hp hq (by omega) le_rfl hpq
  have hm : (∑ y ∈ (evenBlock p q n).filter (· < n + 1), y) ≤
      ∑ y ∈ evenBlock p q n, y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
  omega

private theorem evenBlock_mem {p q n y : ℕ} (hy : y ∈ evenBlock p q n) :
    ∃ i j : ℕ, y = p ^ i * q ^ (2 * j) := by
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨⟨a, b⟩, _, hx⟩
  exact ⟨a, b, hx.symm⟩

-- A maximal pivot turns a collision of subset sums into a one-term exchange.
private theorem exists_unit_difference (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ (F Y : Finset (ℕ × ℕ)) (u : ℕ × ℕ), Disjoint F Y ∧ u ∉ F ∧ u ∉ Y ∧
      (∀ a ∈ F ∪ Y, a.1 < u.1 ∨ a.2 < u.2) ∧
      (∑ a ∈ F, p ^ a.1 * q ^ a.2) = (∑ a ∈ Y, p ^ a.1 * q ^ a.2) + p ^ u.1 * q ^ u.2 := by
  classical
  obtain ⟨s, t, hn, he⟩ := pow_grid_subset_collision p q hp hq
  let s' := s \ t
  let t' := t \ s
  have hts : Disjoint s' t' := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have he' : (∑ a ∈ s', p ^ a.1 * q ^ a.2) = ∑ a ∈ t', p ^ a.1 * q ^ a.2 :=
    Finset.sum_sdiff_eq_sum_sdiff_iff.mpr he
  have hne : (s' ∪ t').Nonempty := by
    by_contra h
    apply hn
    ext a
    constructor
    · intro ha
      by_contra ht
      exact h ⟨a, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, ht⟩)⟩
    · intro ha
      by_contra hs
      exact h ⟨a, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, hs⟩)⟩
  obtain ⟨u, hu, hmax⟩ := (s' ∪ t').exists_max_image (fun a ↦ a.1 + a.2) hne
  have hless (a : ℕ × ℕ) (ha : a ∈ s' ∪ t') (hn : a ≠ u) : a.1 < u.1 ∨ a.2 < u.2 := by
    have hh := hmax a ha
    by_contra! hn'
    exact hn (Prod.ext (by omega) (by omega))
  have make (A C : Finset (ℕ × ℕ)) (ha : u ∈ C) (hd : Disjoint A C)
      (hAc : A ⊆ s' ∪ t') (hCc : C ⊆ s' ∪ t')
      (he : (∑ a ∈ A, p ^ a.1 * q ^ a.2) = ∑ a ∈ C, p ^ a.1 * q ^ a.2) :
      Disjoint A (C.erase u) ∧ u ∉ A ∧ u ∉ C.erase u ∧
        (∀ a ∈ A ∪ C.erase u, a.1 < u.1 ∨ a.2 < u.2) ∧
        (∑ a ∈ A, p ^ a.1 * q ^ a.2) =
          (∑ a ∈ C.erase u, p ^ a.1 * q ^ a.2) + p ^ u.1 * q ^ u.2 := by
    have hna : u ∉ A := fun h ↦ Finset.disjoint_left.mp hd h ha
    refine ⟨hd.mono_right (Finset.erase_subset _ _), hna, Finset.notMem_erase _ _, ?_, ?_⟩
    · intro a ha'
      rcases Finset.mem_union.mp ha' with h | h
      · exact hless a (hAc h) (fun eq ↦ hna (eq ▸ h))
      · exact hless a (hCc (Finset.mem_of_mem_erase h)) (Finset.ne_of_mem_erase h)
    · exact he.trans (Finset.sum_erase_add C (fun a ↦ p ^ a.1 * q ^ a.2) ha).symm
  rcases Finset.mem_union.mp hu with ha | ha
  · exact ⟨t', s'.erase u, u,
      make _ _ ha hts.symm (fun _ h ↦ Finset.mem_union_right _ h)
        (fun _ h ↦ Finset.mem_union_left _ h) he'.symm⟩
  · exact ⟨s', t'.erase u, u,
      make _ _ ha hts (fun _ h ↦ Finset.mem_union_left _ h)
        (fun _ h ↦ Finset.mem_union_right _ h) he'⟩

private def scaledExponents (d : ℕ) (hd : 0 < d) : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun a := (d * a.1, d * a.2)
  inj' := by
    intro a b h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.fst h))
      (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.snd h))

private structure UnitGap (p q : ℕ) where
  large : Finset (ℕ × ℕ)
  small : Finset (ℕ × ℕ)
  pivot : ℕ × ℕ
  separation : Disjoint large small
  outside : ∀ a ∈ large ∪ small, a.1 < pivot.1 ∨ a.2 < pivot.2
  sums : (∑ a ∈ large, p ^ a.1 * q ^ a.2) =
    (∑ a ∈ small, p ^ a.1 * q ^ a.2) + p ^ pivot.1 * q ^ pivot.2

private def UnitGap.support {p q : ℕ} (g : UnitGap p q) : Finset (ℤ × ℤ) :=
  (g.large ∪ g.small).image fun a ↦
    ((a.1 : ℤ) - g.pivot.1, (a.2 : ℤ) - g.pivot.2)

private theorem exists_scaled_unit_gap (p q d : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 0 < d) :
    ∃ g : UnitGap p q, (d ∣ g.pivot.1 ∧ d ∣ g.pivot.2) ∧
      ∀ a ∈ g.large ∪ g.small, d ∣ a.1 ∧ d ∣ a.2 := by
  have hP : 2 ≤ p ^ d := hp.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ p) (by omega : 1 ≤ d))
  have hQ : 2 ≤ q ^ d := hq.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ q) (by omega : 1 ≤ d))
  obtain ⟨F, Y, u, hsep, _, _, houtside, hsum⟩ := exists_unit_difference (p ^ d) (q ^ d) hP hQ
  let e := scaledExponents d hd
  have hunion : F.map e ∪ Y.map e = (F ∪ Y).map e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨a, Or.inl ha, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
    · rintro ⟨a, ha | ha, rfl⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, ha, rfl⟩
  have hs : Disjoint (F.map e) (Y.map e) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, he⟩ := Finset.mem_map.mp hy
    exact Finset.disjoint_left.mp hsep ha (e.injective he ▸ hb)
  refine ⟨⟨F.map e, Y.map e, e u, hs, ?_, ?_⟩, ?_, ?_⟩
  · rw [hunion]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    rcases houtside b hb with h | h
    · exact Or.inl (Nat.mul_lt_mul_of_pos_left h hd)
    · exact Or.inr (Nat.mul_lt_mul_of_pos_left h hd)
  · simp only [Finset.sum_map]
    change (∑ a ∈ F, p ^ (d * a.1) * q ^ (d * a.2)) =
      (∑ a ∈ Y, p ^ (d * a.1) * q ^ (d * a.2)) + p ^ (d * u.1) * q ^ (d * u.2)
    simpa only [pow_mul] using hsum
  · exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rw [hunion]
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩

-- A new exponent scale avoids the finitely many offsets used by earlier exchanges.
private theorem exists_even_gap_avoiding {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (st : Finset (ℤ × ℤ)) :
    ∃ g : UnitGap p q, Disjoint g.support st ∧ 2 ∣ g.pivot.2 ∧
      ∀ a ∈ g.large ∪ g.small, 2 ∣ a.2 := by
  let mag (z : ℤ × ℤ) := z.1.natAbs + z.2.natAbs
  let d := 2 * (st.sup mag + 1)
  have hd : 0 < d := by dsimp [d]; omega
  have h₂ : 2 ∣ d := dvd_mul_right _ _
  obtain ⟨g, hg, hs⟩ := exists_scaled_unit_gap p q d hp hq hd
  refine ⟨g, ?_, h₂.trans hg.2, fun a ha ↦ h₂.trans (hs a ha).2⟩
  rw [Finset.disjoint_left]
  intro a ha ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  have hm : ((u.1 : ℤ) - g.pivot.1).natAbs + ((u.2 : ℤ) - g.pivot.2).natAbs ≤ st.sup mag :=
    Finset.le_sup (f := mag) ht
  have hdlt : st.sup mag < d := by
    change st.sup mag < 2 * (st.sup mag + 1)
    omega
  have h₁ : ((u.1 : ℤ) - g.pivot.1).natAbs < d :=
    (Nat.le_add_right _ _).trans_lt (hm.trans_lt hdlt)
  have h₂' : ((u.2 : ℤ) - g.pivot.2).natAbs < d :=
    (Nat.le_add_left _ _).trans_lt (hm.trans_lt hdlt)
  have lift {n : ℕ} (h : d ∣ n) : (d : ℤ) ∣ (n : ℤ) := by exact_mod_cast h
  have z₁ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_sub (lift (hs u hu).1) (lift hg.1))
    (by rwa [Int.natAbs_natCast])
  have z₂ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_sub (lift (hs u hu).2) (lift hg.2))
    (by rwa [Int.natAbs_natCast])
  rcases g.outside u hu with h | h <;> omega

private theorem exists_even_gaps {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    ∃ g : Fin n → UnitGap p q,
      (∀ i, 2 ∣ (g i).pivot.2 ∧ ∀ a ∈ (g i).large ∪ (g i).small, 2 ∣ a.2) ∧
      Pairwise (fun i j ↦ Disjoint (g i).support (g j).support) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨g, hg, hsep⟩ := ih
    let st := Finset.univ.biUnion fun i : Fin n ↦ (g i).support
    obtain ⟨u, hu, hpiv, heven⟩ := exists_even_gap_avoiding hp hq st
    have hdis (i : Fin n) : Disjoint u.support (g i).support := by
      apply hu.mono_right
      intro z hz
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩
    refine ⟨Fin.cases u g, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cases_zero] using And.intro hpiv heven
      | succ i => simpa only [Fin.cases_succ] using hg i
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => simpa only [Fin.cases_zero, Fin.cases_succ] using hdis j
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa only [Fin.cases_zero, Fin.cases_succ] using (hdis i).symm
        | succ j =>
          simpa only [Fin.cases_succ] using hsep (fun h ↦ hij (congrArg Fin.succ h))


private def shiftExponents (A B : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun a := (A + a.1, B + a.2)
  inj' := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change A + a.1 = A + b.1 at h₁
    change B + a.2 = B + b.2 at h₂
    exact Prod.ext (by omega) (by omega)

private def UnitGap.shift {p q : ℕ} (g : UnitGap p q) (A B : ℕ)
    (s : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  s.map (shiftExponents (A - g.pivot.1) (B - g.pivot.2))

private theorem UnitGap.shift_support {p q A B : ℕ} (g : UnitGap p q)
    (hA : g.pivot.1 ≤ A) (hB : g.pivot.2 ≤ B) {s : Finset (ℕ × ℕ)}
    (hs : s ⊆ g.large ∪ g.small) {x : ℕ × ℕ} (hx : x ∈ g.shift A B s) :
    ((x.1 : ℤ) - A, (x.2 : ℤ) - B) ∈ g.support := by
  obtain ⟨a, ha, eq⟩ := Finset.mem_map.mp hx
  have eq₁ : A - g.pivot.1 + a.1 = x.1 := congrArg Prod.fst eq
  have eq₂ : B - g.pivot.2 + a.2 = x.2 := congrArg Prod.snd eq
  exact Finset.mem_image.mpr ⟨a, hs ha, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

private theorem UnitGap.shift_outside {p q A B : ℕ} (g : UnitGap p q)
    (hA : g.pivot.1 ≤ A) (hB : g.pivot.2 ≤ B) {s : Finset (ℕ × ℕ)}
    (hs : s ⊆ g.large ∪ g.small) {x : ℕ × ℕ} (hx : x ∈ g.shift A B s) :
    x.1 < A ∨ x.2 < B := by
  obtain ⟨a, ha, eq⟩ := Finset.mem_map.mp hx
  have eq₁ : A - g.pivot.1 + a.1 = x.1 := congrArg Prod.fst eq
  have eq₂ : B - g.pivot.2 + a.2 = x.2 := congrArg Prod.snd eq
  rcases g.outside a (hs ha) with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem UnitGap.shift_even {p q A B : ℕ} (g : UnitGap p q)
    (hB : 2 ∣ B) (hp : 2 ∣ g.pivot.2) {s : Finset (ℕ × ℕ)}
    (hs : ∀ a ∈ s, 2 ∣ a.2) {x : ℕ × ℕ} (hx : x ∈ g.shift A B s) : 2 ∣ x.2 := by
  obtain ⟨a, ha, eq⟩ := Finset.mem_map.mp hx
  have eq₂ : B - g.pivot.2 + a.2 = x.2 := congrArg Prod.snd eq
  rw [← eq₂]
  exact dvd_add (Nat.dvd_sub hB hp) (hs a ha)

private theorem UnitGap.shift_sum {p q A B : ℕ} (g : UnitGap p q) (s : Finset (ℕ × ℕ)) :
    (∑ a ∈ g.shift A B s, p ^ a.1 * q ^ a.2) =
    (p ^ (A - g.pivot.1) * q ^ (B - g.pivot.2)) * ∑ a ∈ s, p ^ a.1 * q ^ a.2 := by
  rw [UnitGap.shift, Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change p ^ (A - g.pivot.1 + a.1) * q ^ (B - g.pivot.2 + a.2) = _
  rw [pow_add, pow_add]
  ring

private theorem UnitGap.shift_sums {p q A B : ℕ} (g : UnitGap p q)
    (hA : g.pivot.1 ≤ A) (hB : g.pivot.2 ≤ B) :
    (∑ a ∈ g.shift A B g.large, p ^ a.1 * q ^ a.2) =
    (∑ a ∈ g.shift A B g.small, p ^ a.1 * q ^ a.2) + p ^ A * q ^ B := by
  rw [g.shift_sum g.large, g.shift_sum g.small, g.sums, mul_add]
  congr 1
  calc
    (p ^ (A - g.pivot.1) * q ^ (B - g.pivot.2)) * (p ^ g.pivot.1 * q ^ g.pivot.2) =
        (p ^ (A - g.pivot.1) * p ^ g.pivot.1) * (q ^ (B - g.pivot.2) * q ^ g.pivot.2) := by ring
    _ = p ^ A * q ^ B := by rw [← pow_add, ← pow_add, Nat.sub_add_cancel hA, Nat.sub_add_cancel hB]


/-- A bound on the gap between a term and the sum of the smaller terms controls
    how far the finite subset sums can lie below an integer in their range. -/
private theorem approximate_subset_sum_aux (C m : ℕ) :
    ∀ s : Finset ℕ, s.card ≤ m →
    (∀ x ∈ s, x ≤ (∑ y ∈ s.filter (· < x), y) + C) →
    ∀ n ≤ (∑ y ∈ s, y), ∃ u ⊆ s, (∑ y ∈ u, y) ≤ n ∧ n ≤ (∑ y ∈ u, y) + C := by
  induction m with
  | zero =>
    intro s hc _ n hn
    have he : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    subst s
    have hzero : n = 0 := by simpa using hn
    subst n
    exact ⟨∅, Finset.Subset.rfl, by simp⟩
  | succ m ih =>
    intro s hc hstep n hn
    by_cases hne : s.Nonempty
    · let z := s.max' hne
      let t := s.erase z
      have hzs : z ∈ s := Finset.max'_mem s hne
      have hzt : z ∉ t := by simp [t]
      have hts : t ⊆ s := Finset.erase_subset _ _
      have hct : t.card ≤ m := by
        have h := Finset.card_erase_add_one hzs
        change t.card + 1 = s.card at h
        omega
      have hzmax (x : ℕ) (hx : x ∈ s) : x ≤ z := Finset.le_max' s x hx
      have hfilter : s.filter (· < z) = t := by
        ext y
        change y ∈ s.filter (· < z) ↔ y ∈ s.erase z
        rw [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hy, hyz⟩ ↦ ⟨hyz.ne, hy⟩,
          fun ⟨hyz, hy⟩ ↦ ⟨hy, lt_of_le_of_ne (hzmax y hy) hyz⟩⟩
      have hsmall (x : ℕ) (hx : x ∈ t) : x ≤ (∑ y ∈ t.filter (· < x), y) + C := by
        have heq : t.filter (· < x) = s.filter (· < x) := by
          ext y
          change y ∈ (s.erase z).filter (· < x) ↔ y ∈ s.filter (· < x)
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hy⟩, hyx⟩
            exact ⟨hy, hyx⟩
          · rintro ⟨hy, hyx⟩
            exact ⟨⟨(hyx.trans_le (hzmax x (hts hx))).ne, hy⟩, hyx⟩
        rw [heq]
        exact hstep x (hts hx)
      by_cases hnt : n ≤ (∑ y ∈ t, y)
      · obtain ⟨u, hut, h₁, h₂⟩ := ih t hct hsmall n hnt
        exact ⟨u, hut.trans hts, h₁, h₂⟩
      · by_cases hzn : z ≤ n
        · have hfull : (∑ y ∈ s, y) = z + ∑ y ∈ t, y := by
            rw [← Finset.insert_erase hzs, Finset.sum_insert hzt]
          have hr : n - z ≤ (∑ y ∈ t, y) := by omega
          obtain ⟨u, hut, h₁, h₂⟩ := ih t hct hsmall (n - z) hr
          have hzu : z ∉ u := fun hz ↦ hzt (hut hz)
          refine ⟨insert z u, ?_, ?_⟩
          · intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact hzs
            · exact hts (hut hy)
          · rw [Finset.sum_insert hzu]
            omega
        · have h := hstep z hzs
          rw [hfilter] at h
          exact ⟨t, hts, by omega, by omega⟩
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst s
      have hzero : n = 0 := by simpa using hn
      subst n
      exact ⟨∅, Finset.Subset.rfl, by simp⟩

private theorem approximate_subset_sum (C : ℕ) (s : Finset ℕ)
    (hstep : ∀ x ∈ s, x ≤ (∑ y ∈ s.filter (· < x), y) + C)
    (n : ℕ) (hn : n ≤ (∑ y ∈ s, y)) :
    ∃ u ⊆ s, (∑ y ∈ u, y) ≤ n ∧ n ≤ (∑ y ∈ u, y) + C :=
  approximate_subset_sum_aux C s.card s le_rfl hstep n hn


private def weight (p q : ℕ) (a : ℕ × ℕ) : ℕ := p ^ a.1 * q ^ a.2

private theorem even_approximation {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p.Coprime q) (n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (r : ℕ), (∀ a ∈ s, 2 ∣ a.2) ∧ r ≤ q ^ (2 * p) ∧
      (∑ a ∈ s, weight p q a) + r = n := by
  classical
  by_cases hn : n ≤ q ^ (2 * p)
  · exact ⟨∅, n, by simp, hn, by simp⟩
  obtain ⟨u, hu, h₁, h₂⟩ := approximate_subset_sum (q ^ (2 * p)) (evenBlock p q n)
    (evenBlock_step hp hq hpq) n (evenBlock_le hp hq hpq (by omega))
  have rep (z : {z // z ∈ u}) : ∃ a : ℕ × ℕ, 2 ∣ a.2 ∧ weight p q a = z.1 := by
    obtain ⟨i, j, hz⟩ := evenBlock_mem (hu z.2)
    exact ⟨(i, 2 * j), dvd_mul_right _ _, hz.symm⟩
  let f (z : {z // z ∈ u}) : ℕ × ℕ := (rep z).choose
  have hf (z : {z // z ∈ u}) : weight p q (f z) = z.1 := (rep z).choose_spec.2
  let e : {z // z ∈ u} ↪ (ℕ × ℕ) := ⟨f, by
    intro x y h
    change f x = f y at h
    exact Subtype.ext ((hf x).symm.trans ((congrArg (weight p q) h).trans (hf y)))⟩
  have hs : (∑ a ∈ u.attach.map e, weight p q a) = ∑ z ∈ u, z := by
    rw [Finset.sum_map]
    change (∑ z ∈ u.attach, weight p q (f z)) = ∑ z ∈ u, z
    simp_rw [hf]
    exact Finset.sum_attach u (fun z : ℕ ↦ z)
  refine ⟨u.attach.map e, n - (∑ z ∈ u, z), ?_, by omega, ?_⟩
  · intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
    exact (rep z).choose_spec.1
  · rw [hs]
    omega


private theorem sum_fin_prefix {C r : ℕ} (hr : r ≤ C) (d : ℕ) :
    (∑ i : Fin C, if i.val < r then d else 0) = d * r := by
  let e : Fin r ↪ Fin C := ⟨fun i ↦ ⟨i.val, i.isLt.trans_le hr⟩,
    fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin C ↦ i.val) h)⟩
  have he : (Finset.univ.filter fun i : Fin C ↦ i.val < r) =
      (Finset.univ : Finset (Fin r)).map e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [← Finset.sum_filter, he, Finset.sum_map]
  simp [Nat.mul_comm]

/-- Disjoint translated gap gadgets realize every remainder up to the chosen gap width. -/
private theorem bounded_remainder_gadgets {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (C : ℕ) :
    ∃ A B R : ℕ, 2 ∣ B ∧ ∀ r ≤ C, ∃ s : Finset (ℕ × ℕ),
      (∀ x ∈ s, (x.1 < A ∨ x.2 < B) ∧ 2 ∣ x.2) ∧
      (∑ x ∈ s, weight p q x) = R + (p ^ A * q ^ B) * r := by
  classical
  obtain ⟨g, heven, hsep⟩ := exists_even_gaps hp hq C
  let U : Finset (Fin C) := Finset.univ
  let A := U.sup fun i ↦ (g i).pivot.1
  let B := 2 * U.sup fun i ↦ (g i).pivot.2
  let f (i : Fin C) := ∑ x ∈ (g i).shift A B (g i).small, weight p q x
  have hA (i : Fin C) : (g i).pivot.1 ≤ A :=
    Finset.le_sup (s := U) (f := fun j ↦ (g j).pivot.1) (Finset.mem_univ i)
  have hB (i : Fin C) : (g i).pivot.2 ≤ B := by
    have h : (g i).pivot.2 ≤ U.sup (fun j ↦ (g j).pivot.2) :=
      Finset.le_sup (s := U) (f := fun j ↦ (g j).pivot.2) (Finset.mem_univ i)
    change (g i).pivot.2 ≤ 2 * U.sup (fun j ↦ (g j).pivot.2)
    omega
  have hB_even : 2 ∣ B := dvd_mul_right _ _
  refine ⟨A, B, ∑ i ∈ U, f i, hB_even, ?_⟩
  intro r hr
  let part (i : Fin C) := if i.val < r then (g i).large else (g i).small
  let shifted (i : Fin C) := (g i).shift A B (part i)
  have hpart (i : Fin C) : part i ⊆ (g i).large ∪ (g i).small := by
    change (if i.val < r then (g i).large else (g i).small) ⊆ (g i).large ∪ (g i).small
    split
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have hdis : Set.PairwiseDisjoint (↑U) shifted := by
    intro i _ j _ hij
    change Disjoint (shifted i) (shifted j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact Finset.disjoint_left.mp (hsep hij)
      ((g i).shift_support (hA i) (hB i) (hpart i) hxi)
      ((g j).shift_support (hA j) (hB j) (hpart j) hxj)
  refine ⟨U.biUnion shifted, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨(g i).shift_outside (hA i) (hB i) (hpart i) hi,
      (g i).shift_even hB_even (heven i).1 (fun y hy ↦ (heven i).2 y (hpart i hy)) hi⟩
  · rw [Finset.sum_biUnion hdis]
    calc
      (∑ i ∈ U, ∑ x ∈ shifted i, weight p q x) =
          ∑ i ∈ U, (f i + if i.val < r then p ^ A * q ^ B else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i.val < r
        · simpa only [part, shifted, f, weight, ite_eq_left hi] using (g i).shift_sums (hA i) (hB i)
        · simp [part, shifted, f, hi]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        exact congrArg (fun x ↦ (∑ i ∈ U, f i) + x) (sum_fin_prefix hr _)


private theorem sum_shifted_weights (p q A B : ℕ) (s : Finset (ℕ × ℕ)) :
    (∑ a ∈ s.map (shiftExponents A B), weight p q a) =
      (p ^ A * q ^ B) * ∑ a ∈ s, weight p q a := by
  rw [Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change p ^ (A + a.1) * q ^ (B + a.2) = (p ^ A * q ^ B) * (p ^ a.1 * q ^ a.2)
  rw [pow_add, pow_add]
  ring

/-- An entire progression of shifted sums can be represented using odd second exponents. -/
private theorem odd_progression {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p.Coprime q) :
    ∃ A B R : ℕ, ∀ n : ℕ, ∃ s : Finset (ℕ × ℕ), (∀ a ∈ s, ¬ 2 ∣ a.2) ∧
      (∑ a ∈ s, weight p q a) = R + (p ^ A * q ^ B) * n := by
  obtain ⟨A, B, R, hB, hg⟩ := bounded_remainder_gadgets hp hq (q ^ (2 * p))
  refine ⟨A, B + 1, q * R, ?_⟩
  intro n
  obtain ⟨s, r, he, hr, hs⟩ := even_approximation hp hq hpq n
  obtain ⟨t, ht, hsum⟩ := hg r hr
  let u := s.map (shiftExponents A B)
  have dis : Disjoint u t := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp ha
    have hh := (ht _ hb).1
    change A + z.1 < A ∨ B + z.2 < B at hh
    omega
  have hev : ∀ a ∈ u ∪ t, 2 ∣ a.2 := by
    intro a ha
    rcases Finset.mem_union.mp ha with hau | hat
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hau
      exact dvd_add hB (he z hz)
    · exact (ht _ hat).2
  have htgt : (∑ a ∈ u ∪ t, weight p q a) = R + (p ^ A * q ^ B) * n := by
    rw [Finset.sum_union dis]
    change (∑ a ∈ s.map (shiftExponents A B), weight p q a) +
      (∑ a ∈ t, weight p q a) = _
    rw [sum_shifted_weights, hsum, ← hs]
    ring
  refine ⟨(u ∪ t).map (shiftExponents 0 1), ?_, ?_⟩
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp ha
    have h := hev z hz
    change ¬ 2 ∣ 1 + z.2
    omega
  · rw [sum_shifted_weights, htgt, pow_zero, pow_one, one_mul, pow_succ]
    ring


private theorem exists_pos_pow_modEq_one {a m : ℕ} (hm : 0 < m) (h : a.Coprime m) :
    ∃ d : ℕ, 0 < d ∧ a ^ d ≡ 1 [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime a h
  refine ⟨orderOf u, orderOf_pos u, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_pow, Nat.cast_one, ← ZMod.coe_unitOfCoprime a h]
  change (u : ZMod m) ^ orderOf u = 1
  rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]

/-- Positive exponents for one fixed finite list of powers can supply every residue. -/
private theorem finite_powers_cover_residues {a m : ℕ} (hm : 0 < m) (h : a.Coprime m) :
    ∃ F : Finset ℕ, (∀ i ∈ F, 0 < i) ∧
      ∀ n : ℕ, ∃ S ⊆ F, (∑ i ∈ S, a ^ i) ≡ n [MOD m] := by
  obtain ⟨d, hd, hdmod⟩ := exists_pos_pow_modEq_one hm h
  let e : ℕ ↪ ℕ := ⟨fun i ↦ d * (i + 1), by
    intro i j eq
    change d * (i + 1) = d * (j + 1) at eq
    have hj := Nat.eq_of_mul_eq_mul_left hd eq
    omega⟩
  have hterm (i : ℕ) : a ^ e i ≡ 1 [MOD m] := by
    change a ^ (d * (i + 1)) ≡ 1 [MOD m]
    rw [pow_mul]
    simpa only [one_pow] using hdmod.pow (i + 1)
  have hprefix (k : ℕ) : (∑ i ∈ Finset.range k, a ^ e i) ≡ k [MOD m] := by
    induction k with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using Nat.ModEq.refl 0
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simpa only [Nat.succ_eq_add_one] using ih.add (hterm k)
  refine ⟨(Finset.range m).map e, ?_, ?_⟩
  · intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
    exact Nat.mul_pos hd (by omega)
  · intro n
    refine ⟨(Finset.range (n % m)).map e, ?_, ?_⟩
    · intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_map.mpr ⟨k, Finset.mem_range.mpr
        ((Finset.mem_range.mp hk).trans (Nat.mod_lt _ hm)), rfl⟩
    · rw [Finset.sum_map]
      exact (hprefix (n % m)).trans (Nat.mod_modEq n m)


-- Use the unused even-exponent terms to match the two moduli of the progression.
private theorem progression_to_all_large {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p.Coprime q) (A B R : ℕ)
    (prog : ∀ m : ℕ, ∃ s : Finset (ℕ × ℕ), (∀ x ∈ s, ¬ 2 ∣ x.2) ∧
      (∑ x ∈ s, weight p q x) = R + (p ^ A * q ^ B) * m) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ s : Finset (ℕ × ℕ), (∑ x ∈ s, weight p q x) = n := by
  let P := p ^ A
  let Q := q ^ B
  have hP : 0 < P := pow_pos (by omega) _
  have hQ : 0 < Q := pow_pos (by omega) _
  obtain ⟨L, hLpos, hL⟩ := finite_powers_cover_residues hP ((hpq.symm.pow_left 2).pow_right A)
  obtain ⟨U, _, hU⟩ := finite_powers_cover_residues hQ (hpq.pow_right B)
  let lmax := ∑ i ∈ L, (q ^ 2) ^ i
  let umax := ∑ i ∈ U, p ^ i
  refine ⟨R + lmax + P * umax, ?_⟩
  intro n hn
  obtain ⟨lo, hlo, hloMod⟩ := hL (n - R)
  let l := ∑ i ∈ lo, (q ^ 2) ^ i
  have hl : l ≤ lmax := Finset.sum_le_sum_of_subset_of_nonneg hlo fun _ _ _ ↦ Nat.zero_le _
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add (by omega : l ≤ n - R)).mp hloMod
  have hn₀ : n = R + l + P * k := by change n - R = l + P * k at hk; omega
  have hk₀ : umax ≤ k := Nat.le_of_mul_le_mul_left (by omega) hP
  obtain ⟨hi, hhi, hhiMod⟩ := hU k
  let h := ∑ i ∈ hi, p ^ i
  have hh : h ≤ umax := Finset.sum_le_sum_of_subset_of_nonneg hhi fun _ _ _ ↦ Nat.zero_le _
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_exists_eq_add (hh.trans hk₀)).mp hhiMod
  change k = h + Q * m at hm
  obtain ⟨s, hodd, hs⟩ := prog m
  let le : ℕ ↪ (ℕ × ℕ) := ⟨fun i ↦ (0, 2 * i), by
    intro i j eq
    have e : 2 * i = 2 * j := congrArg Prod.snd eq
    omega⟩
  let he : ℕ ↪ (ℕ × ℕ) := ⟨fun i ↦ (A + i, 0), by
    intro i j eq
    have e : A + i = A + j := congrArg Prod.fst eq
    omega⟩
  let u := lo.map le
  let v := hi.map he
  have hlu : (∑ x ∈ u, weight p q x) = l := by
    change (∑ x ∈ lo.map le, weight p q x) = ∑ i ∈ lo, (q ^ 2) ^ i
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    change p ^ 0 * q ^ (2 * i) = _
    rw [pow_zero, one_mul, pow_mul]
  have hhv : (∑ x ∈ v, weight p q x) = P * h := by
    change (∑ x ∈ hi.map he, weight p q x) = p ^ A * ∑ i ∈ hi, p ^ i
    rw [Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change p ^ (A + i) * q ^ 0 = _
    rw [pow_zero, mul_one, pow_add]
  have huv : Disjoint u v := by
    rw [Finset.disjoint_left]
    intro a hau hav
    obtain ⟨i, hi₀, eq⟩ := Finset.mem_map.mp hau
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hav
    have bad : 2 * i = 0 := congrArg Prod.snd (eq.trans hj.symm)
    have ipos := hLpos i (hlo hi₀)
    omega
  have heven (a : ℕ × ℕ) (ha : a ∈ u ∪ v) : 2 ∣ a.2 := by
    rcases Finset.mem_union.mp ha with hu | hv
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
      exact dvd_mul_right _ _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
      exact dvd_zero _
  have hd : Disjoint s (u ∪ v) := by
    rw [Finset.disjoint_left]
    exact fun x hs₀ hsub ↦ hodd x hs₀ (heven x hsub)
  refine ⟨s ∪ (u ∪ v), ?_⟩
  rw [Finset.sum_union hd, Finset.sum_union huv, hs, hlu, hhv]
  change R + (P * Q) * m + (l + P * h) = n
  calc
    R + (P * Q) * m + (l + P * h) = R + l + P * (h + Q * m) := by ring
    _ = n := by rw [← hm]; exact hn₀.symm

private theorem complete_power_products {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p.Coprime q) : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ S : Finset ℕ, (∀ s ∈ S, ∃ k l : ℕ, s = p ^ k * q ^ l) ∧ ∑ s ∈ S, s = n := by
  obtain ⟨A, B, R, prog⟩ := odd_progression hp hq hpq
  obtain ⟨N, he⟩ := progression_to_all_large hp hq hpq A B R prog
  refine Filter.eventually_atTop.mpr ⟨N, ?_⟩
  intro n hN
  obtain ⟨S, hS⟩ := he n hN
  refine ⟨S.image (weight p q), ?_, ?_⟩
  · intro s h
    rcases Finset.mem_image.mp h with ⟨⟨k, l⟩, _, rfl⟩
    exact ⟨k, l, rfl⟩
  · have hinj : Function.Injective (weight p q) := pow_mul_pow_injective hp hq hpq
    exact (Finset.sum_image (fun _ _ _ _ z ↦ hinj z)).trans hS

/--
Resolved true: Birch proved that for coprime `a, b > 1` every sufficiently large integer is a sum of
distinct numbers `a^k b^l`; erdosproblems.com/246 lists the problem as proved. Source: T. F. Bloom,
Erdős Problems, Problem #246, https://www.erdosproblems.com/246 (status PROVED (LEAN)); resolution:
B. J. Birch, Note on a problem of Erdős, Proc. Cambridge Philos. Soc. 55 (1959), 370-373,
erdosproblems.com/246: proved by Birch [Bi59]; also a consequence of Cassels (1960),
https://doi.org/10.1017/S0305004100034150.
-/
public theorem coprimePowerProductsComplete_holds : coprimePowerProductsComplete := by
  intro a b ha hb hab
  exact complete_power_products ha hb hab

end MathlibExt.NumberTheory.CoprimePowerProductsCompleteErdosProblem246Wanted
