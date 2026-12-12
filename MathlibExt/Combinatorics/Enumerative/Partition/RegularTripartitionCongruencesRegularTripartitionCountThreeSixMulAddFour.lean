/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruences
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesTwo
import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRamanujanPsiPrimeDissection

/-!
# A congruence modulo 6 for 3-regular tripartitions

The number `T_3(6n + 4)` of `3`-regular tripartitions of `6n + 4` is divisible by `6`
(`regularTripartitionCount_three_six_mul_add_four`).

Divisibility by `3` is the case `3(2n + 1) + 1` of `regularTripartitionCount_three_mod_three_nine`.
For divisibility by `2`, work in `(ZMod 2)⟦X⟧` with `A = J(X)`, Jacobi's cube series, and
`B = J(X³)`. Glaisher's theorem gives `G · A = B` for the tripartition series `G`, since
`f_1³ = J(X)`. Pairing the representations `(2s+1)² + 3(2t+1)² = 8n + 4` by a rotation of the
Eisenstein lattice gives `A · B = A⁴ + X · B⁴`. Together these give `G = A² + X · V²` for a power
series `V`, so the coefficient of `X^(2m)` in `G` is that of `X^m` in `J(X)` modulo `2`. It
vanishes for `m = 3n + 2`, which is not a triangular number.

## References

* Mohammed L. Nadji and Moussa Ahmia, *Congruences for `l`-Regular Tripartitions for `l` in
  `{2,3}`*, INTEGERS 24 (2024), Article A86, Corollary 3 (congruence (64)).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

namespace regularTripartitionCount_three_six_mul_add_four

/-! ### Glaisher's product for 3-regular partitions -/

-- By Glaisher's identity the 3-regular series has one factor `1 + X ^ k + X ^ (2k)` per size.
private theorem qEulerProduct_one_mul_threeRegularSeries :
    qEulerProduct 1 * lRegularPartitionSeries ℤ 3 = qEulerProduct 3 := by
  have hparts : HasProd (fun i : ℕ => ∑ j ∈ Finset.range 3, (X : ℤ⟦X⟧) ^ ((i + 1) * j))
      (lRegularPartitionSeries ℤ 3) := by
    have hser : lRegularPartitionSeries ℤ 3 =
        mk fun n => ((Nat.Partition.restricted n (¬ 3 ∣ ·)).card : ℤ) := by
      ext n
      rw [coeff_lRegularPartitionSeries, coeff_mk]
      rfl
    rw [hser]
    simpa only [Nat.Partition.card_restricted_eq_card_countRestricted _ (by decide : 0 < 3)] using
      Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 3) (by decide)
  have hprod := (WithPiTopology.hasProd_one_sub_X_pow ℤ).mul hparts
  rw [qEulerProduct_one, qEulerProduct]
  refine (hprod.congr_fun fun i => ?_).tprod_eq.symm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem threeRegularSeries_cube_mul_jacobi :
    lRegularPartitionSeries ℤ 3 ^ 3 * jacobiCubeSeries =
      expand 3 (by norm_num) jacobiCubeSeries := by
  rw [← pentagonalSeries_pow_three, map_pow, ← qEulerProduct_eq_expand 3 (by norm_num),
    ← qEulerProduct_one, ← qEulerProduct_one_mul_threeRegularSeries, mul_pow, mul_comm]

/-! ### Jacobi's cube series modulo 2 -/

private theorem le_choose_two_succ (s : ℕ) : s ≤ (s + 1).choose 2 := by
  have h := two_mul_choose_two_succ s
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · nlinarith

private theorem eight_mul_choose_two_succ (s : ℕ) : 8 * (s + 1).choose 2 + 1 = (2 * s + 1) ^ 2 := by
  have h := two_mul_choose_two_succ s
  nlinarith

private theorem coeff_jacobi_mod_two (m : ℕ) :
    coeff m (map (Int.castRingHom (ZMod 2)) jacobiCubeSeries) =
      ∑ t ∈ Finset.range (m + 1), if (t + 1).choose 2 = m then (1 : ZMod 2) else 0 := by
  rw [coeff_map, jacobiCubeSeries, coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · have hneg : (-1 : ZMod 2) = 1 := by decide
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp [hneg, htwo]
  · simp

/-- The truncation `∑_{s < N} X^(s(s+1)/2)` of Jacobi's cube series modulo `2`. -/
private noncomputable def jacobiTrunc (N : ℕ) : (ZMod 2)⟦X⟧ :=
  ∑ s ∈ Finset.range N, X ^ (s + 1).choose 2

private theorem coeff_jacobi_eq_trunc {m N : ℕ} (hm : m < N) :
    coeff m (map (Int.castRingHom (ZMod 2)) jacobiCubeSeries) = coeff m (jacobiTrunc N) := by
  rw [coeff_jacobi_mod_two, jacobiTrunc, map_sum]
  simp only [coeff_X_pow]
  rw [Finset.sum_subset (Finset.range_subset_range.mpr (show m + 1 ≤ N by omega))]
  · exact Finset.sum_congr rfl fun s _ => by split_ifs <;> first | rfl | omega
  · intro s hs hs'
    simp only [Finset.mem_range] at hs hs'
    have := le_choose_two_succ s
    rw [ite_eq_right (by omega)]

private theorem coeff_expand_congr {f g : (ZMod 2)⟦X⟧} {n k : ℕ} (hk : k ≠ 0)
    (h : ∀ m ≤ n, coeff m f = coeff m g) :
    ∀ m ≤ n, coeff m (expand k hk f) = coeff m (expand k hk g) := by
  intro m hm
  rw [coeff_expand, coeff_expand]
  split_ifs
  · exact h _ ((Nat.div_le_self _ _).trans hm)
  · rfl

private theorem coeff_mul_congr {f f' g g' : (ZMod 2)⟦X⟧} {n : ℕ}
    (hf : ∀ m ≤ n, coeff m f = coeff m f') (hg : ∀ m ≤ n, coeff m g = coeff m g') :
    coeff n (f * g) = coeff n (f' * g') := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private theorem sq_eq_expand (f : (ZMod 2)⟦X⟧) : f ^ 2 = expand 2 two_ne_zero f := by
  have h := FiniteField.PowerSeries.expand_card f
  simp only [ZMod.card] at h
  exact h.symm

/-! ### The pairing of representations by `x² + 3y²` -/

/-- A rotation of the Eisenstein lattice, acting on pairs `(s, t)` through `x = 2s + 1` and
`y = 2t + 1`; it preserves `x² + 3y²`. -/
private def rot (p : ℕ × ℕ) : ℕ × ℕ :=
  if (p.1 + p.2) % 2 = 0 then
    if 3 * p.2 < p.1 then ((p.1 - 3 * p.2 - 2) / 2, (p.1 + p.2) / 2)
    else ((3 * p.2 - p.1) / 2, (p.1 + p.2) / 2)
  else
    if p.2 < p.1 then ((p.1 + 3 * p.2 + 1) / 2, (p.1 - p.2 - 1) / 2)
    else ((p.1 + 3 * p.2 + 1) / 2, (p.2 - p.1 - 1) / 2)

private theorem rot_rot (p : ℕ × ℕ) : rot (rot p) = p := by
  obtain ⟨s, t⟩ := p
  have step (s' t' : ℕ) (e : rot (s, t) = (s', t')) (h : rot (s', t') = (s, t)) :
      rot (rot (s, t)) = (s, t) := by
    rw [e, h]
  by_cases h₁ : (s + t) % 2 = 0
  · by_cases h₂ : 3 * t < s
    · refine step ((s - 3 * t - 2) / 2) ((s + t) / 2) (by simp [rot, h₁, h₂]) ?_
      simp only [rot]
      split_ifs <;> ext <;> dsimp only <;> omega
    · refine step ((3 * t - s) / 2) ((s + t) / 2) (by simp [rot, h₁, h₂]) ?_
      simp only [rot]
      split_ifs <;> ext <;> dsimp only <;> omega
  · by_cases h₃ : t < s
    · refine step ((s + 3 * t + 1) / 2) ((s - t - 1) / 2) (by simp [rot, h₁, h₃]) ?_
      simp only [rot]
      split_ifs <;> ext <;> dsimp only <;> omega
    · refine step ((s + 3 * t + 1) / 2) ((t - s - 1) / 2) (by simp [rot, h₁, h₃]) ?_
      simp only [rot]
      split_ifs <;> ext <;> dsimp only <;> omega

private theorem rot_eq_self_iff (p : ℕ × ℕ) : rot p = p ↔ p.1 = p.2 ∨ p.1 = 3 * p.2 + 1 := by
  obtain ⟨s, t⟩ := p
  simp only [rot, Prod.ext_iff]
  split_ifs <;> omega

private theorem rot_sq (p : ℕ × ℕ) :
    (2 * (rot p).1 + 1) ^ 2 + 3 * (2 * (rot p).2 + 1) ^ 2 =
      (2 * p.1 + 1) ^ 2 + 3 * (2 * p.2 + 1) ^ 2 := by
  obtain ⟨s, t⟩ := p
  have key (x y : ℕ) (e₁ e₂ : ℤ) (h₁ : (2 * x + 1 : ℤ) = e₁) (h₂ : (2 * y + 1 : ℤ) = e₂)
      (h₃ : e₁ ^ 2 + 3 * e₂ ^ 2 = (2 * s + 1) ^ 2 + 3 * (2 * t + 1) ^ 2) :
      (2 * x + 1) ^ 2 + 3 * (2 * y + 1) ^ 2 = (2 * s + 1) ^ 2 + 3 * (2 * t + 1) ^ 2 := by
    have : ((2 * x + 1) ^ 2 + 3 * (2 * y + 1) ^ 2 : ℤ) =
        (2 * s + 1) ^ 2 + 3 * (2 * t + 1) ^ 2 := by
      rw [h₁, h₂, h₃]
    exact_mod_cast this
  simp only [rot]
  split_ifs
  · exact key _ _ (s - 3 * t - 1) (s + t + 1) (by omega) (by omega) (by ring)
  · exact key _ _ (3 * t - s + 1) (s + t + 1) (by omega) (by omega) (by ring)
  · exact key _ _ (s + 3 * t + 2) (s - t) (by omega) (by omega) (by ring)
  · exact key _ _ (s + 3 * t + 2) (t - s) (by omega) (by omega) (by ring)

private theorem rot_weight (p : ℕ × ℕ) :
    ((rot p).1 + 1).choose 2 + 3 * ((rot p).2 + 1).choose 2 =
      (p.1 + 1).choose 2 + 3 * (p.2 + 1).choose 2 := by
  have h := rot_sq p
  rw [← eight_mul_choose_two_succ, ← eight_mul_choose_two_succ, ← eight_mul_choose_two_succ,
    ← eight_mul_choose_two_succ] at h
  omega

-- Modulo 2 only the fixed points `s = t` and `s = 3t + 1` of the rotation count.
private theorem sum_weight_eq (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1),
        (if n = (s + 1).choose 2 + 3 * (t + 1).choose 2 then (1 : ZMod 2) else 0) =
      ∑ s ∈ Finset.range (n + 1), (if n = 4 * (s + 1).choose 2 then (1 : ZMod 2) else 0) +
        ∑ t ∈ Finset.range (n + 1),
          (if n = 12 * (t + 1).choose 2 + 1 then (1 : ZMod 2) else 0) := by
  set R := Finset.range (n + 1)
  let w : ℕ × ℕ → ℕ := fun p => (p.1 + 1).choose 2 + 3 * (p.2 + 1).choose 2
  have hsplit : ∀ s t : ℕ, (if n = w (s, t) then (1 : ZMod 2) else 0) =
      (if n = w (s, t) ∧ s = t then 1 else 0) + (if n = w (s, t) ∧ s = 3 * t + 1 then 1 else 0) +
        (if n = w (s, t) ∧ ¬ (s = t ∨ s = 3 * t + 1) then 1 else 0) := by
    intro s t
    by_cases h₁ : s = t <;> by_cases h₂ : s = 3 * t + 1 <;> by_cases h : n = w (s, t) <;>
      simp [h, h₁, h₂] <;> omega
  have hdiag : ∑ s ∈ R, ∑ t ∈ R, (if n = w (s, t) ∧ s = t then (1 : ZMod 2) else 0) =
      ∑ s ∈ R, (if n = 4 * (s + 1).choose 2 then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_eq_single s]
    · simp only [w, and_true]
      congr 1
      apply propext
      omega
    · intro t _ hts
      rw [ite_eq_right (by omega)]
    · intro h
      exact absurd hs h
  have hthird : ∑ s ∈ R, ∑ t ∈ R, (if n = w (s, t) ∧ s = 3 * t + 1 then (1 : ZMod 2) else 0) =
      ∑ t ∈ R, (if n = 12 * (t + 1).choose 2 + 1 then (1 : ZMod 2) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hw : w (3 * t + 1, t) = 12 * (t + 1).choose 2 + 1 := by
      have h₁ := two_mul_choose_two_succ (3 * t + 1)
      have h₂ := two_mul_choose_two_succ t
      simp only [w]
      nlinarith
    rw [Finset.sum_eq_single (3 * t + 1)]
    · simp only [and_true, hw]
    · intro s _ hs
      rw [ite_eq_right (by omega)]
    · intro h
      have hle := le_choose_two_succ (3 * t + 1)
      simp only [R, Finset.mem_range] at h
      rw [ite_eq_right]
      rintro ⟨hn, -⟩
      simp only [w] at hn
      omega
  have hrest : ∑ s ∈ R, ∑ t ∈ R,
      (if n = w (s, t) ∧ ¬ (s = t ∨ s = 3 * t + 1) then (1 : ZMod 2) else 0) = 0 := by
    rw [← Finset.sum_product' (f := fun s t =>
      if n = w (s, t) ∧ ¬ (s = t ∨ s = 3 * t + 1) then (1 : ZMod 2) else 0)]
    rw [← Finset.sum_filter]
    refine Finset.sum_involution (fun p _ => rot p) (fun _ _ => by decide) ?_ ?_
      (fun p _ => rot_rot p)
    · intro p hp _ h
      simp only [Finset.mem_filter] at hp
      exact hp.2.2 ((rot_eq_self_iff p).mp h)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, R, Finset.mem_range] at hp ⊢
      have hw := rot_weight p
      have h₁ := le_choose_two_succ (rot p).1
      have h₂ := le_choose_two_succ (rot p).2
      have hfix : ¬ ((rot p).1 = (rot p).2 ∨ (rot p).1 = 3 * (rot p).2 + 1) := by
        rw [← rot_eq_self_iff]
        intro h
        rw [rot_rot] at h
        exact hp.2.2 ((rot_eq_self_iff p).mp h.symm)
      simp only [w] at hp ⊢
      refine ⟨⟨by omega, by omega⟩, by omega, hfix⟩
  simp only [show ∀ s t, (s + 1).choose 2 + 3 * (t + 1).choose 2 = w (s, t) from fun _ _ => rfl,
    hsplit, Finset.sum_add_distrib, hdiag, hthird, hrest, add_zero]

/-! ### The identity `A · B = A⁴ + X · B⁴` modulo 2 -/

private theorem jacobi_mul_expand_three :
    map (Int.castRingHom (ZMod 2)) jacobiCubeSeries *
        expand 3 (by norm_num) (map (Int.castRingHom (ZMod 2)) jacobiCubeSeries) =
      map (Int.castRingHom (ZMod 2)) jacobiCubeSeries ^ 4 +
        X * expand 3 (by norm_num) (map (Int.castRingHom (ZMod 2)) jacobiCubeSeries) ^ 4 := by
  set A := map (Int.castRingHom (ZMod 2)) jacobiCubeSeries
  have h4 (f : (ZMod 2)⟦X⟧) : f ^ 4 = expand 2 two_ne_zero (expand 2 two_ne_zero f) := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, sq_eq_expand, sq_eq_expand]
  rw [h4, h4]
  ext n
  set P := jacobiTrunc (n + 1)
  have hA : ∀ m ≤ n, coeff m A = coeff m P := fun m hm => coeff_jacobi_eq_trunc (by omega)
  have hX : ∀ m ≤ n, coeff m (X : (ZMod 2)⟦X⟧) = coeff m X := fun _ _ => rfl
  have hlhs : coeff n (A * expand 3 (by norm_num) A) = coeff n (P * expand 3 (by norm_num) P) :=
    coeff_mul_congr hA (coeff_expand_congr _ hA)
  have hrhs : coeff n (expand 2 two_ne_zero (expand 2 two_ne_zero A) +
      X * expand 2 two_ne_zero (expand 2 two_ne_zero (expand 3 (by norm_num) A))) =
      coeff n (expand 2 two_ne_zero (expand 2 two_ne_zero P) +
        X * expand 2 two_ne_zero (expand 2 two_ne_zero (expand 3 (by norm_num) P))) := by
    rw [map_add, map_add, coeff_expand_congr _ (coeff_expand_congr _ hA) n le_rfl,
      coeff_mul_congr hX (coeff_expand_congr _ (coeff_expand_congr _ (coeff_expand_congr _ hA)))]
  rw [hlhs, hrhs]
  simp only [P, jacobiTrunc, map_add, map_sum, map_pow, expand_X, Finset.sum_mul, Finset.mul_sum,
    ← pow_mul, ← pow_add, ← pow_succ', coeff_X_pow]
  rw [Finset.sum_comm, sum_weight_eq n]
  congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_ <;> congr 1 <;> apply propext <;> omega

/-! ### Even coefficients of the tripartition series modulo 2 -/

-- With `K = A · B` a unit, `K² · (G - A²) = X · B⁶`, so `G - A²` is `X` times a square.
private theorem coeff_two_mul_eq {G A B : (ZMod 2)⟦X⟧} (hA : constantCoeff A = 1)
    (hB : constantCoeff B = 1) (h₁ : G * A = B) (h₂ : A * B = A ^ 4 + X * B ^ 4) (m : ℕ) :
    coeff (2 * m) G = coeff m A := by
  have hK : IsUnit (A * B) := by
    rw [isUnit_iff_constantCoeff, map_mul, hA, hB, mul_one]
    exact isUnit_one
  obtain ⟨w, hw⟩ := hK.exists_right_inv
  have hG : G = A ^ 2 + X * (B ^ 3 * w) ^ 2 := by
    apply (hK.pow 2).mul_left_cancel
    linear_combination (A * B ^ 2) * h₁ + B ^ 2 * h₂ - X * B ^ 6 * (A * B * w + 1) * hw
  rw [hG, map_add, sq_eq_expand, sq_eq_expand, coeff_expand_mul]
  rcases m with _ | k
  · simp
  · have hodd : ¬ 2 ∣ 2 * k + 1 := by omega
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, coeff_succ_X_mul,
      coeff_expand_of_not_dvd (h := hodd), add_zero]

private theorem coeff_tripartition_mod_two (k : ℕ) :
    coeff k (map (Int.castRingHom (ZMod 2)) (lRegularPartitionSeries ℤ 3 ^ 3)) =
      (regularTripartitionCount 3 k : ZMod 2) := by
  rw [coeff_map, coeff_lRegularPartitionSeries_pow,
    regularTripartitionCount_eq_tripleRegularPartitionCount, tripleRegularPartitionCount]
  exact map_natCast _ _

private theorem not_choose_two_eq (t n : ℕ) : (t + 1).choose 2 ≠ 3 * n + 2 := by
  intro ht
  have h := two_mul_choose_two_succ t
  rw [ht] at h
  have hm := congrArg (· % 3) h
  rw [Nat.mul_mod t (t + 1), Nat.add_mod t 1] at hm
  have hr : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] at hm <;> omega

private theorem two_dvd_regularTripartitionCount (n : ℕ) :
    2 ∣ regularTripartitionCount 3 (6 * n + 4) := by
  set A := map (Int.castRingHom (ZMod 2)) jacobiCubeSeries
  have hA : constantCoeff A = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_jacobi_mod_two, Finset.sum_range_one]
    simp
  have h₁ : map (Int.castRingHom (ZMod 2)) (lRegularPartitionSeries ℤ 3 ^ 3) * A =
      expand 3 (by norm_num) A := by
    rw [← map_mul, threeRegularSeries_cube_mul_jacobi, map_expand]
  have hc := coeff_two_mul_eq hA (by rw [constantCoeff_expand, hA]) h₁ jacobi_mul_expand_three
    (3 * n + 2)
  rw [coeff_tripartition_mod_two, show 2 * (3 * n + 2) = 6 * n + 4 by ring,
    coeff_jacobi_mod_two] at hc
  rw [← ZMod.natCast_eq_zero_iff, hc]
  exact Finset.sum_eq_zero fun t _ => ite_eq_right (not_choose_two_eq t n)

end regularTripartitionCount_three_six_mul_add_four

@[expose] public section

open regularTripartitionCount_three_six_mul_add_four in
/-- **A congruence modulo 6 for 3-regular tripartitions.** Let $T_3(m)$ be the number of
$3$-regular tripartitions of $m$. For every natural number $n$, $6 \mid T_3(6n + 4)$.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Corollary 3 (congruence (64)). -/
public theorem regularTripartitionCount_three_six_mul_add_four (n : ℕ) :
    6 ∣ regularTripartitionCount 3 (6 * n + 4) := by
  have h₃ := (regularTripartitionCount_three_mod_three_nine (2 * n + 1)).1
  rw [show 3 * (2 * n + 1) + 1 = 6 * n + 4 by ring] at h₃
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
    (two_dvd_regularTripartitionCount n) h₃

end

end MetaMathlibExt
