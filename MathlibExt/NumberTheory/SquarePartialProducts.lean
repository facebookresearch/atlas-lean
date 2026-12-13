/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many square partial products

We use blocks of products of a fixed number of distinct small primes. Grouping the products
in increasing order keeps the resulting square prefixes in the same increasing sequence.

## References

* H. M. Bui, K. Pratt and A. Zaharescu, [*A problem of Erdős–Graham–Granville–Selfridge on
  integral points on hyperelliptic curves*](https://arxiv.org/abs/2211.12467), Math. Proc. Cambridge Philos. Soc. (2024), 309–323,
  Lemma 4.2 (parity of prime exponents).
* T. Tao, [*A result of Bui–Pratt–Zaharescu, and Erdős problem #437*](https://terrytao.wordpress.com/2024/08/09/a-result-of-bui-pratt-zaharescu-and-erdos-problem-437/) (2024), Theorem 3
  and the ordered-block argument in its proof. We need only the power-saving formulation.
* UnsolvedMath Contributors, record UM-30006868 (`EP-437`), ulamai/UnsolvedMath v1.8.0, CC BY 4.0;
  T. F. Bloom, [Erdős Problems, Problem 437](https://www.erdosproblems.com/437).
-/

namespace MathlibExt.NumberTheory.SquarePartialProductsErdosProblem437Wanted

/-- The number of partial products `a 0, a 0 * a 1, …, a 0 * ⋯ * a (k - 1)` that are perfect
squares. -/
@[expose] public def squarePartialProductCount (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun j => IsSquare (∏ i ∈ Finset.range (j + 1), a i)).card

/-- Erdős Problem 437: for every `ε > 0` and all large `x`, some `1 ≤ a₁ < ⋯ < a_k ≤ x` have more
than `x ^ (1 - ε)` partial products `a₁ ⋯ a_j` that are perfect squares. -/
@[expose] public def manySquarePartialProducts : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop, ∃ k : ℕ, ∃ a : ℕ → ℕ,
    StrictMonoOn a (Set.Iio k) ∧ (∀ i < k, 1 ≤ a i ∧ a i ≤ x) ∧
      (x : ℝ) ^ (1 - ε) < squarePartialProductCount a k


open Finset Filter
open scoped symmDiff

private def paritySet (P s : Finset ℕ) := P.filter fun p => (∑ n ∈ s, n.factorization p) % 2 = 1

-- Distinct subsets with the same parity pattern give a nonempty square subproduct.
private theorem square_subset {P T : Finset ℕ} (hcard : P.card < T.card)
    (hpos : ∀ n ∈ T, n ≠ 0) (hs : ∀ n ∈ T, n.primeFactors ⊆ P) :
    ∃ u ⊆ T, u.Nonempty ∧ IsSquare (∏ n ∈ u, n) := by
  classical
  have hsize : P.powerset.card < T.powerset.card := by simpa using
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hcard)
  obtain ⟨a, ha, b, hb, hab, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hsize
    (f := paritySet P) (fun s _ => mem_powerset.mpr (filter_subset _ _))
  have haT := mem_powerset.mp ha
  have hbT := mem_powerset.mp hb
  have hsub : a ∆ b ⊆ T := by intro n hn; simp_all [Finset.mem_symmDiff]; aesop
  refine ⟨a ∆ b, hsub, symmDiff_nonempty.mpr hab, Nat.isSquare_iff_even_factorization.mpr ?_⟩
  intro p hp
  rw [Nat.factorization_prod_apply (fun n hn => hpos n (hsub hn))]
  by_cases hP : p ∈ P
  · have hh : p ∈ paritySet P a ↔ p ∈ paritySet P b := by rw [he]
    simp [paritySet, hP] at hh
    have h₁ := sum_sdiff (f := fun n : ℕ => n.factorization p)
      (inter_subset_left (s₁ := a) (s₂ := b))
    have h₂ := sum_sdiff (f := fun n : ℕ => n.factorization p)
      (inter_subset_right (s₁ := a) (s₂ := b))
    rw [show a ∆ b = (a \ b) ∪ (b \ a) from rfl,
      sum_union (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1)]
    simp only [sdiff_inter_self_left, sdiff_inter_self_right] at h₁ h₂
    exact Nat.even_iff.mpr (by omega)
  · have hz (n : ℕ) (hn : n ∈ a ∆ b) : n.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => hP (hs n (hsub hn)
        (Nat.mem_primeFactors.mpr ⟨hp, h, hpos n (hsub hn)⟩)))
    simp [sum_eq_zero hz]

private def sortedAt (s : Finset ℕ) (i : ℕ) :=
  if h : i < s.card then s.orderEmbOfFin rfl ⟨i, h⟩ else 0

private theorem sortedAt_mem {s : Finset ℕ} {i : ℕ} (hi : i < s.card) : sortedAt s i ∈ s := by
  simp [sortedAt, hi]

private theorem sortedAt_lt {s : Finset ℕ} {i j : ℕ} (hj : j < s.card) (hij : i < j) :
    sortedAt s i < sortedAt s j := by
  simp only [sortedAt, dite_eq_left (hij.trans hj), dite_eq_left hj]
  exact (s.orderEmbOfFin rfl).strictMono hij

private theorem sortedAt_surj {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    ∃ j < s.card, sortedAt s j = x := by
  obtain ⟨j, hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨x, hx⟩
  exact ⟨j, j.isLt, by simpa [sortedAt, j.isLt] using congrArg Subtype.val hj⟩

-- Mark the terminal element of each chosen square prefix, before enumerating it by rank.
private def marked (s : Finset ℕ) : Finset ℕ :=
  s.filter fun z => IsSquare (∏ n ∈ s.filter (· ≤ z), n)

private theorem marked_append {s t : Finset ℕ} (ht : t.Nonempty)
    (hsq : IsSquare (∏ n ∈ s, n)) (htq : IsSquare (∏ n ∈ t, n))
    (hsep : ∀ a ∈ s, ∀ b ∈ t, a < b) :
    IsSquare (∏ n ∈ s ∪ t, n) ∧ (marked s).card + 1 ≤ (marked (s ∪ t)).card := by
  classical
  have hdis : Disjoint s t := disjoint_left.mpr fun x hx hx' => (hsep x hx x hx').false
  have hu : IsSquare (∏ n ∈ s ∪ t, n) := by rw [prod_union hdis]; exact hsq.mul htq
  refine ⟨hu, ?_⟩
  let z := t.max' ht
  have hz : z ∈ t := t.max'_mem ht
  have hz' : z ∉ marked s := fun h => (hsep _ (mem_filter.mp h).1 _ hz).false
  rw [← card_insert_of_notMem hz']
  apply card_le_card
  refine insert_subset ?_ ?_
  · apply mem_filter.mpr; refine ⟨mem_union_right _ hz, ?_⟩
    rw [filter_eq_self.mpr]
    · exact hu
    · intro a ha
      rcases mem_union.mp ha with h | h
      · exact (hsep a h z hz).le
      · exact t.le_max' a h
  · intro a ha
    obtain ⟨has, hm⟩ := mem_filter.mp ha
    apply mem_filter.mpr; refine ⟨mem_union_left _ has, ?_⟩
    have ht' : t.filter (· ≤ a) = ∅ := filter_eq_empty_iff.mpr fun b hb => (hsep a has b hb).not_ge
    simpa [filter_union, ht'] using hm

private theorem collect {P T : Finset ℕ} (hpos : ∀ n ∈ T, n ≠ 0)
    (hs : ∀ n ∈ T, n.primeFactors ⊆ P) (b : ℕ) (hb : b * (P.card + 1) ≤ T.card) :
    ∃ s : Finset ℕ, (∀ x ∈ s, ∃ j < b * (P.card + 1), sortedAt T j = x) ∧
      IsSquare (∏ n ∈ s, n) ∧ b ≤ (marked s).card := by
  classical
  induction b with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ b ih =>
    let o := b * (P.card + 1)
    have he : o + (P.card + 1) ≤ T.card := by simpa [o, Nat.succ_mul] using hb
    obtain ⟨s, hprev, hsq, hcnt⟩ := ih (by change o ≤ _; omega)
    let w := (Ico o (o + (P.card + 1))).image (sortedAt T)
    have hw : ∀ x ∈ w, ∃ j, o ≤ j ∧ j < o + (P.card + 1) ∧ sortedAt T j = x := by
      intro x hx; obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact ⟨j, (mem_Ico.mp hj).1, (mem_Ico.mp hj).2, rfl⟩
    have hwT : w ⊆ T := by
      intro x hx; obtain ⟨j, _, hj, rfl⟩ := hw x hx; exact sortedAt_mem (hj.trans_le he)
    have hwi : Set.InjOn (sortedAt T) ↑(Ico o (o + (P.card + 1))) := by
      intro i hi j hj hij
      have h₁ := (mem_Ico.mp hi).2.trans_le he
      have h₂ := (mem_Ico.mp hj).2.trans_le he
      rcases lt_trichotomy i j with h | h | h
      · exact ((sortedAt_lt h₂ h).ne hij).elim
      · exact h
      · exact ((sortedAt_lt h₁ h).ne hij.symm).elim
    have hwcard : P.card < w.card := by simp [w, card_image_of_injOn hwi, Nat.card_Ico]
    obtain ⟨t, htw, ht, htq⟩ := square_subset hwcard (fun _ h => hpos _ (hwT h))
      (fun _ h => hs _ (hwT h))
    have hsep : ∀ x ∈ s, ∀ y ∈ t, x < y := by
      intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := hprev x hx
      obtain ⟨j, hlo, hhi, rfl⟩ := hw y (htw hy)
      exact sortedAt_lt (hhi.trans_le he) (hi.trans_le hlo)
    obtain ⟨hu, hc⟩ := marked_append ht hsq htq hsep
    refine ⟨s ∪ t, ?_, hu, by omega⟩
    intro x hx; rw [Nat.succ_mul]
    rcases mem_union.mp hx with h | h
    · obtain ⟨i, hi, rfl⟩ := hprev x h; exact ⟨i, by omega, rfl⟩
    · obtain ⟨j, _, hj, rfl⟩ := hw x (htw h); exact ⟨j, hj, rfl⟩

private theorem marked_le_count (s : Finset ℕ) :
    (marked s).card ≤ squarePartialProductCount (sortedAt s) s.card := by
  classical
  let good := (range s.card).filter fun j => IsSquare (∏ i ∈ range (j + 1), sortedAt s i)
  change _ ≤ good.card
  apply le_trans (card_le_card (t := good.image (sortedAt s)) ?_) card_image_le
  intro x hx
  obtain ⟨hxs, hsq⟩ := mem_filter.mp hx
  obtain ⟨j, hj, rfl⟩ := sortedAt_surj hxs
  refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, ?_⟩, rfl⟩
  have he : (range (j + 1)).image (sortedAt s) = s.filter (· ≤ sortedAt s j) := by
    ext z; constructor
    · rintro hz; obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have hij : i ≤ j := by simpa using hi
      refine mem_filter.mpr ⟨sortedAt_mem (hij.trans_lt hj), ?_⟩
      rcases hij.lt_or_eq with h | rfl
      · exact (sortedAt_lt hj h).le
      · rfl
    · intro hz; obtain ⟨hzs, hle⟩ := mem_filter.mp hz
      obtain ⟨i, hi, rfl⟩ := sortedAt_surj hzs
      exact mem_image.mpr ⟨i, mem_range.mpr (by
        by_contra! hh
        exact (sortedAt_lt hi hh).not_ge hle), rfl⟩
  rw [← he, prod_image] at hsq
  · exact hsq
  · intro i hi l hl hh
    have h₁ : i < s.card := (show i ≤ j by simpa using hi).trans_lt hj
    have h₂ : l < s.card := (show l ≤ j by simpa using hl).trans_lt hj
    rcases lt_trichotomy i l with h | rfl | h
    · exact ((sortedAt_lt h₂ h).ne hh).elim
    · rfl
    · exact ((sortedAt_lt h₁ h).ne hh.symm).elim

-- All products of h distinct primes up to y are y-smooth and bounded by y ^ h.
private theorem finite_construction (y h b : ℕ)
    (hb : b * (y.primesLE.card + 1) ≤ y.primesLE.card.choose h) :
    ∃ k a, StrictMonoOn a (Set.Iio k) ∧ (∀ i < k, 1 ≤ a i ∧ a i ≤ y ^ h) ∧
      b ≤ squarePartialProductCount a k := by
  classical
  let P := y.primesLE
  let val := fun s : Finset ℕ => ∏ p ∈ s, p
  let T := (P.powersetCard h).image val
  have hfac (s : Finset ℕ) (hs : s ⊆ P) : (val s).primeFactors = s :=
    Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primesLE (hs hp))
  have hcard : T.card = P.card.choose h := by
    change ((P.powersetCard h).image val).card = _
    rw [card_image_of_injOn, card_powersetCard]
    intro s hs t ht he
    rw [← hfac s (mem_powersetCard.mp hs).1, he, hfac t (mem_powersetCard.mp ht).1]
  have hdata (n : ℕ) (hn : n ∈ T) : 0 < n ∧ n ≤ y ^ h ∧ n.primeFactors ⊆ P := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hn
    obtain ⟨hsP, hsc⟩ := mem_powersetCard.mp hs
    refine ⟨prod_pos (fun _ hp => (Nat.prime_of_mem_primesLE (hsP hp)).pos), ?_,
      by simpa only [hfac s hsP] using hsP⟩
    rw [← hsc]; exact prod_le_pow_card _ _ _ (fun _ hp => Nat.le_of_mem_primesLE (hsP hp))
  obtain ⟨s, hsub, _, hc⟩ := collect (P := P) (T := T) (fun n hn => (hdata n hn).1.ne')
    (fun n hn => (hdata n hn).2.2) b (hcard.symm ▸ hb)
  refine ⟨s.card, sortedAt s, fun _ _ _ hj hij => sortedAt_lt hj hij, ?_,
    hc.trans (marked_le_count s)⟩
  intro i hi
  obtain ⟨j, hj, he⟩ := hsub _ (sortedAt_mem hi)
  rw [← he]
  have hdata' := hdata _ (sortedAt_mem (hj.trans_le (hcard.symm ▸ hb)))
  exact ⟨hdata'.1, hdata'.2.1⟩

-- A coarse Chebyshev estimate suffices: log u grows more slowly than u.
private theorem eventually_many_primes (t : ℕ) :
    ∀ᶠ u : ℕ in atTop, 2 * u ^ t ≤ (u ^ (t + 1)).primesLE.card := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (0 : ℝ) < Real.log 2 / (2 * (t + 1 : ℕ)) := by positivity
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.bound hc)
  filter_upwards [eventually_ge_atTop 4, hlog] with u hu hl
  have hu' : (1 : ℝ) < u := by exact_mod_cast (show 1 < u by omega)
  have h₄ : 4 ≤ u ^ (t + 1) := hu.trans (Nat.le_self_pow (by omega) _)
  have hpi := Chebyshev.pi_ge_of_four_le h₄
  rw [Nat.cast_pow, Real.log_pow] at hpi
  rw [Nat.primesLE_card_eq_primeCounting]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu'.le), id_eq,
    abs_of_nonneg (Nat.cast_nonneg u : (0 : ℝ) ≤ u), Nat.cast_add, Nat.cast_one] at hl
  have hscale : 2 * ((t : ℝ) + 1) * Real.log u ≤ Real.log 2 * u := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (t + 1))).mp
      (show Real.log u ≤ (Real.log 2 * u) / (2 * (t + 1)) by convert hl using 1; ring)
    linarith
  have hub : (2 : ℝ) * (u : ℝ) ^ t ≤ (u : ℝ) ^ (t + 1) * Real.log 2 /
      ((t + 1 : ℕ) * Real.log u) := by
    apply (le_div_iff₀ (mul_pos (by positivity) (Real.log_pos hu'))).mpr
    push_cast
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (u : ℝ) ^ t)]
  exact_mod_cast hub.trans hpi

-- With K=r + 4, take y=u ^ K. At least u ^ (K * (r + 1) + 2) disjoint consecutive blocks fit.
private theorem enough_blocks (r u : ℕ) (hu : 4 ≤ u) (hk : r + 4 ≤ u)
    (hf : (r + 4).factorial ≤ u)
    (hp : 2 * u ^ (r + 3) ≤ (u ^ (r + 4)).primesLE.card) :
    u ^ ((r + 4) * (r + 1) + 2) * ((u ^ (r + 4)).primesLE.card + 1) ≤
      (u ^ (r + 4)).primesLE.card.choose (r + 4) := by
  let m := (u ^ (r + 4)).primesLE.card
  have h₀ : r + 4 ≤ u ^ (r + 3) := hk.trans (Nat.le_self_pow (by omega) _)
  have hlo : u ^ (r + 3) ≤ m + 1 - (r + 4) := by dsimp [m]; omega
  have hm : m ≤ u ^ (r + 4) + 1 := by
    dsimp [m]; rw [Nat.primesLE_eq_filter_range]; exact (card_filter_le ..).trans_eq (card_range _)
  have hwidth : m + 1 ≤ u ^ (r + 4 + 1) := by
    rw [pow_succ]; have hpow := Nat.le_self_pow (show r + 4 ≠ 0 by omega) u
    nlinarith
  apply Nat.le_of_mul_le_mul_left (c := (r + 4).factorial) _ (Nat.factorial_pos _)
  calc
    _ ≤ u * (u ^ ((r + 4) * (r + 1) + 2) * u ^ (r + 4 + 1)) := by gcongr
    _ = u ^ (((r + 4) * (r + 1) + 2) + (r + 4 + 1) + 1) := by
      rw [pow_succ u (((r + 4) * (r + 1) + 2) + (r + 4 + 1)),
        pow_add u ((r + 4) * (r + 1) + 2) (r + 4 + 1)]
      ac_rfl
    _ ≤ u ^ ((r + 3) * (r + 4)) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ = (u ^ (r + 3)) ^ (r + 4) := pow_mul ..
    _ ≤ (m + 1-(r + 4)) ^ (r + 4) := Nat.pow_le_pow_left hlo _
    _ ≤ m.descFactorial (r + 4) := Nat.pow_sub_le_descFactorial ..
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose ..

private theorem many_prefixes : manySquarePartialProducts := by
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (3 / ε)
  let K := r + 4
  let E := K * (r + 1)
  let D := K * K
  have hD : D ≠ 0 := by dsimp [D,K]; positivity
  have hE : (1 - ε : ℝ) ≤ E / (D : ℝ) := by
    have hr' := (div_lt_iff₀ hε).mp hr
    apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hD : (0 : ℝ) < D)).mpr
    dsimp [E,D,K]; push_cast
    nlinarith [mul_pos (show 0 < (r : ℝ) + 4 by positivity) (sub_pos.mpr hr')]
  obtain ⟨U, hU⟩ := eventually_atTop.mp (eventually_many_primes (r + 3))
  let cutoff := max (max U K.factorial) (max (max 4 K) (2 ^ E))
  filter_upwards [eventually_ge_atTop (cutoff ^ D)] with x hx
  let u := Nat.nthRoot D x
  have hcu : cutoff ≤ u := (Nat.le_nthRoot_iff hD).mpr hx
  have h₁ : max U K.factorial ≤ u := (le_max_left ..).trans hcu
  have h₂ : max (max 4 K) (2 ^ E) ≤ u := (le_max_right ..).trans hcu
  have hu : 4 ≤ u := (le_max_left ..).trans ((le_max_left ..).trans h₂)
  have hk : K ≤ u := (le_max_right ..).trans ((le_max_left ..).trans h₂)
  have hf : K.factorial ≤ u := (le_max_right ..).trans h₁
  have hpow : 2 ^ E ≤ u := (le_max_right ..).trans h₂
  have hux : u ^ D ≤ x := Nat.pow_nthRoot_le (Or.inl hD)
  have hxu : x < (u + 1) ^ D := Nat.lt_pow_nthRoot_add_one hD x
  obtain ⟨k, a, hmono, hbounds, hcnt⟩ := finite_construction (u ^ K) K _
    (enough_blocks r u hu hk hf (hU u ((le_max_left ..).trans h₁)))
  have hcnt' : ((u ^ (E + 2) : ℕ) : ℝ) ≤ squarePartialProductCount a k := by exact_mod_cast hcnt
  refine ⟨k, a, hmono, ?_, lt_of_lt_of_le ?_ hcnt'⟩
  · intro i hi; exact ⟨(hbounds i hi).1, (hbounds i hi).2.trans ((pow_mul u K K).symm.le.trans hux)⟩
  · have hx' : (1 : ℝ) ≤ x := by
      exact_mod_cast (show 1 ≤ x from (Nat.one_le_pow _ _ (by omega)).trans hux)
    have he0 : (0 : ℝ) ≤ (E : ℝ) / D := by positivity
    calc
      (x : ℝ) ^ (1 - ε) ≤ (x : ℝ) ^ ((E : ℝ) / D) := Real.rpow_le_rpow_of_exponent_le hx' hE
      _ ≤ (((u + 1 : ℕ) : ℝ) ^ D) ^ ((E : ℝ) / D) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxu.le) he0
      _ = ((u + 1 : ℕ) : ℝ) ^ E := by
        rw [← Real.rpow_natCast_mul (by positivity), show (D : ℝ) * (E / (D : ℝ)) = E by
          field_simp [show (D : ℝ) ≠ 0 by exact_mod_cast hD],
          Real.rpow_natCast]
      _ < (u ^ (E + 2) : ℕ) := by
        exact_mod_cast calc
          (u + 1) ^ E ≤ (2 * u) ^ E := Nat.pow_le_pow_left (by omega) _
          _ = 2 ^ E * u ^ E := mul_pow ..
          _ ≤ u ^ (E + 1) := by rw [pow_succ']; gcongr
          _ < u ^ (E + 2) := Nat.pow_lt_pow_right (by omega) (by omega)

/--
Resolved true: Tao showed, from work of Bui, Pratt and Zaharescu, that the maximal number `L(x)` of
square partial products satisfies `L(x) ≥ x exp(-(√2 + o(1)) (log x log log x)^{1/2})`, which
exceeds `x^{1 - ε}` for large `x`; erdosproblems.com/437 lists the problem as proved.

Source: T. F.
Bloom, Erdős Problems, Problem #437, https://www.erdosproblems.com/437 (status PROVED); resolution:
H. M. Bui, K. Pratt and A. Zaharescu, A problem of Erdős-Graham-Granville-Selfridge on integral
points on hyperelliptic curves, Math. Proc. Cambridge Philos. Soc. (2024), 309-323; T. Tao, A result
of Bui-Pratt-Zaharescu, and Erdős problem #437 (blog post, 2024), L(x) ≥ x exp(-(√2 + o(1)) (log x
log log x)^{1/2}) (erdosproblems.com/437),
https://terrytao.wordpress.com/2024/08/09/a-result-of-bui-pratt-zaharescu-and-erdos-problem-437/.
-/
public theorem manySquarePartialProducts_holds : manySquarePartialProducts :=
  many_prefixes

end MathlibExt.NumberTheory.SquarePartialProductsErdosProblem437Wanted
