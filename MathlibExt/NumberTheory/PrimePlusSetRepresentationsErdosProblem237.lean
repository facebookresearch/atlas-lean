/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.MaynardSmallGaps

/-!
# Representations as a prime plus an element of a sparse set (Erdős Problem 237)

Erdős Problem 237: let `A ⊆ ℕ` satisfy `|A ∩ {1, …, N}| ≫ log N` for all large `N`, and let `f(n)`
count the solutions of `n = p + a` with `p` prime and `a ∈ A`. Is `limsup f(n) = ∞`? Yes: if
`|A ∩ [1, N]| ≥ c log N` for some `c > 0` and all large `N`, then for every natural number `M`
there are infinitely many `n` with `f(n) ≥ M` (`primePlusSetRepresentationsUnbounded_holds`).

The proof follows Chen and Ding, who deduce the result for every infinite set from the Maynard–Tao
theorem (Y.-G. Chen and Y. Ding, *On a conjecture of Erdős*, C. R. Math. 360 (2022), 971–974,
<https://doi.org/10.5802/crmath.345>, Corollary 4; Corollary 1.3 of arXiv:2201.10727). Here the
Maynard–Tao input is Maynard's Theorem 1.2 (J. Maynard, *Small gaps between primes*, Ann. of Math.
181 (2015), 383–413, arXiv:1311.4600v3), stated as
`WantedExt.NumberTheory.MaynardSmallGaps.exists_pos_mul_choose_le_ncard_prime_translates`: for
every `M ≥ 1` there are `c > 0` and `r₀` such that every set of `r ≥ r₀` integers has at least
`c · C(r, M)` subsets `B` of `M` elements with `n + b` prime for every `b ∈ B` and infinitely many
integers `n`. The counting hypothesis makes `A` infinite. Above any cutoff `N`, choose
`max r₀ M` elements of `A` and apply Theorem 1.2 to their negatives: a translate `n` beyond `N`
and every chosen element makes `n - a` prime for the `M` elements `a` with `-a ∈ B`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimePlusSetRepresentationsErdosProblem237Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #237, https://www.erdosproblems.com/237 (status PROVED
(LEAN)). UnsolvedMath record UM-30006786 (`EP-237`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`≫ log N` is `|A ∩ [1, N]| ≥ c log N` for some `c > 0` and all large `N`; `limsup f(n) = ∞` is "for
every `M`, `f(n) ≥ M` for infinitely many `n`". Compared with the formal-conjectures statement
`ErdosProblems/237.lean` (equivalent; no code imported).
-/

open Filter

/-- The number `f(n)` of representations `n = p + a` with `p` prime and `a ∈ A`. -/
noncomputable def primePlusCount (A : Set ℕ) (n : ℕ) : ℕ :=
  {a ∈ A | a ≤ n ∧ (n - a).Prime}.ncard

/-- Erdős Problem 237: if `A ⊆ ℕ` satisfies `|A ∩ [1, N]| ≥ c log N` for some `c > 0` and all large
`N`, then the number `f(n)` of representations `n = p + a` (`p` prime, `a ∈ A`) satisfies
`limsup f(n) = ∞`. -/
def primePlusSetRepresentationsUnbounded : Prop :=
  ∀ A : Set ℕ, (∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * Real.log N ≤ (A ∩ Set.Icc 1 N).ncard) →
    ∀ M : ℕ, ∃ᶠ n in atTop, M ≤ primePlusCount A n

/-- For sets of natural numbers `A ⊆ B` and every natural number `n`, the number of
representations of `n` as a prime plus an element of `A` is at most the number of representations
of `n` as a prime plus an element of `B`.

Source: derived here. -/
theorem primePlusCount_mono {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) :
    primePlusCount A n ≤ primePlusCount B n :=
  Set.ncard_le_ncard (fun _ ha => ⟨hAB ha.1, ha.2⟩)
    ((Set.finite_Iic n).subset fun _ ha => ha.2.1)

/-- A set of natural numbers with at least `c log N` elements in `[1, N]`, for some `c > 0` and all
large `N`, is infinite. -/
private theorem infinite_of_eventually_log_le_ncard {A : Set ℕ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * Real.log N ≤ (A ∩ Set.Icc 1 N).ncard) :
    A.Infinite := by
  intro hfin
  obtain ⟨c, hc, hev⟩ := h
  have hlog : Tendsto (fun N : ℕ => c * Real.log (N : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  obtain ⟨N, hN, hlt⟩ := (hev.and (hlog.eventually_gt_atTop (A.ncard : ℝ))).exists
  have hcard := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Icc 1 N)) hfin
  exact (not_lt_of_ge (hN.trans (Nat.cast_le.mpr hcard))) hlt

/-- Let `S` be a finite set of natural numbers and `B` a finite set of negatives of elements of `S`
such that `n + b` is prime for every `b ∈ B` and infinitely many integers `n`. Then for every
natural number `K` some natural number `n ≥ K` has at least `|B|` representations as a prime plus
an element of `S`. -/
private theorem exists_card_le_primePlusCount (S : Finset ℕ) {B : Finset ℤ}
    (hBS : B ⊆ S.image fun a : ℕ => -(a : ℤ))
    (hinf : {n : ℤ | ∀ b ∈ B, (n + b).toNat.Prime}.Infinite) (K : ℕ) :
    ∃ n, K ≤ n ∧ B.card ≤ primePlusCount (S : Set ℕ) n := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · exact ⟨K, le_rfl, by simp⟩
  -- Every translate makes `n + b₀` a prime, so `n ≥ 2 - b₀`: the infinite set of translates is
  -- unbounded above, and has an element beyond `K` and every element of `S`.
  let L : ℤ := max (K : ℤ) (S.sup id : ℕ)
  obtain ⟨n, hn, hnL⟩ := (hinf.sdiff (Set.finite_Icc (2 - b₀) L)).nonempty
  have hnb₀ : 2 - b₀ ≤ n := by
    have hp := (hn b₀ hb₀).two_le
    omega
  have hLn : L < n := lt_of_not_ge fun h => hnL ⟨hnb₀, h⟩
  refine ⟨n.toNat, by omega, ?_⟩
  calc B.card ≤ (S.filter fun a => a ≤ n.toNat ∧ (n.toNat - a).Prime).card := by
        refine Finset.card_le_card_of_injOn (fun b => (-b).toNat) (fun b hb => ?_)
          (fun b hb b' hb' h => ?_)
        · obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp (hBS hb)
          have haL : (a : ℤ) ≤ L :=
            (Int.ofNat_le.mpr (Finset.le_sup (f := id) haS)).trans (le_max_right _ _)
          have hp := hn _ hb
          have hsub : (n + -(a : ℤ)).toNat = n.toNat - a := by omega
          rw [hsub] at hp
          simp only [neg_neg, Int.toNat_natCast, Finset.coe_filter, Set.mem_ofPred_eq]
          exact ⟨haS, by omega, hp⟩
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (hBS hb)
          obtain ⟨a', -, rfl⟩ := Finset.mem_image.mp (hBS hb')
          simp only [neg_neg, Int.toNat_natCast] at h
          rw [h]
    _ = primePlusCount (S : Set ℕ) n.toNat := by
        rw [primePlusCount, ← Set.ncard_coe_finset]
        congr 1
        ext a
        simp

/--
Resolved true: for every `A ⊆ ℕ` with `|A ∩ [1, N]| ≥ c log N` for some `c > 0` and all large `N`,
the number `f(n)` of representations `n = p + a` (`p` prime, `a ∈ A`) satisfies `limsup f(n) = ∞`.
Chen and Ding proved (Corollary 1.3) that `limsup f(n) = ∞` for every infinite `A ⊆ ℕ`, which
covers these sets, as they are infinite, without the density hypothesis; erdosproblems.com/237
lists the problem as proved.
Source: T. F. Bloom, Erdős Problems, Problem #237, https://www.erdosproblems.com/237 (status PROVED
(LEAN)); resolution: Y.-G. Chen and Y. Ding, On a conjecture of Erdős, arXiv:2201.10727 (2022);
published in C. R. Math. 360 (2022), 971-974, doi 10.5802/crmath.345, Corollary 1.3:
limsup f_A(n) = +∞ for every infinite set A of integers (from Theorem 1.1 via the Maynard-Tao
theorem); erdosproblems.com/237, https://arxiv.org/abs/2201.10727.
-/
theorem primePlusSetRepresentationsUnbounded_holds :
    primePlusSetRepresentationsUnbounded := by
  intro A hdensity M
  have hA := infinite_of_eventually_log_le_ncard hdensity
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact Frequently.of_forall fun n => Nat.zero_le _
  obtain ⟨c, hc, r₀, hr⟩ :=
    WantedExt.NumberTheory.MaynardSmallGaps.exists_pos_mul_choose_le_ncard_prime_translates M hM
  refine frequently_atTop.mpr fun N => ?_
  -- `max r₀ M` elements of `A`, all at least `N`, and their negatives.
  obtain ⟨S, hSA, hScard⟩ := (hA.sdiff (Set.finite_Iio N)).exists_subset_card_eq (max r₀ M)
  let T : Finset ℤ := S.image fun a : ℕ => -(a : ℤ)
  have hinj : Function.Injective fun a : ℕ => -(a : ℤ) := fun a b h => by simpa using h
  have hTcard : T.card = max r₀ M := by rw [Finset.card_image_of_injective _ hinj, hScard]
  -- Theorem 1.2 gives at least `c · C(|T|, M) > 0` subsets of `M` negatives with infinitely many
  -- prime translates.
  have hchoose : 0 < (T.card.choose M : ℝ) := by
    exact_mod_cast Nat.choose_pos (hTcard ▸ le_max_right _ _)
  have hbound := hr T (hTcard ▸ le_max_left _ _)
  obtain ⟨B, hBT, hBcard, hBinf⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt (by
    have hpos := mul_pos hc hchoose
    exact_mod_cast hpos.trans_le hbound))
  obtain ⟨n, hNn, hn⟩ := exists_card_le_primePlusCount S hBT hBinf N
  exact ⟨n, hNn, hBcard ▸ hn.trans (primePlusCount_mono (fun a ha => (hSA ha).1) n)⟩

end MathlibExt.NumberTheory.PrimePlusSetRepresentationsErdosProblem237Wanted
