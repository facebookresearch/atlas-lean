/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Defs
public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovDefs
import MathlibExt.NumberTheory.MaynardSmallGaps.LevelOfDistribution
import MathlibExt.NumberTheory.MaynardSmallGaps.SmoothProfileDensity
import MathlibExt.NumberTheory.MaynardVariationalBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Maynard's sieve: from the asymptotics to prime-rich admissible tuples

The combinatorial and limiting glue between Maynard's sieve asymptotics, recorded as the hypothesis
`MathlibExt.NumberTheory.MaynardSieve.MaynardAsymptotics θ`, and the theorems of Maynard's paper:

* `infinite_lt_primeShiftCount_of_maynardAsymptotics`: if `ρ < θ M_k / 2` and `H` is an admissible
  set of `k` shifts, infinitely many `n` have more than `ρ` of the `n + h`, `h ∈ H`, prime
  (Maynard's Proposition 4.2, with a smooth profile approximating `M_k`);
* `exists_lt_maynardM`: `M_k → ∞`;
* `maynardAsymptotics_half_of_bombieriVinogradovBound`: the Bombieri–Vinogradov theorem gives level
  `1/2`;
* subsets and translates of admissible sets are admissible, `primeShiftCount` is monotone in the
  set of shifts, and infinitely many prime-rich translates give one `m`-subset with infinitely
  many prime translates.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413 (numbering of
arXiv:1311.4600v3), Propositions 4.1-4.3 and Section 4.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSmallGaps

open Filter Topology MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting

/-- **Subsets of admissible sets are admissible.** If `T` is an admissible finite set of integers
and `S ⊆ T`, then `S` is admissible: a residue class missed by `T` is missed by `S`. -/
theorem isAdmissibleFinset_of_subset {S T : Finset ℤ} (hT : MetaMathlibExt.IsAdmissibleFinset T)
    (hST : S ⊆ T) : MetaMathlibExt.IsAdmissibleFinset S :=
  fun p hp => (hT p hp).imp fun _ hr h hh => hr h (hST hh)

/-- **Translates of admissible sets are admissible.** If `S` is an admissible finite set of
integers and `t` is an integer, then `S + t = {s + t : s ∈ S}` is admissible: if `S` misses the
class of `r` modulo `p`, then `S + t` misses the class of `r + t`. -/
theorem isAdmissibleFinset_image_add {S : Finset ℤ} (hS : MetaMathlibExt.IsAdmissibleFinset S)
    (t : ℤ) : MetaMathlibExt.IsAdmissibleFinset (S.image (· + t)) := by
  intro p hp
  obtain ⟨r, hr⟩ := hS p hp
  refine ⟨r + t, fun h hh heq => ?_⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hh
  push_cast at heq
  exact hr s hs (add_right_cancel heq)

/-- **`primeShiftCount` is monotone in the set of shifts.** If `H' ⊆ H`, then for every `n` the
number of `h ∈ H'` with `n + h` prime is at most the number of `h ∈ H` with `n + h` prime. -/
theorem primeShiftCount_mono {H' H : Finset ℕ} (h : H' ⊆ H) (n : ℕ) :
    primeShiftCount H' n ≤ primeShiftCount H n :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- **One `m`-subset catches infinitely many prime translates.** If infinitely many `n` have at
least `m` of the `n + h`, `h ∈ H`, prime, then some `m`-element subset `B ⊆ H` has `n + b` prime
for every `b ∈ B` for infinitely many `n` (pigeonhole over the finitely many `m`-subsets of `H`;
Maynard, *Small gaps between primes*, arXiv:1311.4600v3, proof of Theorem 1.2). -/
theorem exists_subset_card_eq_infinite_of_infinite_le_primeShiftCount (H : Finset ℕ) (m : ℕ)
    (h : {n : ℕ | m ≤ primeShiftCount H n}.Infinite) :
    ∃ B ⊆ H, B.card = m ∧ {n : ℕ | ∀ b ∈ B, (n + b).Prime}.Infinite := by
  classical
  have hsub : ∀ n : {n : ℕ | m ≤ primeShiftCount H n},
      ∃ B ∈ H.powersetCard m, ∀ b ∈ B, (n.1 + b).Prime := by
    rintro ⟨n, hn⟩
    obtain ⟨B, hB, hcard⟩ :=
      Finset.exists_subset_card_eq (s := H.filter fun h => (n + h).Prime) hn
    exact ⟨B, Finset.mem_powersetCard.mpr ⟨hB.trans (Finset.filter_subset _ _), hcard⟩,
      fun b hb => (Finset.mem_filter.mp (hB hb)).2⟩
  choose f hfmem hfprime using hsub
  have : Infinite {n : ℕ | m ≤ primeShiftCount H n} := h.to_subtype
  let g : {n : ℕ | m ≤ primeShiftCount H n} → H.powersetCard m := fun n => ⟨f n, hfmem n⟩
  obtain ⟨B, hB⟩ := Finite.exists_infinite_fiber g
  refine ⟨B.1, (Finset.mem_powersetCard.mp B.2).1, (Finset.mem_powersetCard.mp B.2).2, ?_⟩
  have hinj : Set.InjOn (fun n : {n : ℕ | m ≤ primeShiftCount H n} => n.1) (g ⁻¹' {B}) :=
    fun a _ b _ hab => Subtype.ext hab
  have himg : (fun n : {n : ℕ | m ≤ primeShiftCount H n} => n.1) '' (g ⁻¹' {B}) ⊆
      {n | ∀ b ∈ B.1, (n + b).Prime} := by
    rintro _ ⟨n, hn, rfl⟩ b hb
    have hfn : f n = B.1 := congrArg Subtype.val (Set.mem_singleton_iff.mp hn)
    exact hfprime n b (by rw [hfn]; exact hb)
  exact Set.Infinite.mono himg (Set.Infinite.image hinj (Set.infinite_coe_iff.mp hB))

/-- **Maynard's Proposition 4.2 from the asymptotics of Proposition 4.1.** Let `θ > 0` be such
that Maynard's sieve asymptotics hold at level `θ`, let `H` be an admissible set of `k = #H`
non-negative integers and let `ρ` be real with `2ρ / θ < M_k`. Then infinitely many `n` have more
than `ρ` of the `n + h`, `h ∈ H`, prime. A smooth profile with ratio above `2ρ / θ` exists because
smooth profiles supported in the interior of the simplex approximate `M_k` (Maynard, *Small gaps
between primes*, arXiv:1311.4600v3, Proposition 4.2 and its proof). -/
theorem infinite_lt_primeShiftCount_of_maynardAsymptotics {θ : ℝ} (hθ : 0 < θ)
    (hMA : MaynardAsymptotics θ) (H : Finset ℕ)
    (hH : MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ))) (ρ : ℝ)
    (hρ : 2 * ρ / θ < maynardM H.card) :
    {n : ℕ | ρ < primeShiftCount H n}.Infinite := by
  obtain ⟨F, hF, hr⟩ := exists_isSmoothMaynardProfile_lt_maynardRatio H.card _ hρ
  have hI : 0 < maynardI H.card F :=
    lt_of_le_of_ne (MeasureTheory.integral_nonneg fun x => sq_nonneg (F x)) (Ne.symm hF.2.2)
  refine infinite_lt_primeShiftCount_of_maynard_asymptotics H θ ρ (maynardI H.card F)
    (∑ m, maynardJ H.card m F) hI ?_ (θ / 2) (half_pos hθ)
    (fun δ hδ hδlt => hMA H.card H rfl hH F hF δ hδ hδlt)
  have h2 : 2 * ρ < (∑ m, maynardJ H.card m F) / maynardI H.card F * θ :=
    (div_lt_iff₀ hθ).mp hr
  have he : θ / 2 * ((∑ m, maynardJ H.card m F) / maynardI H.card F) =
      (∑ m, maynardJ H.card m F) / maynardI H.card F * θ / 2 := by ring
  rw [he]
  linarith

/-- **`M_k` tends to infinity.** For every real `c` there is `K` with `c < M_k` for all `k ≥ K`;
this follows from `M_k > log k - 2 log log k - 2` for large `k` (Maynard, *Small gaps between
primes*, arXiv:1311.4600v3, Proposition 4.3(3)). -/
theorem exists_lt_maynardM (c : ℝ) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → c < maynardM k := by
  obtain ⟨K₀, hK₀⟩ := WantedExt.NumberTheory.MaynardVariationalBounds.eventually_log_sub_lt_maynardM
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun k : ℕ => Real.log (Real.log k) / Real.log k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((hlog.eventually (eventually_ge_atTop (2 * c + 6))).and
      ((hlog.eventually (eventually_gt_atTop 0)).and
        (hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))))
  refine ⟨max K₀ K₁, fun k hk => ?_⟩
  obtain ⟨hL, hL0, hr⟩ := hK₁ k (le_of_max_le_right hk)
  have h := hK₀ k (le_of_max_le_left hk)
  rw [div_lt_iff₀ hL0] at hr
  linarith

/-- **Level `1/2` from the Bombieri–Vinogradov theorem.** If the Bombieri–Vinogradov bound holds
and Maynard's sieve asymptotics hold at every level `θ ≤ 1` at which the primes have level of
distribution `θ'` for all `θ' < θ`, then Maynard's sieve asymptotics hold at level `1/2`: the
Bombieri–Vinogradov theorem says that the primes have level of distribution `θ` for every
`θ < 1/2` (Maynard, *Small gaps between primes*, arXiv:1311.4600v3, the paragraph after
display (1.3)). -/
theorem maynardAsymptotics_half_of_bombieriVinogradovBound (hBV : BombieriVinogradovBound)
    (hMay : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      (∀ θ' : ℝ, 0 < θ' → θ' < θ → WantedExt.NumberTheory.Polymath8b.ElliottHalberstamAt θ') →
        MaynardAsymptotics θ) :
    MaynardAsymptotics (1 / 2) :=
  hMay (1 / 2) (by norm_num) (by norm_num) fun θ' h0 h1 =>
    elliottHalberstamAt_of_bombieriVinogradovBound hBV θ' h0 h1

end MathlibExt.NumberTheory.MaynardSmallGaps
