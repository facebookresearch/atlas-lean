/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Coordinate orders in perfect subset-sum covers

Project the cover onto the cyclic factor and evaluate its subset-sum generating function at a
nontrivial character. Constant multiplicity makes this evaluation zero, so a factor corresponding
to one index must vanish. In the cyclic group, selecting one index of each nontrivial order from
a perfect $m$-cover gives a perfect $1$-cover: no selected term belongs to the subgroup that
contains the terms of smaller order.

## References

* John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power of 2*,
  Journal of Integer Sequences 28 (2025), Article 25.7.8, pp. 1–18, Corollaries 13 (p. 7) and
  14 (p. 8). The argument uses the projection of Lemma 6 (p. 4) and evaluates the generating
  function from the necessity direction of Theorem 12 (p. 7) at a root of unity. For
  Corollary 13, the construction uses the criterion of Lemma 16 (p. 8), formalized as
  `PerfectSubsetSumCover.coverCount_le_one_of_not_mem_oddCombinations`.
-/

namespace MetaMathlibExt

open PerfectSubsetSumCover

private theorem exists_addOrderOf_of_isPerfectMCover_zmod {n m : ℕ} {ι : Type*} [Fintype ι]
    {s : ι → ZMod (2 ^ n)} (hs : IsPerfectMCover m s) (k : ℕ) (hk : k < n) :
    ∃ i, addOrderOf (s i) = 2 ^ (k + 1) := by
  classical
  let ψ := ZMod.stdAddChar (N := 2 ^ n)
  let χ : AddChar (ZMod (2 ^ n)) ℂ := (2 ^ k : ℕ) • ψ
  have hχ (x : ZMod (2 ^ n)) : χ x = ψ ((2 ^ k : ℕ) • x) := by
    rw [ψ.map_nsmul_eq_pow, AddChar.nsmul_apply]
  have hχne : χ ≠ 0 := by
    intro h
    have heval : χ 1 = ψ 0 := by rw [h, AddChar.zero_apply, ψ.map_zero_eq_one]
    rw [hχ] at heval
    have hzero := ZMod.injective_stdAddChar heval
    have hlt : (2 : ℕ) ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide) hk
    exact (Nat.not_dvd_of_pos_of_lt (by positivity) hlt)
      (by simpa only [Nat.smul_one_eq_cast, ZMod.natCast_eq_zero_iff] using hzero)
  let subsetSum (I : Finset ι) := ∑ i ∈ I, s i
  have hsum : ∑ I : Finset ι, χ (subsetSum I) = 0 := by
    -- Regroup the subset sum by its value, retaining the multiplicity of each fiber.
    rw [← Finset.sum_fiberwise' Finset.univ subsetSum χ]
    change (∑ x, ∑ _I ∈ Finset.univ.filter (fun I => subsetSum I = x), χ x) = 0
    simp only [Finset.sum_const, nsmul_eq_mul]
    change (∑ x, (coverCount s x : ℂ) * χ x) = 0
    have hcount (x : ZMod (2 ^ n)) : coverCount s x = m := hs x
    simp only [hcount, ← Finset.mul_sum, AddChar.sum_eq_zero_iff_ne_zero.mpr hχne, mul_zero]
  have hprod : ∏ i, (1 + χ (s i)) = 0 := by
    rw [Finset.prod_one_add, Finset.powerset_univ, ← hsum]
    apply Finset.sum_congr rfl
    intro I _
    change (∏ i ∈ I, χ.toMonoidHom (Multiplicative.ofAdd (s i))) =
      χ.toMonoidHom (Multiplicative.ofAdd (∑ i ∈ I, s i))
    rw [ofAdd_sum, map_prod]
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hi' : χ (s i) = -1 := eq_neg_of_add_eq_zero_right hi
  refine ⟨i, addOrderOf_eq_prime_pow (p := 2) ?_ ?_⟩
  · intro hz
    rw [hχ, hz, ψ.map_zero_eq_one] at hi'
    exact (by norm_num : (1 : ℂ) ≠ -1) hi'
  · apply ZMod.injective_stdAddChar
    change ψ ((2 ^ (k + 1) : ℕ) • s i) = ψ 0
    rw [ψ.map_zero_eq_one, ψ.map_nsmul_eq_pow, pow_succ (2 : ℕ), pow_mul,
      ← ψ.map_nsmul_eq_pow, ← hχ, hi', neg_one_sq]

/-- **Orders of second coordinates in perfect $m$-covers.** Let $H$ be a finite abelian group of
order $2^r$ and let $s = (s_i)_{i \in \iota}$ be a family in $H \oplus \mathbb{Z}_{2^n}$ indexed by
a finite type $\iota$. If $s$ is a perfect $m$-cover of $H \oplus \mathbb{Z}_{2^n}$, then for
every $j$ with $1 \le j \le n$ the second coordinate of some $s_i$ has additive order $2^j$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Corollary 14
(`jis-2025-25.7.8-cor-14`). The family has any finite index type (the record reuses `n`
for its length). -/
public theorem exists_snd_addOrderOf_of_isPerfectMCover {H : Type*} [AddCommGroup H]
    [DecidableEq H] [Fintype H] {r n m : ℕ} (hH : Fintype.card H = 2 ^ r) {ι : Type*}
    [Fintype ι] {s : ι → H × ZMod (2 ^ n)} (hs : IsPerfectMCover m s) :
    ∀ j : ℕ, 1 ≤ j → j ≤ n → ∃ i, addOrderOf (s i).2 = 2 ^ j := by
  intro j hj hjn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact exists_addOrderOf_of_isPerfectMCover_zmod
    (isPerfectMCover_fst_snd hH (ZMod.card (2 ^ n)) hs).2 k (by omega)

/-- **Perfect $m$-covers of $\mathbb{Z}_{2^n}$ contain perfect covers.** Let
$s = (s_i)_{i \in \iota}$ be a family in $\mathbb{Z}_{2^n}$ indexed by a finite type $\iota$. If
$s$ is a perfect $m$-cover of $\mathbb{Z}_{2^n}$, then there is a finite set $T \subseteq \iota$
such that the subfamily $(s_i)_{i \in T}$ is a perfect $1$-cover of $\mathbb{Z}_{2^n}$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Corollary 13
(`jis-2025-25.7.8-cor-13`). -/
public theorem exists_perfectCover_subfamily_zmod {n m : ℕ} {ι : Type*} [Fintype ι]
    {s : ι → ZMod (2 ^ n)} (hs : IsPerfectMCover m s) :
    ∃ T : Finset ι, IsPerfectMCover 1 (fun i : T => s i) := by
  classical
  have horders (i : Fin n) : ∃ a, addOrderOf (s a) = 2 ^ (i.val + 1) :=
    exists_addOrderOf_of_isPerfectMCover_zmod hs i.val i.isLt
  choose f horder using horders
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact Nat.succ.inj (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
      ((horder i).symm.trans ((congrArg (addOrderOf ∘ s) hij).trans (horder j))))
  have hsmall (i : Fin n) : (s ∘ f) i ∉ oddCombinations ((Finset.Iio i).image (s ∘ f)) := by
    let H := (AddMonoidHom.mulLeft ((2 ^ i.val : ℕ) : ZMod (2 ^ n))).ker
    have hmem (x : ZMod (2 ^ n)) : x ∈ H ↔ addOrderOf x ∣ 2 ^ i.val := by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft, ← nsmul_eq_mul,
        addOrderOf_dvd_iff_nsmul_eq_zero]
    have hH : ∀ x ∈ (Finset.Iio i).image (s ∘ f), x ∈ H := by
      rintro _ hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hjlt : j < i := Finset.mem_Iio.mp hj
      exact (hmem _).mpr (by simpa only [Function.comp_apply, horder] using
        (pow_dvd_pow 2 (Nat.succ_le_of_lt (show j.val < i.val from hjlt))))
    intro hi
    have hdvd := (hmem _).mp (oddCombinations_subset_addSubgroup hH hi)
    rw [Function.comp_apply, horder] at hdvd
    exact (Nat.not_dvd_of_pos_of_lt (by positivity)
      (Nat.pow_lt_pow_right (by decide) i.val.lt_succ_self)) hdvd
  have hc : IsPerfectMCover 1 (s ∘ f) :=
    (coverCount_le_one_of_not_mem_oddCombinations hsmall).2 (by
      rw [Nat.card_eq_fintype_card, ZMod.card])
  let T := Finset.univ.image f
  let g (i : Fin n) : T := ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  let e : Fin n ≃ T := Equiv.ofBijective g ⟨fun i j h => hf (congrArg Subtype.val h), by
    rintro ⟨a, ha⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ha
    exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨T, (isPerfectMCover_iff_coverCount _ _).mpr fun x => ?_⟩
  rw [← coverCount_reindex e]
  exact (isPerfectMCover_iff_coverCount _ _).mp hc x

end MetaMathlibExt
