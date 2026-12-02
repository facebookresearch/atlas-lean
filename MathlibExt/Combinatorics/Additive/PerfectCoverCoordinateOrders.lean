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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Coordinate orders in perfect subset-sum covers

Project the cover onto the cyclic factor and evaluate its subset-sum generating function at a
nontrivial character. Constant multiplicity makes this evaluation zero, so a factor corresponding
to one index must vanish. In the cyclic group, selecting one index of each nontrivial order from
a perfect $m$-cover gives a perfect $1$-cover: no selected term belongs to the subgroup that
contains the terms of smaller order. Conversely, if a finite indexed family in a cyclic group of
order $2^n$ has an entry of each order $2, 2^2, \dots, 2^n$, choosing one of each gives a perfect
$1$-cover, and adjoining the other entries doubles the multiplicity at each step.

## References

* John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power of 2*,
  Journal of Integer Sequences 28 (2025), Article 25.7.8, pp. 1–18, Corollaries 13 (p. 7) and
  14 (p. 8). The argument uses the projection of Lemma 6 (p. 4) and evaluates the generating
  function from the necessity direction of Theorem 12 (p. 7) at a root of unity. For
  Corollary 13, the construction uses the criterion of Lemma 16 (p. 8), formalized as
  `PerfectSubsetSumCover.coverCount_le_one_of_not_mem_oddCombinations`. The converse of
  Theorem 12 uses Lemma 5 (p. 4) to extend the chosen perfect cover.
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

private theorem isPerfectMCover_comp_equiv_iff {α β G : Type*} [Fintype α] [Fintype β]
    [AddCommGroup G] [DecidableEq G] {m : ℕ} {s : β → G} (e : α ≃ β) :
    IsPerfectMCover m (s ∘ e) ↔ IsPerfectMCover m s := by
  simp only [isPerfectMCover_iff_coverCount, coverCount_reindex]

private theorem exists_embedding_isPerfectMCover_zmod {n : ℕ} {ι : Type*}
    {s : ι → ZMod (2 ^ n)}
    (horders : ∀ i : Fin n, ∃ j, addOrderOf (s j) = 2 ^ (i.val + 1)) :
    ∃ f : Fin n ↪ ι, IsPerfectMCover 1 (s ∘ f) := by
  classical
  choose f hord using horders
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact Nat.succ.inj (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
      ((hord i).symm.trans ((congrArg (addOrderOf ∘ s) hij).trans (hord j))))
  let a := s ∘ f
  have horder (i : Fin n) : addOrderOf (a i) = 2 ^ (i.val + 1) := hord i
  have hsmall (i : Fin n) : a i ∉ oddCombinations ((Finset.Iio i).image a) := by
    let H := (AddMonoidHom.mulLeft ((2 ^ i.val : ℕ) : ZMod (2 ^ n))).ker
    have hmem (x : ZMod (2 ^ n)) : x ∈ H ↔ addOrderOf x ∣ 2 ^ i.val := by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft, ← nsmul_eq_mul,
        addOrderOf_dvd_iff_nsmul_eq_zero]
    have hH : ∀ x ∈ (Finset.Iio i).image a, x ∈ H := by
      rintro _ hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hjlt : j < i := Finset.mem_Iio.mp hj
      exact (hmem _).mpr (by simpa only [horder] using
        (pow_dvd_pow 2 (Nat.succ_le_of_lt (show j.val < i.val from hjlt))))
    intro hi
    have hdvd := (hmem _).mp (oddCombinations_subset_addSubgroup hH hi)
    rw [horder] at hdvd
    exact (Nat.not_dvd_of_pos_of_lt (by positivity)
      (Nat.pow_lt_pow_right (by decide) i.val.lt_succ_self)) hdvd
  refine ⟨⟨f, hf⟩, (coverCount_le_one_of_not_mem_oddCombinations hsmall).2 ?_⟩
  rw [Nat.card_eq_fintype_card, ZMod.card]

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
  obtain ⟨f, hc⟩ := exists_embedding_isPerfectMCover_zmod horders
  let T := Finset.univ.image f
  let g (i : Fin n) : T := ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  let e : Fin n ≃ T := Equiv.ofBijective g ⟨fun i j h => f.injective (congrArg Subtype.val h), by
    rintro ⟨a, ha⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ha
    exact ⟨i, Subtype.ext hi⟩⟩
  exact ⟨T, (isPerfectMCover_comp_equiv_iff e).mp hc⟩

private theorem exists_isPerfectMCover_append {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n m : ℕ} {b : Fin n → G} (hb : IsPerfectMCover m b) {k : ℕ} (a : Fin k → G) :
    ∃ l, IsPerfectMCover l (Fin.append a b) := by
  induction k with
  | zero =>
    rw [Fin.append_left_nil a b rfl]
    exact ⟨m, (isPerfectMCover_comp_equiv_iff (finCongr (Nat.zero_add n))).mpr hb⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih (Fin.tail a)
    rw [← Fin.cons_self_tail a, Fin.append_cons]
    exact ⟨2 * l, (isPerfectMCover_comp_equiv_iff
      (finCongr (Nat.add_right_comm k 1 n))).mpr (isPerfectMCover_cons hl (a 0))⟩

/-- **Which families are perfect $m$-covers of $\mathbb{Z}_{2^n}$.** Let $s = (s_i)_{i \in \iota}$
be a family in $\mathbb{Z}_{2^n}$ indexed by a finite type $\iota$ (a colored multiset). Then $s$
is a perfect $m$-cover of $\mathbb{Z}_{2^n}$ for some $m$ if and only if for every $j$ with
$1 \le j \le n$ some $s_i$ has additive order $2^j$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 12
(`jis-2025-25.7.8-thm-12`). The multiplicity `m` is existentially quantified. -/
public theorem exists_isPerfectMCover_zmod_iff {n : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → ZMod (2 ^ n)) :
    (∃ m, IsPerfectMCover m s) ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ n → ∃ i, addOrderOf (s i) = 2 ^ j := by
  classical
  constructor
  · rintro ⟨m, hm⟩ j hj hjn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact exists_addOrderOf_of_isPerfectMCover_zmod hm k (by omega)
  · intro hs
    obtain ⟨f, hf⟩ := exists_embedding_isPerfectMCover_zmod
      (s := s) (fun i => hs (i.val + 1) (by omega) i.isLt)
    -- Reindex with the unused entries first and the order-graded subfamily last.
    let C := {j : ι // j ∉ Set.range f}
    let : Fintype C := Fintype.ofFinite _
    let c := (Fintype.equivFin C).symm
    let e := finSumFinEquiv.symm.trans ((Equiv.sumCongr c
      (Equiv.ofInjective f f.injective)).trans
        ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ Set.range f))))
    have he : s ∘ e = Fin.append (fun j => s (c j).val) (s ∘ f) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [e, Equiv.sumCompl]
    obtain ⟨m, hm⟩ := exists_isPerfectMCover_append hf (fun j => s (c j).val)
    exact ⟨m, (isPerfectMCover_comp_equiv_iff e).mp (he ▸ hm)⟩

end MetaMathlibExt
