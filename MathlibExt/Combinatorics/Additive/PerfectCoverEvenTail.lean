/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import MathlibExt.Combinatorics.Additive.PerfectCoverOddCombinationsOrderTwo
import MathlibExt.Combinatorics.Additive.PerfectCoverUniqueSubsetSums

/-!
# The even tail of a perfect cover

For a perfect $1$-cover of $(\mathbb{Z}_2)^m \oplus \mathbb{Z}_{2^n}$ whose odd second
coordinates are precisely the first $k+1$ entries, with $k+1 \le m+n$, the remaining entries
cover every element with even second coordinate and first coordinate in their first-coordinate
span exactly once. The proof uses the odd replacement argument from Lemma 23 directly, without
first computing the dimension of that span.

## References

* John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power of 2*,
  Journal of Integer Sequences 28 (2025), Article 25.7.8, pp. 1–18, Lemma 24 (p. 13).
  The proof uses the odd replacement argument of Lemma 23 (pp. 12–13), which uses
  Theorem 10 (p. 6).
* The indexed replacement is `isPerfectMCover_one_update_zsmul_odd` from
  `MathlibExt.Combinatorics.Additive.PerfectCoverOddCombinationsOrderTwo`.
-/

namespace MetaMathlibExt

open PerfectSubsetSumCover

/-- **The even tail of a perfect cover.** Let $s = (s_1, \dots, s_{m+n})$, $s_i = (x_i, y_i)$, be a
family in $(\mathbb{Z}_2)^m \oplus \mathbb{Z}_{2^n}$ that is a perfect $1$-cover: every element of
the group is the sum of the $s_i$ over exactly one set of indices. Let $k + 1 \le m + n$ and suppose
that $y_i$, read as an integer in $\{0, \dots, 2^n - 1\}$, is odd exactly when $i \le k + 1$. Let
$V$ be the $\mathbb{Z}_2$-span of $x_{k+2}, \dots, x_{m+n}$ in $(\mathbb{Z}_2)^m$. Then every
$(x, y)$ with $x \in V$ and $y$ even (again read in $\{0, \dots, 2^n - 1\}$) is the sum of the
$s_i$ over exactly one set of indices taken from $\{k+2, \dots, m+n\}$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Lemma 24
(`jis-2025-25.7.8-lem-24`). The family's elements lie in `V ⊕ 2ℤ_{2^n}` by hypothesis and
by definition of `V`; only the covering statement is stated. -/
public theorem perfectCover_even_tail_coverCount {m n k : ℕ} (hk : k + 1 ≤ m + n)
    {s : Fin (m + n) → (Fin m → ZMod 2) × ZMod (2 ^ n)} (hs : IsPerfectMCover 1 s)
    (hodd : ∀ i : Fin (m + n), Odd (s i).2.val ↔ i.val < k + 1)
    (g : (Fin m → ZMod 2) × ZMod (2 ^ n))
    (hgV : g.1 ∈ Submodule.span (ZMod 2) {v | ∃ i : Fin (m + n), k + 1 ≤ i.val ∧ v = (s i).1})
    (hg2 : Even g.2.val) :
    coverCount (fun i : {i : Fin (m + n) // k + 1 ≤ i.val} => s i) g = 1 := by
  classical
  have hn : 0 < n := by
    by_contra! hn
    have hn' : n = 0 := by omega
    subst n
    let i : Fin (m + 0) := ⟨0, by omega⟩
    have hi := (hodd i).2 (by simp [i])
    obtain ⟨j, hj⟩ := hi
    have hval := ZMod.val_lt (s i).2
    simp only [pow_zero] at hval
    omega
  let p := ZMod.castHom (dvd_pow_self 2 hn.ne') (ZMod 2)
  let parity := p.toAddMonoidHom.comp (AddMonoidHom.snd (Fin m → ZMod 2) (ZMod (2 ^ n)))
  have hp (a : ZMod (2 ^ n)) : p a = (a.val : ZMod 2) :=
    (ZMod.castHom_apply a).trans (ZMod.natCast_val a).symm
  have hparityTail {i : Fin (m + n)} (hi : k + 1 ≤ i.val) : parity (s i) = 0 := by
    have he : Even (s i).2.val := Nat.not_odd_iff_even.mp fun ho =>
      (not_lt_of_ge hi) ((hodd i).mp ho)
    change p (s i).2 = 0
    rw [hp, he.natCast_zmod_two]
  let tail (i : Fin (m + n)) := k + 1 ≤ i.val
  let e : Subtype tail ↪ Fin (m + n) := Function.Embedding.subtype tail
  let V := Submodule.span (ZMod 2) (Set.range fun i : Subtype tail => (s i).1)
  have hrange : Set.range (fun i : Subtype tail => (s i).1) =
      {v | ∃ i : Fin (m + n), k + 1 ≤ i.val ∧ v = (s i).1} := by
    ext v
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi.symm⟩, fun ⟨i, hi, hv⟩ => ⟨⟨i, hi⟩, hv.symm⟩⟩
  have hgV' : g.1 ∈ V := by simpa only [V, hrange] using hgV
  obtain ⟨I, hI, hIunique⟩ := (coverCount_eq_one_iff s g).mp (hs g)
  have hItail : ∀ i ∈ I, tail i := by
    by_contra! h
    obtain ⟨i, hi, hio⟩ := h
    let E := I.filter fun j => ¬ tail j
    let T := I.filter tail
    have hiE : i ∈ E := Finset.mem_filter.mpr ⟨hi, hio⟩
    have hsplit : (∑ j ∈ T, s j) + ∑ j ∈ E, s j = g :=
      (Finset.sum_filter_add_sum_filter_not I tail s).trans hI
    have hTfst : (∑ j ∈ T, s j).1 ∈ V := by
      rw [Prod.fst_sum]
      exact Submodule.sum_mem _ fun j hj =>
        Submodule.subset_span ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, rfl⟩
    have hEfst : (∑ j ∈ E, s j).1 ∈ V := by
      have h := congrArg Prod.fst hsplit
      rw [Prod.fst_add] at h
      rw [eq_sub_of_add_eq ((add_comm _ _).trans h)]
      exact V.sub_mem hgV' hTfst
    -- A linear combination over ℤ₂ selects exactly the terms of coefficient one.
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hEfst
    let F := (Finset.univ.filter fun j : Subtype tail => c j = 1).map e
    have hFtail (j : Fin (m + n)) (hj : j ∈ F) : tail j := by
      obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hj
      exact l.property
    have hFfst : (∑ j ∈ F, s j).1 = (∑ j ∈ E, s j).1 := by
      rw [Prod.fst_sum, Finset.sum_map, Finset.sum_filter, ← hc]
      apply Finset.sum_congr rfl
      intro j _
      have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases h01 (c j) with h | h <;> simp [e, h]
    have hF0 : parity (∑ j ∈ F, s j) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun j hj => hparityTail (hFtail j hj)
    have hT0 : parity (∑ j ∈ T, s j) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun j hj => hparityTail (Finset.mem_filter.mp hj).2
    have hg0 : parity g = 0 := by
      change p g.2 = 0
      rw [hp, hg2.natCast_zmod_two]
    have hE0 : parity (∑ j ∈ E, s j) = 0 := by
      simpa only [map_add, hT0, zero_add, hg0] using congrArg parity hsplit
    -- Replace one odd term so that the prefix sum agrees with the tail sum also in the
    -- second coordinate. The new coordinate must have the same parity as the old one.
    have hio' := (hodd i).2 (Nat.lt_of_not_ge hio)
    have hpi : p (s i).2 = 1 := (hp _).trans hio'.natCast_zmod_two
    let A := ∑ j ∈ E.erase i, s j
    let B := ∑ j ∈ F, s j
    have hA : A + s i = ∑ j ∈ E, s j := Finset.sum_erase_add E s hiE
    have hA1 : p A.2 + 1 = 0 := by
      change parity A + 1 = 0
      simpa only [map_add, show parity (s i) = 1 from hpi, hE0] using congrArg parity hA
    let b := B.2 - A.2
    have hb1 : p b = 1 := by
      dsimp only [b]
      rw [map_sub, show p B.2 = 0 from hF0, ← hA1, add_sub_cancel_left]
    have hu : IsUnit (s i).2 := by
      rw [← ZMod.natCast_zmod_val (s i).2, ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two hn,
        ← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact hio'
    let d := (↑hu.unit⁻¹ : ZMod (2 ^ n)) * b
    have hd : d * (s i).2 = b := by
      rw [← hu.unit_spec, mul_comm, Units.mul_inv_cancel_left]
    have hd1 : p d = 1 := by
      simpa only [map_mul, hpi, mul_one, hb1] using congrArg p hd
    let a : ℤ := d.val
    have ha : Odd a := by
      change Odd (d.val : ℤ)
      exact_mod_cast (ZMod.natCast_eq_one_iff_odd.mp ((hp _).symm.trans hd1))
    have hax : (a • s i).1 = (s i).1 := by
      funext j
      change a • (s i).1 j = (s i).1 j
      rw [zsmul_eq_mul, ha.intCast_zmod_two, one_mul]
    have hay : (a • s i).2 = b := by
      change a • (s i).2 = b
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hd]
    let s' := Function.update s i (a • s i)
    have hs' := isPerfectMCover_one_update_zsmul_odd hs i ha
    have hEs' : ∑ j ∈ E, s' j = B := by
      have hErase : ∑ j ∈ E.erase i, s' j = A := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [← Finset.sum_erase_add E s' hiE, hErase, show s' i = a • s i from Function.update_self ..]
      apply Prod.ext
      · rw [Prod.fst_add, hax, ← Prod.fst_add, hA]
        exact hFfst.symm
      · rw [Prod.snd_add, hay, add_sub_cancel]
    have hiF : i ∉ F := fun hiF => hio (hFtail i hiF)
    have hFs' : ∑ j ∈ F, s' j = B := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Function.update_of_ne (ne_of_mem_of_not_mem hj hiF) _ _
    obtain ⟨J, _, hJ⟩ := (coverCount_eq_one_iff s' B).mp (hs' B)
    exact hiF ((hJ E hEs').trans (hJ F hFs').symm ▸ hiE)
  apply (coverCount_eq_one_iff _ _).mpr
  have hmap : (I.subtype tail).map e = I := Finset.subtype_map_of_mem hItail
  refine ⟨I.subtype tail, ?_, ?_⟩
  · change ∑ j ∈ I.subtype tail, s (e j) = g
    rwa [← Finset.sum_map (I.subtype tail) e s, hmap]
  · intro J hJ
    apply Finset.map_injective e
    rw [hmap]
    apply hIunique
    change (∑ j ∈ J.map e, s j) = g
    rw [Finset.sum_map]
    exact hJ

end MetaMathlibExt
