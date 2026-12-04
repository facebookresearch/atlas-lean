/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Embedding
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverOddMultiple
import MathlibExt.Combinatorics.Additive.PerfectCoverUniqueSubsetSums

/-!
# The even tail of a perfect cover

For a perfect $1$-cover of $(\mathbb{Z}_2)^m \oplus \mathbb{Z}_{2^n}$ whose odd second
coordinates are precisely the first $k+1$ entries, with $k+1 \le m+n$, the remaining entries
cover every element with even second coordinate and first coordinate in their first-coordinate
span exactly once. The proof uses the odd replacement argument from Lemma 23 directly, without
first computing the dimension of that span. Under the same hypotheses, the span of the sums of
pairs with the first odd entry complements the tail span, and the two dimensions are $k$ and
$m-k$.

## References

* John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power of 2*,
  Journal of Integer Sequences 28 (2025), Article 25.7.8, pp. 1–18, Lemma 24 (p. 13).
  The proof uses the odd replacement argument of Lemma 23 (pp. 12–13), which uses
  Theorem 10 (p. 6). The complementary-span result is Lemma 23 (pp. 12–13).
* The indexed replacement is `isPerfectMCover_one_update_zsmul_odd` from
  `MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverOddMultiple`.
-/

namespace MetaMathlibExt

open PerfectSubsetSumCover

private theorem pow_exponent_pos_of_odd_val {n : ℕ} {y : ZMod (2 ^ n)} (hy : Odd y.val) :
    0 < n := by
  by_contra! hn
  have hn' : n = 0 := by omega
  subst n
  obtain ⟨j, hj⟩ := hy
  have hval := ZMod.val_lt y
  simp only [pow_zero] at hval
  omega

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
  let i₀ : Fin (m + n) := ⟨0, by omega⟩
  have hn : 0 < n := pow_exponent_pos_of_odd_val ((hodd i₀).2 (Nat.succ_pos k))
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

/-- **Spans of the odd and even entries of a perfect cover.** Let $m$, $n$ and $k$ be natural
numbers with $k + 1 \le m + n$, and let $s = (s_1, \dots, s_{m+n})$, $s_i = (x_i, y_i)$, be a
family in $(\mathbb{Z}_2)^m \oplus \mathbb{Z}_{2^n}$ that is a perfect $1$-cover: every element of
the group is the sum of the $s_i$ over exactly one set of indices. Suppose that $y_i$, read as an
integer in $\{0, \dots, 2^n - 1\}$, is odd exactly when $i \le k + 1$. Let $U$ be the
$\mathbb{Z}_2$-span of $x_1 + x_2, \dots, x_1 + x_{k+1}$ and $V$ the $\mathbb{Z}_2$-span of
$x_{k+2}, \dots, x_{m+n}$ in $(\mathbb{Z}_2)^m$. Then $\dim U = k$, $\dim V = m - k$,
$U \cap V = 0$ and $U + V = (\mathbb{Z}_2)^m$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Lemma 23
(`jis-2025-25.7.8-lem-23`). Indices are `0`-based (`i < k + 1` are the odd ones, and
`k + 1 ≤ m + n` makes `y_1, …, y_{k+1}` exist); the perfect cover is an indexed family
(perfect covers have distinct entries); `(ℤ₂)^m = U ⊕ V` is stated as `U ⊔ V = ⊤`. -/
public theorem perfectCover_odd_even_span {m n k : ℕ} (hk : k + 1 ≤ m + n)
    {s : Fin (m + n) → (Fin m → ZMod 2) × ZMod (2 ^ n)} (hs : IsPerfectMCover 1 s)
    (hodd : ∀ i : Fin (m + n), Odd (s i).2.val ↔ i.val < k + 1) :
    let U := Submodule.span (ZMod 2)
      {v | ∃ i : Fin (m + n), 1 ≤ i.val ∧ i.val < k + 1 ∧ v = (s ⟨0, by omega⟩).1 + (s i).1}
    let V := Submodule.span (ZMod 2) {v | ∃ i : Fin (m + n), k + 1 ≤ i.val ∧ v = (s i).1}
    Module.finrank (ZMod 2) U = k ∧ Module.finrank (ZMod 2) V = m - k ∧ U ⊓ V = ⊥ ∧ U ⊔ V = ⊤ := by
  classical
  dsimp only
  let e := Fin.castLEEmb hk
  let u (j : Fin k) := (s (e 0)).1 + (s (e j.succ)).1
  let U := Submodule.span (ZMod 2) (Set.range u)
  let V := Submodule.span (ZMod 2) {v | ∃ i : Fin (m + n), k + 1 ≤ i.val ∧ v = (s i).1}
  have hU : Set.range u =
      {v | ∃ i : Fin (m + n), 1 ≤ i.val ∧ i.val < k + 1 ∧ v = (s ⟨0, by omega⟩).1 + (s i).1} := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j.succ, Nat.succ_pos _, j.succ.isLt, rfl⟩
    · rintro ⟨i, hi₁, hi₂, rfl⟩
      let j : Fin k := ⟨i.val - 1, by omega⟩
      have he : e j.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
      exact ⟨j, by simp only [u, he]; rfl⟩
  rw [← hU]
  change Module.finrank (ZMod 2) U = k ∧ Module.finrank (ZMod 2) V = m - k ∧
    U ⊓ V = ⊥ ∧ U ⊔ V = ⊤
  let p := ZMod.castHom (dvd_pow_self 2 (pow_exponent_pos_of_odd_val ((hodd (e 0)).2
    (Nat.succ_pos k))).ne') (ZMod 2)
  let A := (Fin m → ZMod 2) × ZMod (2 ^ n)
  let parity : A →+ ZMod 2 := p.toAddMonoidHom.comp (AddMonoidHom.snd _ _)
  have hp (g : A) : parity g = (g.2.val : ZMod 2) := by
    change p g.2 = _
    exact (ZMod.castHom_apply g.2).trans (ZMod.natCast_val g.2).symm
  have hpOdd (i : Fin (k + 1)) : parity (s (e i)) = 1 :=
    (hp _).trans ((hodd (e i)).2 i.isLt).natCast_zmod_two
  have hpEven {i : Fin (m + n)} (hi : k + 1 ≤ i.val) : parity (s i) = 0 :=
    (hp _).trans <| (Nat.not_odd_iff_even.mp fun h =>
      (not_lt_of_ge hi) ((hodd i).1 h)).natCast_zmod_two
  let pick (c : Fin (k + 1) → ZMod 2) := Finset.univ.filter fun i => c i = 1
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hpick {M : Type} [AddCommMonoid M] [Module (ZMod 2) M]
      (f : Fin (k + 1) → M) (c : Fin (k + 1) → ZMod 2) :
      ∑ i ∈ pick c, f i = ∑ i, c i • f i := by
    dsimp only [pick]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      rcases h01 (c i) with h | h <;> simp [h]
  have hfst (c : Fin (k + 1) → ZMod 2) :
      (∑ i ∈ (pick c).map e, s i).1 = ∑ i, c i • (s (e i)).1 := by
    rw [Finset.sum_map, Prod.fst_sum]
    exact hpick (fun i => (s (e i)).1) c
  have hpar (c : Fin (k + 1) → ZMod 2) :
      parity (∑ i ∈ (pick c).map e, s i) = ∑ i, c i := by
    simp only [Finset.sum_map, map_sum, hpOdd]
    simpa only [smul_eq_mul, mul_one] using hpick (fun _ => (1 : ZMod 2)) c
  -- Parity determines the coefficient of the first odd entry from the others.
  have hpair (c : Fin (k + 1) → ZMod 2) (hc : ∑ i, c i = 0) :
      ∑ i, c i • (s (e i)).1 = ∑ i : Fin k, c i.succ • u i := by
    rw [Fin.sum_univ_succ] at hc ⊢
    have hc₀ := eq_neg_of_add_eq_zero_left hc
    simp only [u, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hc₀,
      ZMod.neg_eq_self_mod_two]
  have hcover (g : A) := (coverCount_eq_one_iff s g).1
    ((isPerfectMCover_iff_coverCount 1 s).1 hs g)
  -- An even prefix sum in the tail span is also represented by a tail subset.
  have hker (c : Fin (k + 1) → ZMod 2) (hc : ∑ i, c i = 0)
      (hv : (∑ i, c i • (s (e i)).1) ∈ V) : ∀ i, c i = 0 := by
    let I := (pick c).map e
    let g := ∑ i ∈ I, s i
    have hgV : g.1 ∈ V := by rwa [hfst]
    have hg₂ : Even g.2.val := by
      apply ZMod.natCast_eq_zero_iff_even.mp
      rw [← hp, show parity g = ∑ i, c i from hpar c, hc]
    let T := {i : Fin (m + n) // k + 1 ≤ i.val}
    let et : T ↪ Fin (m + n) := Function.Embedding.subtype _
    obtain ⟨J, hJ, _⟩ := (coverCount_eq_one_iff (fun i : T => s i) g).1
      (perfectCover_even_tail_coverCount hk hs hodd g hgV hg₂)
    have hJ' : ∑ i ∈ J.map et, s i = g := by
      rw [Finset.sum_map]
      exact hJ
    obtain ⟨K, _, hK⟩ := hcover g
    have hIJ : I = J.map et := (hK I rfl).trans (hK _ hJ').symm
    intro i
    rcases h01 (c i) with h | h
    · exact h
    · have hi : e i ∈ I := Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      rw [hIJ] at hi
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
      exact (not_lt_of_ge (show k + 1 ≤ (e i).val from hj ▸ j.property) i.isLt).elim
  have hu (d : Fin k → ZMod 2) (hd : (∑ i, d i • u i) ∈ V) : ∀ i, d i = 0 := by
    let c : Fin (k + 1) → ZMod 2 := Fin.cons (α := fun _ => ZMod 2) (-∑ i, d i) d
    have hc : ∑ i, c i = 0 := by
      simp only [c, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_add_cancel]
    exact fun i => hker c hc (by rwa [hpair c hc]) i.succ
  have hi : LinearIndependent (ZMod 2) u := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => hu c ?_
    rw [hc]
    exact V.zero_mem
  have hinf : U ⊓ V = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro v hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hv.1
    have hz := hu c (hc ▸ hv.2)
    simpa [hz] using hc.symm
  have hsup : U ⊔ V = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨I, hI, _⟩ := hcover (v, 0)
    let c (i : Fin (k + 1)) : ZMod 2 := if e i ∈ I then 1 else 0
    let tail (i : Fin (m + n)) := k + 1 ≤ i.val
    have hmap : (pick c).map e = I.filter (fun i => ¬ tail i) := by
      ext j
      simp only [pick, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        c, ite_eq_left_iff, zero_ne_one, imp_false, not_not, tail]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, not_le_of_gt i.isLt⟩
      · intro hj
        exact ⟨⟨j.val, Nat.lt_of_not_ge hj.2⟩, hj.1, Fin.ext rfl⟩
    have hsplit : (∑ i ∈ I.filter tail, s i) + ∑ i ∈ (pick c).map e, s i = (v, 0) :=
      hmap ▸ (Finset.sum_filter_add_sum_filter_not I tail s).trans hI
    have ht₀ : parity (∑ i ∈ I.filter tail, s i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => hpEven (Finset.mem_filter.mp hi).2
    have hc : ∑ i, c i = 0 := by
      simpa only [map_add, ht₀, zero_add, hpar, hp (v, 0), ZMod.val_zero, Nat.cast_zero]
        using congrArg parity hsplit
    have hv : (∑ i ∈ I.filter tail, s i).1 ∈ V := by
      rw [Prod.fst_sum]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
    have hu' : (∑ i ∈ (pick c).map e, s i).1 ∈ U := by
      rw [hfst, hpair c hc]
      exact (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).2 ⟨_, rfl⟩
    have hsplit' := congrArg Prod.fst hsplit
    simp only [Prod.fst_add] at hsplit'
    change _ + _ = v at hsplit'
    rw [← hsplit', add_comm]
    exact Submodule.add_mem_sup hu' hv
  have hdimU : Module.finrank (ZMod 2) U = k := by simpa using finrank_span_eq_card hi
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin,
    hdimU] at hdim
  exact ⟨hdimU, by omega, hinf, hsup⟩

end MetaMathlibExt
