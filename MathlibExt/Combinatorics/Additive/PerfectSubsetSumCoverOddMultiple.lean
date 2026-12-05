/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Combinatorics.Additive.PerfectCoverPrescribedOddCoordinates
import MathlibExt.Combinatorics.Additive.PerfectCoverUniqueSubsetSums
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover

/-!
# Odd-multiple replacement in perfect subset-sum covers

Replacing the first entry of a perfect $2^k$-cover of an abelian group by an odd multiple
preserves the cover. For a finite indexed perfect $1$-cover, one may replace any entry, or
multiply each entry by its own odd integer, without losing perfectness.

## References

* John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power of 2*,
  Journal of Integer Sequences 28 (2025), Article 25.7.8, pp. 1–18, Theorem 10 and Lemma 11 (p. 6).
  The indexed replacements use `coverCount_reindex` from
  `MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover`.
-/

namespace MetaMathlibExt

open PerfectSubsetSumCover

/-- **Replacing an entry of a perfect $2^k$-cover by an odd multiple.** Let $G$ be an abelian
group, let $k$ and $N$ be natural numbers, and let $a, b, s_1, \dots, s_N \in G$. If the family
$(a, s_1, \dots, s_N)$ is a perfect $2^k$-cover of $G$ and $b = (2j + 1)a$ for some integer $j$,
then the family $(b, s_1, \dots, s_N)$ is also a perfect $2^k$-cover of $G$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Lemma 11
(`jis-2025-25.7.8-lem-11`). The paper's `|G| = 2^n` and length `n + k` are not needed. -/
public theorem isPerfectMCover_cons_oddMultiple {G : Type*} [AddCommGroup G]
    [DecidableEq G] {k N : ℕ} {a b : G} {s : Fin N → G}
    (hs : IsPerfectMCover (2 ^ k) (Fin.cons a s : Fin (N + 1) → G))
    (hab : ∃ j : ℤ, b = (2 * j + 1) • a) :
    IsPerfectMCover (2 ^ k) (Fin.cons b s : Fin (N + 1) → G) := by
  obtain ⟨j, rfl⟩ := hab
  have hstep (x : G) : coverCount s (x + a) + coverCount s x = 2 ^ k := by
    simpa only [coverCount_cons, add_sub_cancel_right] using hs (x + a)
  -- Full counts at successive arguments agree, so their common tail count cancels.
  have hperiod : Function.Periodic (coverCount s) ((2 : ℤ) • a) := by
    intro x
    rw [two_zsmul, ← add_assoc]
    exact Nat.add_right_cancel (calc
      coverCount s (x + a + a) + coverCount s (x + a) = 2 ^ k := hstep (x + a)
      _ = coverCount s (x + a) + coverCount s x := (hstep x).symm
      _ = coverCount s x + coverCount s (x + a) := Nat.add_comm ..)
  intro g
  have hshift : coverCount s (g - a - (2 * j) • a) = coverCount s (g - a) := by
    simpa only [mul_comm (2 : ℤ) j, mul_zsmul] using hperiod.sub_zsmul_eq (x := g - a) j
  rw [coverCount_cons, add_zsmul, one_zsmul, sub_add_eq_sub_sub, sub_right_comm, hshift,
    ← coverCount_cons]
  exact hs g

/-- **Odd replacement in an indexed perfect cover.** In a finite indexed perfect $1$-cover
of an abelian group, replacing one entry by an odd integer multiple of itself preserves
perfectness.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 10, (1) ⇒ (2) (p. 6),
for an indexed family (Lemma 11 with `k = 0`). The paper's `|G| = 2^n` and family length are
not needed. -/
public theorem isPerfectMCover_one_update_zsmul_odd {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G] {s : ι → G} (hs : IsPerfectMCover 1 s) (i : ι)
    {c : ℤ} (hc : Odd c) : IsPerfectMCover 1 (Function.update s i (c • s i)) := by
  let _ : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ι)).ne'
  let e₀ : Fin (k + 1) ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  let e : Fin (k + 1) ≃ ι := (Equiv.swap 0 (e₀.symm i)).trans e₀
  have he : e 0 = i := by simp [e]
  let t : Fin k → G := fun j => s (e j.succ)
  have hcons : s ∘ e = Fin.cons (s i) t := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [he]
    · simp [t]
  have hupdate : Function.update s i (c • s i) ∘ e = Fin.cons (c • s i) t := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [he]
    · have hne : e l.succ ≠ i := by
        rw [← he]
        exact fun h => Fin.succ_ne_zero _ (e.injective h)
      simp [hne, t]
  have hbase : IsPerfectMCover (2 ^ 0) (Fin.cons (s i) t) := by
    intro g
    rw [← hcons, coverCount_reindex]
    exact hs g
  have hscaled := isPerfectMCover_cons_oddMultiple hbase (b := c • s i) (by
    obtain ⟨j, hj⟩ := hc
    exact ⟨j, by rw [hj, two_mul]⟩)
  intro g
  rw [← coverCount_reindex e, hupdate]
  exact hscaled g

/-- **Odd rescaling of an indexed perfect cover.** In a finite indexed perfect $1$-cover of
an abelian group, multiplying each entry by its own odd integer preserves perfectness.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 10 and Lemma 11 (p. 6),
by repeated odd replacement. -/
public theorem isPerfectMCover_one_zsmul {ι G : Type*} [Fintype ι] [AddCommGroup G]
    [DecidableEq G] {s : ι → G} (hs : IsPerfectMCover 1 s) (c : ι → ℤ) (hc : ∀ i, Odd (c i)) :
    IsPerfectMCover 1 (fun i => c i • s i) := by
  classical
  have h (I : Finset ι) : IsPerfectMCover 1 (fun i => if i ∈ I then c i • s i else s i) := by
    induction I using Finset.induction_on with
    | empty => simpa using hs
    | @insert i I hi hI =>
      have heq : Function.update (fun j => if j ∈ I then c j • s j else s j) i (c i • s i) =
          (fun j => if j ∈ insert i I then c j • s j else s j) := by
        funext j
        by_cases hji : j = i <;> simp [hji]
      rw [← heq]
      simpa only [hi, ite_false] using isPerfectMCover_one_update_zsmul_odd hI i (hc i)
  simpa using h Finset.univ

-- Use uniqueness of indexed subset sums to pass between the indexed and set versions.
private theorem perfect_iff_bijective {ι G : Type*} [Fintype ι] [AddCommGroup G] [DecidableEq G]
    (s : ι → G) : IsPerfectMCover 1 s ↔ Function.Bijective (fun I : Finset ι => ∑ i ∈ I, s i) := by
  rw [Function.bijective_iff_existsUnique]
  exact forall_congr' (coverCount_eq_one_iff s)

private theorem perfect_image {ι G : Type*} [Fintype ι] [AddCommGroup G] [DecidableEq G]
    {s : ι → G} (hs : IsPerfectMCover 1 s) : IsPerfectCover (Finset.univ.image s) := by
  classical
  have hi := ((perfect_iff_bijective s).mp hs).1
  have hinj : Function.Injective s := by
    intro i j hij
    have h : ({i} : Finset ι) = {j} := hi (by simpa only [Finset.sum_singleton] using hij)
    exact Finset.singleton_inj.mp h
  let e : ι ≃ ↥(Finset.univ.image s) := (Equiv.ofInjective s hinj).trans
    (Equiv.subtypeEquivRight fun x => by simp [Finset.mem_image, Set.mem_range])
  intro g
  rw [← coverCount_reindex e]
  exact hs g

private theorem perfect_card {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {S : Finset G} (hS : IsPerfectCover S) : 2 ^ S.card = Fintype.card G := by
  have h := Fintype.card_congr (Equiv.ofBijective _
    ((perfect_iff_bijective fun x : S => (x : G)).mp hS))
  simpa only [Fintype.card_finset, Fintype.card_coe] using h

private theorem replace_of_oddMultiple {G : Type*} [AddCommGroup G] [DecidableEq G]
    {a b : G} (hab : ∃ j : ℤ, b = (2 * j + 1) • a) {S : Finset G}
    (hS : IsPerfectCover S) (ha : a ∈ S) : IsPerfectCover (insert b (S.erase a)) := by
  obtain ⟨j, rfl⟩ := hab
  let i : S := ⟨a, ha⟩
  let f := Function.update (fun x : S => (x : G)) i ((2 * j + 1) • a)
  have hf : IsPerfectMCover 1 f := isPerfectMCover_one_update_zsmul_odd hS i
    (show Odd (2 * j + 1) from ⟨j, by rw [two_mul]⟩)
  convert perfect_image hf using 1
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨hne, hx⟩)
    · exact ⟨i, Function.update_self ..⟩
    · exact ⟨⟨x, hx⟩, Function.update_of_ne (fun h => hne (congrArg Subtype.val h)) ..⟩
  · rintro ⟨y, rfl⟩
    by_cases hy : y = i
    · simp [f, hy]
    · have hya : (y : G) ≠ a := fun h => hy (Subtype.ext h)
      simp [f, hy, hya, y.property]

-- If one entry lies in a subgroup and the other has nonzero class, choose covers in the
-- subgroup and quotient that contain the respective entries. Lift the latter entry as itself.
private theorem exists_perfectCover_pair_of_mem_notMem {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G] {n : ℕ} (hG : Fintype.card G = 2 ^ n) (H : AddSubgroup G)
    {a b : G} (ha : a ≠ 0) (haH : a ∈ H) (hbH : b ∉ H) :
    ∃ S : Finset G, IsPerfectCover S ∧ a ∈ S ∧ b ∈ S := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hcard : Nat.card G = 2 ^ n := by simpa only [Nat.card_eq_fintype_card] using hG
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (hcard ▸ H.card_addSubgroup_dvd_card)
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (hcard ▸ H.card_quotient_dvd_card)
  let π := QuotientAddGroup.mk' H
  have hπb : π b ≠ 0 := fun hb => hbH ((QuotientAddGroup.eq_zero_iff (N := H) b).mp hb)
  let aH : H := ⟨a, haH⟩
  obtain ⟨A, hA, haA⟩ := (exists_isPerfectCover_mem
    (by simpa only [Nat.card_eq_fintype_card] using hm)).2 aH (fun h => ha (congrArg Subtype.val h))
  obtain ⟨B, hB, hbB⟩ := (exists_isPerfectCover_mem
    (by simpa only [Nat.card_eq_fintype_card] using hr)).2 (π b) hπb
  choose lift hlift using (QuotientAddGroup.mk'_surjective H : Function.Surjective π)
  let t (j : B) : G := if (j : G ⧸ H) = π b then b else lift j
  have ht (j : B) : π (t j) = j := by
    by_cases h : (j : G ⧸ H) = π b
    · simpa only [t, ite_eq_left h] using h.symm
    · simpa only [t, ite_eq_right h] using hlift j
  let s : A ⊕ B → G := Sum.elim (fun i => ((i : H) : G)) t
  have hAs := ((perfect_iff_bijective fun i : A => (i : H)).mp hA).2
  have hBs := ((perfect_iff_bijective fun j : B => (j : G ⧸ H)).mp hB).2
  have hsurj : Function.Surjective (fun I : Finset (A ⊕ B) => ∑ i ∈ I, s i) := by
    intro g
    obtain ⟨J, hJ⟩ := hBs (π g)
    let u := ∑ j ∈ J, t j
    have hgu : g - u ∈ H := by
      apply (QuotientAddGroup.eq_zero_iff (N := H) _).mp
      change π (g - u) = 0
      rw [map_sub, show π u = π g by simpa only [u, map_sum, ht] using hJ, sub_self]
    obtain ⟨I, hI⟩ := hAs ⟨g - u, hgu⟩
    have hI' : (∑ i ∈ I, ((i : H) : G)) = g - u := by
      change (∑ i ∈ I, H.subtype (i : H)) = g - u
      rw [← map_sum H.subtype]
      exact congrArg Subtype.val hI
    refine ⟨I.disjSum J, ?_⟩
    simp only [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, Finset.toLeft_disjSum,
      Finset.toRight_disjSum, s, Sum.elim_inl, Sum.elim_inr, hI']
    exact sub_add_cancel g u
  have hsize : Fintype.card (Finset (A ⊕ B)) = Fintype.card G := by
    rw [Fintype.card_finset, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, pow_add,
      perfect_card hA, perfect_card hB, mul_comm]
    simpa only [Nat.card_eq_fintype_card] using H.card_eq_card_quotient_mul_card_addSubgroup.symm
  have hs : IsPerfectMCover 1 s := (perfect_iff_bijective s).mpr
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hsize⟩)
  refine ⟨Finset.univ.image s, perfect_image hs, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨Sum.inl ⟨aH, haA⟩, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨Sum.inr ⟨π b, hbB⟩, Finset.mem_univ _, by simp [s, t]⟩

private theorem exists_perfectCover_pair_of_not_oddMultiple {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G] {n : ℕ} (hG : Fintype.card G = 2 ^ n) {a b : G}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : ¬ ∃ j : ℤ, b = (2 * j + 1) • a) :
    ∃ S : Finset G, IsPerfectCover S ∧ a ∈ S ∧ b ∈ S := by
  by_cases h : b ∈ AddSubgroup.zmultiples a
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    have hkEven : Even k := by
      rcases Int.even_or_odd k with he | ⟨j, hj⟩
      · exact he
      · exact (hab ⟨j, by rw [hk.symm, hj, two_mul]⟩).elim
    let H := AddSubgroup.zmultiples ((2 : ℤ) • a)
    have hbH : b ∈ H := by
      obtain ⟨j, hj⟩ := hkEven
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨j, by rw [smul_smul, mul_two, ← hj, hk]⟩
    have haH : a ∉ H := by
      intro hamem
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hamem
      have hzero : (2 * j - 1) • a = 0 := by
        rw [sub_zsmul, one_zsmul, mul_comm (2 : ℤ), mul_zsmul, hj, add_neg_cancel]
      have hdiv := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hzero
      have hd : addOrderOf a ∣ 2 ^ n := hG ▸ addOrderOf_dvd_card (x := a)
      obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      cases m with
      | zero => exact ha (AddMonoid.addOrderOf_eq_one_iff.mp (by simpa only [pow_zero] using hm))
      | succ m =>
        have hd₂ : 2 ∣ addOrderOf a := by
          rw [hm, pow_succ]
          exact dvd_mul_left ..
        have he : (2 : ℤ) ∣ (addOrderOf a : ℤ) := by exact_mod_cast hd₂
        have := he.trans hdiv
        omega
    obtain ⟨S, hS, hbS, haS⟩ := exists_perfectCover_pair_of_mem_notMem hG H hb hbH haH
    exact ⟨S, hS, haS, hbS⟩
  · exact exists_perfectCover_pair_of_mem_notMem hG (AddSubgroup.zmultiples a) ha
      (AddSubgroup.mem_zmultiples a) h

/-- **Odd multiples and replacement in perfect covers.** Let $G$ be a finite abelian group of order
$2^n$ and let $a, b \in G$ be nonzero. Then $b = (2j+1)a$ for some integer $j$ if and only if, for
every perfect cover $S$ of $G$ with $a \in S$, the set $(S \setminus \{a\}) \cup \{b\}$ is again a
perfect cover of $G$. If moreover $a \ne b$, then $b = (2j+1)a$ for some integer $j$ if and only if
no perfect cover of $G$ contains both $a$ and $b$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 10
(`jis-2025-25.7.8-thm-10`). `a, b ≠ 0` added and `a ≠ b` added for (3): for `a = 0, b ≠ 0`
conditions (2) and (3) hold vacuously while (1) fails, and for `a = b ≠ 0` condition (3)
fails (Theorem 1 puts `a` in a perfect cover) while (1) holds. -/
public theorem oddMultiple_iff_perfectCover_replace {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G] {n : ℕ} (hG : Fintype.card G = 2 ^ n) {a b : G} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ((∃ j : ℤ, b = (2 * j + 1) • a) ↔
      ∀ S : Finset G, IsPerfectCover S → a ∈ S → IsPerfectCover (insert b (S.erase a))) ∧
    (a ≠ b → ((∃ j : ℤ, b = (2 * j + 1) • a) ↔
      ∀ S : Finset G, IsPerfectCover S → ¬ (a ∈ S ∧ b ∈ S))) := by
  have hnoPairOfReplace
      (h : ∀ S : Finset G, IsPerfectCover S → a ∈ S → IsPerfectCover (insert b (S.erase a)))
      (hne : a ≠ b) (S : Finset G) (hS : IsPerfectCover S) : ¬ (a ∈ S ∧ b ∈ S) := by
    rintro ⟨haS, hbS⟩
    have hT := h S hS haS
    rw [Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hbS⟩)] at hT
    have hcard := Nat.pow_right_injective (by decide : 2 ≤ 2)
      ((perfect_card hS).trans (perfect_card hT).symm)
    exact (Finset.card_erase_lt_of_mem haS).ne hcard.symm
  have hoddOfNoPair
      (h : ∀ S : Finset G, IsPerfectCover S → ¬ (a ∈ S ∧ b ∈ S)) :
      ∃ j : ℤ, b = (2 * j + 1) • a := by
    by_contra hodd
    obtain ⟨S, hS, haS, hbS⟩ := exists_perfectCover_pair_of_not_oddMultiple hG ha hb hodd
    exact h S hS ⟨haS, hbS⟩
  refine ⟨⟨fun h S hS haS => replace_of_oddMultiple h hS haS, ?_⟩, fun hne => ⟨?_, hoddOfNoPair⟩⟩
  · intro h
    by_cases hne : a = b
    · exact ⟨0, by simp [hne]⟩
    · exact hoddOfNoPair (hnoPairOfReplace h hne)
  · intro h
    exact hnoPairOfReplace (fun _ hS haS => replace_of_oddMultiple h hS haS) hne

end MetaMathlibExt
