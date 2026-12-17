/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moduli with exactly `φ L` units of even order `L`

`MetaMathlibExt.card_orderOf_eq_totient_classification` shows that if `(ZMod n)ˣ` has exactly
`φ L` elements of an even order `L > 0`, then `n = 4` and `L = 2`, or `n = t * q` with `t ∈ {1, 2}`
and `q` an odd prime power with `L ∣ φ q`.
`MetaMathlibExt.eq_of_card_small_bases_orderOf_six_eq_two` derives from it the moduli with exactly
two bases `1 ≤ b < n` of order six.

## Implementation notes

Let `g` have order `L`. The cyclic group `zpowers g` holds `φ L` elements of order `L`, so it holds
all of them. If an element `h` of order two lay outside `zpowers g`, then `x * h` would have order
`L` for each of these `φ L` elements `x`, which would give `2 * φ L` elements of order `L`. So every
element of order two lies in `zpowers g`, which has only one, and `(ZMod n)ˣ` has a single element
of order two. That rules out `n = a * b` with coprime `a, b ≥ 3`, where `-1` and the unit that is
`-1` modulo `a` and `1` modulo `b` both have order two, and `n = 2 ^ k` with `k ≥ 3`, where `-1` and
`2 ^ (k - 1) + 1` both have order two. What is left is `4`, `q` and `2 * q`.

For `L = 6`, the bases of order six are the residues of the units of order six, so there are
`2 = φ 6` units of order six, and `6 ∣ φ (p ^ k)` forces `p = 3` with `k ≥ 2`, or `p % 6 = 1`.

## References

* [R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*
  (Corollary 5, p. 35; Lemma 33, p. 38)][booth2025matched]
-/

namespace MetaMathlibExt

@[expose] public section

open Subgroup

/-- In a finite commutative group with exactly `φ L` elements of an even order `L > 0`, any two
elements of order `2` are equal. -/
private theorem eq_of_orderOf_eq_two {G : Type*} [CommGroup G] [Fintype G] {L : ℕ}
    (hL0 : 0 < L) (hL : 2 ∣ L)
    (hE : (Finset.univ.filter fun u : G => orderOf u = L).card = L.totient)
    {h₁ h₂ : G} (h1 : orderOf h₁ = 2) (h2 : orderOf h₂ = 2) : h₁ = h₂ := by
  classical
  have htot := Nat.totient_pos.mpr hL0
  obtain ⟨g, hg⟩ : ∃ g : G, orderOf g = L := by
    have : 0 < (Finset.univ.filter fun u : G => orderOf u = L).card := hE ▸ htot
    obtain ⟨g, hg⟩ := Finset.card_pos.mp this
    exact ⟨g, (Finset.mem_filter.mp hg).2⟩
  have hcardH : Fintype.card (zpowers g) = L := by rw [Fintype.card_zpowers, hg]
  have hA : (Finset.univ.filter fun x : zpowers g => orderOf x = L).card = L.totient :=
    IsCyclic.card_orderOf_eq_totient (by rw [hcardH])
  -- Every element of order `2` lies in `zpowers g`.
  have hin : ∀ h : G, orderOf h = 2 → h ∈ zpowers g := by
    intro h hh
    by_contra hnot
    have hord : ∀ x : zpowers g, orderOf x = L → orderOf ((x : G) * h) = L := by
      intro x hx
      have hxG : orderOf (x : G) = L := by rw [Subgroup.orderOf_coe, hx]
      rw [orderOf_eq_iff hL0]
      refine ⟨?_, fun m hmL hm0 hm => ?_⟩
      · have hxL : (x : G) ^ L = 1 := hxG ▸ pow_orderOf_eq_one (x : G)
        rw [mul_pow, hxL, one_mul]
        exact orderOf_dvd_iff_pow_eq_one.mp (hh ▸ hL)
      · rw [mul_pow] at hm
        have hhm : h ^ m = ((x : G) ^ m)⁻¹ := eq_inv_of_mul_eq_one_right hm
        have hmem : h ^ m ∈ zpowers g := hhm ▸ inv_mem (pow_mem x.2 m)
        have hcases : h ^ m = 1 ∨ h ^ m = h := by
          rw [← pow_mod_orderOf, hh]
          rcases Nat.mod_two_eq_zero_or_one m with h0 | h0 <;> simp [h0]
        rcases hcases with h0 | h0
        · rw [h0] at hhm
          exact pow_ne_one_of_lt_orderOf hm0.ne' (hxG ▸ hmL) (inv_eq_one.mp hhm.symm)
        · exact hnot (h0 ▸ hmem)
    let A : Finset G :=
      (Finset.univ.filter fun x : zpowers g => orderOf x = L).map (Function.Embedding.subtype _)
    let B : Finset G := A.map (mulRightEmbedding h)
    have hAS : A ⊆ Finset.univ.filter fun u : G => orderOf u = L := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      simpa [Subgroup.orderOf_coe] using (Finset.mem_filter.mp hx).2
    have hBS : B ⊆ Finset.univ.filter fun u : G => orderOf u = L := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
      simpa using hord x (Finset.mem_filter.mp hx).2
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro y hyA hyB
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hyA
      obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hyB
      obtain ⟨x', -, rfl⟩ := Finset.mem_map.mp hz
      simp only [mulRightEmbedding_apply, Function.Embedding.coe_subtype] at hzy
      apply hnot
      have : h = (x' : G)⁻¹ * x := by rw [← hzy]; group
      rw [this]
      exact mul_mem (inv_mem x'.2) x.2
    have hcA : A.card = L.totient := by rw [Finset.card_map]; exact hA
    have hcB : B.card = L.totient := by rw [Finset.card_map]; exact hcA
    have hle := Finset.card_le_card (Finset.union_subset hAS hBS)
    rw [Finset.card_union_of_disjoint hdisj, hcA, hcB, hE] at hle
    omega
  -- `zpowers g` is cyclic, so only one of its elements has order `2`.
  have h2H : (Finset.univ.filter fun x : zpowers g => orderOf x = 2).card = 1 := by
    rw [IsCyclic.card_orderOf_eq_totient (by rw [hcardH]; exact hL)]
    rfl
  have key := Finset.card_le_one.mp h2H.le ⟨h₁, hin h₁ h1⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← Subgroup.orderOf_coe]; exact h1⟩)
    ⟨h₂, hin h₂ h2⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← Subgroup.orderOf_coe]; exact h2⟩)
  exact congrArg Subtype.val key

/-- If `n = a * b` for coprime `a, b ≥ 3`, then `(ZMod n)ˣ` has two different elements of
order `2`. -/
private theorem exists_ne_of_coprime {n a b : ℕ} (hn : n = a * b) (hab : a.Coprime b)
    (ha : 3 ≤ a) (hb : 3 ≤ b) :
    ∃ u v : (ZMod n)ˣ, orderOf u = 2 ∧ orderOf v = 2 ∧ u ≠ v := by
  subst hn
  have : Fact (2 < a) := ⟨by omega⟩
  have : Fact (2 < b) := ⟨by omega⟩
  have : Fact (2 < a * b) := ⟨by nlinarith⟩
  set e := ZMod.chineseRemainder hab
  set w : ZMod (a * b) := e.symm (-1, 1) with hw
  have hew : e w = (-1, 1) := by simp [hw]
  have hw2 : w * w = 1 := by
    apply e.injective
    rw [map_mul, map_one, hew]
    simp
  let W : (ZMod (a * b))ˣ := ⟨w, w, hw2, hw2⟩
  have hneg : e (-1) = (-1, -1) := by rw [map_neg, map_one]; rfl
  refine ⟨W, -1, ?_, ?_, ?_⟩
  · refine orderOf_eq_prime ?_ ?_
    · ext
      simp [W, sq, hw2]
    · intro h
      have h' : e (W : ZMod (a * b)) = e 1 := by rw [h]; rfl
      rw [map_one] at h'
      simp only [W, hew] at h'
      exact ZMod.neg_one_ne_one (congrArg Prod.fst h')
  · refine orderOf_eq_prime ?_ ?_
    · simp
    · intro h
      have h' := congrArg (fun u : (ZMod (a * b))ˣ => (u : ZMod (a * b))) h
      simp only [Units.val_neg, Units.val_one] at h'
      exact ZMod.neg_one_ne_one h'
  · intro h
    have h' : e (W : ZMod (a * b)) = e (-1) := by rw [h]; simp
    simp only [W, hew, hneg] at h'
    exact ZMod.neg_one_ne_one (congrArg Prod.snd h').symm

/-- For `k ≥ 3`, the group `(ZMod (2 ^ k))ˣ` has two different elements of order `2`. -/
private theorem exists_ne_two_pow {n k : ℕ} (hn : n = 2 ^ k) (hk : 3 ≤ k) :
    ∃ u v : (ZMod n)ˣ, orderOf u = 2 ∧ orderOf v = 2 ∧ u ≠ v := by
  subst hn
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have : Fact (2 < 2 ^ (j + 3)) := ⟨by
    have : 8 ≤ 2 ^ (j + 3) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (j + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩
  set w : ZMod (2 ^ (j + 3)) := ((2 ^ (j + 2) + 1 : ℕ) : ZMod (2 ^ (j + 3))) with hw
  have hw2 : w * w = 1 := by
    have : (2 ^ (j + 2) + 1) * (2 ^ (j + 2) + 1) = 2 ^ (j + 3) * (2 ^ (j + 1) + 1) + 1 := by ring
    rw [hw, ← Nat.cast_mul, this, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add, Nat.cast_one]
  let W : (ZMod (2 ^ (j + 3)))ˣ := ⟨w, w, hw2, hw2⟩
  refine ⟨W, -1, ?_, ?_, ?_⟩
  · refine orderOf_eq_prime ?_ ?_
    · ext
      simp [W, sq, hw2]
    · intro h
      have h' := congrArg (fun u : (ZMod (2 ^ (j + 3)))ˣ => (u : ZMod (2 ^ (j + 3)))) h
      simp only [W, Units.val_one, hw, Nat.cast_add, Nat.cast_one, add_eq_right] at h'
      rw [CharP.cast_eq_zero_iff (ZMod (2 ^ (j + 3))) (2 ^ (j + 3))] at h'
      exact absurd (Nat.le_of_dvd (by positivity) h')
        (by rw [not_le]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  · refine orderOf_eq_prime ?_ ?_
    · simp
    · intro h
      have h' := congrArg (fun u : (ZMod (2 ^ (j + 3)))ˣ => (u : ZMod (2 ^ (j + 3)))) h
      simp only [Units.val_neg, Units.val_one] at h'
      exact ZMod.neg_one_ne_one h'
  · intro h
    have h' := congrArg (fun u : (ZMod (2 ^ (j + 3)))ˣ => (u : ZMod (2 ^ (j + 3)))) h
    simp only [W, Units.val_neg, Units.val_one] at h'
    have h0 : ((2 ^ (j + 2) + 2 : ℕ) : ZMod (2 ^ (j + 3))) = 0 := by
      rw [show 2 ^ (j + 2) + 2 = (2 ^ (j + 2) + 1) + 1 by ring, Nat.cast_add, ← hw, h',
        Nat.cast_one, neg_add_cancel]
    rw [CharP.cast_eq_zero_iff (ZMod (2 ^ (j + 3))) (2 ^ (j + 3))] at h0
    have hlt : 2 ^ (j + 2) + 2 < 2 ^ (j + 3) := by
      have : 4 ≤ 2 ^ (j + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by ring
      omega
    exact absurd (Nat.le_of_dvd (by positivity) h0) (by omega)

/-- A modulus `n ≥ 3` whose unit group has a single element of order `2` is `4`, or `t * q` with
`t ∈ {1, 2}` and `q` an odd prime power. -/
private theorem eq_four_or_eq_mul_of_unique (n : ℕ) (h3 : 3 ≤ n)
    (huniq : ∀ u v : (ZMod n)ˣ, orderOf u = 2 → orderOf v = 2 → u = v) :
    n = 4 ∨ ∃ t q : ℕ, (t = 1 ∨ t = 2) ∧ n = t * q ∧ Odd q ∧ IsPrimePow q := by
  have hsplit : ∀ a b : ℕ, n = a * b → a.Coprime b → 3 ≤ a → 3 ≤ b → False := by
    intro a b hn hab ha hb
    obtain ⟨u, v, hu, hv, huv⟩ := exists_ne_of_coprime hn hab ha hb
    exact huv (huniq u v hu hv)
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hnm
    rcases Nat.lt_or_ge e 3 with he | he
    · interval_cases e
      · simp at hnm; omega
      · simp at hnm; omega
      · left; simpa using hnm
    · obtain ⟨u, v, hu, hv, huv⟩ := exists_ne_two_pow hnm he
      exact (huv (huniq u v hu hv)).elim
  · have hm3 : 3 ≤ m := by
      obtain ⟨r, rfl⟩ := hm
      omega
    have hcop2 : ∀ c : ℕ, Odd c → (2 ^ e).Coprime c := fun c hc =>
      Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hc)
    by_cases hpp : IsPrimePow m
    · rcases Nat.lt_or_ge e 2 with he | he
      · right
        refine ⟨2 ^ e, m, ?_, hnm, hm, hpp⟩
        interval_cases e <;> simp
      · exfalso
        refine hsplit (2 ^ e) m hnm (hcop2 m hm) ?_ hm3
        calc 3 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    · exfalso
      set p := m.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpm
        exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpm)
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      set a := p ^ m.factorization p with ha
      set b := m / a with hb
      have hab : a * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
      have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hm0).pow_left _
      have hfac : 1 ≤ m.factorization p :=
        (hp.dvd_iff_one_le_factorization hm0).mp hpm
      have ha3 : 3 ≤ a := by
        calc 3 ≤ p := hp3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ a := Nat.pow_le_pow_right hp.pos hfac
      have hb1 : b ≠ 1 := by
        intro h1
        apply hpp
        rw [← hab, h1, mul_one, ha]
        exact (Nat.Prime.isPrimePow hp).pow (by omega)
      have hbodd : Odd b := (Nat.odd_mul.mp (hab ▸ hm)).2
      have hb3 : 3 ≤ b := by
        obtain ⟨r, hr⟩ := hbodd
        omega
      refine hsplit (2 ^ e * a) b (by rw [hnm, ← hab, mul_assoc]) ?_ ?_ hb3
      · exact Nat.coprime_mul_iff_left.mpr ⟨hcop2 b hbodd, hcop⟩
      · calc 3 ≤ a := ha3
          _ ≤ 2 ^ e * a := Nat.le_mul_of_pos_left a (by positivity)

/-- **Moduli with exactly $\varphi(L)$ units of even order $L$.** Let $n \ge 1$ and let $L \ge 2$
be even. If the number of elements of multiplicative order $L$ in
$(\mathbb{Z}/n\mathbb{Z})^\times$ equals $\varphi(L)$, then either $n = 4$ and $L = 2$, or $n = tq$
for some $t \in \{1, 2\}$ and some odd prime power $q$ with $L \mid \varphi(q)$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Corollary 5 (`integers-2025-A26-cor-5`). -/
public theorem card_orderOf_eq_totient_classification (L n : ℕ) [NeZero n] (hL0 : 0 < L)
    (hE : (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = L).card = L.totient) (hL : 2 ∣ L) :
    (n = 4 ∧ L = 2) ∨
      ∃ t q : ℕ, (t = 1 ∨ t = 2) ∧ n = t * q ∧ Odd q ∧ IsPrimePow q ∧ L ∣ q.totient := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : (ZMod n)ˣ, orderOf g = L := by
    have : 0 < (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = L).card :=
      hE ▸ Nat.totient_pos.mpr hL0
    obtain ⟨g, hg⟩ := Finset.card_pos.mp this
    exact ⟨g, (Finset.mem_filter.mp hg).2⟩
  have hLn : L ∣ n.totient := by
    rw [← ZMod.card_units_eq_totient, ← hg]
    exact orderOf_dvd_card
  have h3 : 3 ≤ n := by
    by_contra hlt
    have hlt' : n < 3 := not_le.mp hlt
    have hn0 : n ≠ 0 := NeZero.ne n
    interval_cases n <;> simp at hLn <;> omega
  rcases eq_four_or_eq_mul_of_unique n h3
      (fun u v hu hv => eq_of_orderOf_eq_two hL0 hL hE hu hv) with rfl | ⟨t, q, ht, rfl, hq, hqp⟩
  · have h4 : Nat.totient 4 = 2 := by decide
    exact Or.inl ⟨rfl, Nat.dvd_antisymm (h4 ▸ hLn) hL⟩
  · refine Or.inr ⟨t, q, ht, rfl, hq, hqp, ?_⟩
    rcases ht with rfl | rfl
    · simpa using hLn
    · rwa [Nat.totient_mul (Nat.coprime_two_left.mpr hq), Nat.totient_two, one_mul] at hLn

/-- **Moduli with exactly two small bases of order six.** Let $n$ be a natural number. If exactly
two integers $b$ with $1 \le b < n$ and $\gcd(b, n) = 1$ have multiplicative order $6$ modulo $n$,
then either $n = 3^k t \ge 9$ for some natural number $k$ and some $t \in \{1, 2\}$, or
$n = p^k t$ for some prime $p \equiv 1 \pmod 6$, some $k \ge 1$ and some $t \in \{1, 2\}$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 33 (`integers-2025-A26-lem-33`). -/
public theorem eq_of_card_small_bases_orderOf_six_eq_two (n : ℕ)
    (h : ((Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6).card = 2) :
    (∃ k t : ℕ, (t = 1 ∨ t = 2) ∧ n = 3 ^ k * t ∧ 9 ≤ n) ∨
      ∃ p k t : ℕ, p.Prime ∧ p % 6 = 1 ∧ 0 < k ∧ (t = 1 ∨ t = 2) ∧ n = p ^ k * t := by
  classical
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hlt' : n < 2 := not_le.mp hlt
    interval_cases n <;> simp at h
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  -- The bases are the residues of the units of order six.
  have hE : (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = 6).card = Nat.totient 6 := by
    have h6 : Nat.totient 6 = 2 := by decide
    rw [h6, ← h]
    symm
    refine Finset.card_bij (fun b hb => ZMod.unitOfCoprime b (Finset.mem_filter.mp hb).2.1)
      ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← orderOf_units, ZMod.coe_unitOfCoprime]
      exact (Finset.mem_filter.mp hb).2.2
    · intro b₁ hb₁ b₂ hb₂ heq
      have h' := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n).val) heq
      simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast] at h'
      rwa [Nat.mod_eq_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hb₁).1).2,
        Nat.mod_eq_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hb₂).1).2] at h'
    · intro u hu
      refine ⟨(u : ZMod n).val, ?_, Units.ext (by simp [ZMod.coe_unitOfCoprime])⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ZMod.val_lt _⟩, ZMod.val_coe_unit_coprime u, ?_⟩
      · rw [Nat.one_le_iff_ne_zero]
        intro h0
        rw [ZMod.val_eq_zero] at h0
        exact u.ne_zero h0
      · rw [ZMod.natCast_zmod_val, orderOf_units]
        exact (Finset.mem_filter.mp hu).2
  rcases card_orderOf_eq_totient_classification 6 n (by norm_num) hE (by norm_num) with
      ⟨-, h62⟩ | ⟨t, q, ht, hnq, hq, hqp, hdvd⟩
  · omega
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hqp
  rw [Nat.totient_prime_pow hp hk] at hdvd
  have h3 : 3 ∣ p ^ (k - 1) * (p - 1) := dvd_trans (by norm_num) hdvd
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hq) ((Nat.even_pow' hk.ne').mpr even_two)
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h3p | h3p
  · have hp3 : p = 3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.prime_three.dvd_of_dvd_pow h3p)).symm
    subst hp3
    have hk2 : 2 ≤ k := by
      by_contra hk2
      have hk1 : k = 1 := by omega
      subst hk1
      norm_num at h3p
    refine Or.inl ⟨k, t, ht, by rw [hnq, mul_comm], ?_⟩
    have h9 : 9 ≤ 3 ^ k := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    rcases ht with rfl | rfl <;> omega
  · refine Or.inr ⟨p, k, t, hp, ?_, hk, ht, by rw [hnq, mul_comm]⟩
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have := hp.two_le
    omega

end

end MetaMathlibExt
