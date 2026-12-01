/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RealProgressionFinsetFacts
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring

/-!
# Separated arithmetic progressions with rational step

Reflecting the initial interval turns cross sums into translates of cross differences. Each
positive cross difference outside the interval's difference set contributes a second difference
by negation. The denominator of the step controls how many of these differences are distinct.
-/

namespace MetaMathlibExt

open Finset
open scoped Pointwise

private theorem not_mstd_of_cross_differences (I J : Finset ℝ) (r : ℝ)
    (hreflect : ∀ a ∈ I, r - a ∈ I) (hpos : ∀ a ∈ J - I, 0 < a)
    (hcard : (J + J).card ≤ ((J - I) \ (I - I)).card) :
    ¬ IsMSTDSet (I ∪ J) := by
  classical
  let D := I - I
  let L := (J - I) \ D
  let N := L.image (fun z : ℝ => -z)
  let shift (S : Finset ℝ) := S.image (fun z : ℝ => z + r)
  let U := I ∪ J
  have hcross {a b : ℝ} (ha : a ∈ I) (hb : b ∈ U) : a + b ∈ shift D ∪ shift L := by
    let z := b - (r - a)
    have hz : z + r = a + b := by dsimp only [z]; ring
    have ha' := hreflect a ha
    rcases mem_union.mp hb with hb | hb
    · have hb' : z ∈ D := mem_sub.mpr ⟨b, hb, r - a, ha', rfl⟩
      exact mem_union_left _ (mem_image.mpr ⟨z, hb', hz⟩)
    · have hb' : z ∈ J - I := mem_sub.mpr ⟨b, hb, r - a, ha', rfl⟩
      by_cases hd : z ∈ D
      · exact mem_union_left _ (mem_image.mpr ⟨z, hd, hz⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨z, mem_sdiff.mpr ⟨hb', hd⟩, hz⟩)
  have hadd : U + U ⊆ (shift D ∪ shift L) ∪ (J + J) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
    rcases mem_union.mp ha with ha | ha
    · exact mem_union_left _ (hcross ha hb)
    · rcases mem_union.mp hb with hb | hb
      · refine mem_union_left _ ?_
        rw [add_comm a b]
        exact hcross hb (mem_union_right I ha)
      · exact mem_union_right _ (mem_add.mpr ⟨a, ha, b, hb, rfl⟩)
  have hsum : (U + U).card ≤ D.card + L.card + (J + J).card := by
    have hs := card_le_card hadd
    have h₁ := card_union_le (shift D) (shift L)
    have h₂ := card_union_le (shift D ∪ shift L) (J + J)
    have hsD : (shift D).card ≤ D.card := card_image_le
    have hsL : (shift L).card ≤ L.card := card_image_le
    omega
  have hDL : Disjoint D L := by
    rw [Finset.disjoint_left]
    intro z hzD hzL
    exact (mem_sdiff.mp hzL).2 hzD
  have hDLN : Disjoint (D ∪ L) N := by
    rw [Finset.disjoint_left]
    intro z hz hn
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hn
    rcases mem_union.mp hz with hzD | hzL
    · obtain ⟨a, ha, b, hb, he⟩ := mem_sub.mp hzD
      exact (mem_sdiff.mp hy).2 (mem_sub.mpr ⟨b, hb, a, ha, by linarith⟩)
    · have hp := hpos y (mem_sdiff.mp hy).1
      have hn := hpos (-y) (mem_sdiff.mp hzL).1
      linarith
  have hsub : (D ∪ L) ∪ N ⊆ U - U := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · rcases mem_union.mp hz with hd | hl
      · obtain ⟨a, ha, b, hb, he⟩ := mem_sub.mp hd
        exact mem_sub.mpr ⟨a, mem_union_left J ha, b, mem_union_left J hb, he⟩
      · obtain ⟨a, ha, b, hb, he⟩ := mem_sub.mp (mem_sdiff.mp hl).1
        exact mem_sub.mpr ⟨a, mem_union_right I ha, b, mem_union_left J hb, he⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨a, ha, b, hb, he⟩ := mem_sub.mp (mem_sdiff.mp hy).1
      exact mem_sub.mpr ⟨b, mem_union_left J hb, a, mem_union_right I ha, by linarith⟩
  have hN : N.card = L.card := card_image_of_injective _ (by
    intro a b h
    dsimp only at h
    linarith)
  have hd := card_le_card hsub
  rw [card_union_of_disjoint hDLN, card_union_of_disjoint hDL, hN] at hd
  change (J + J).card ≤ L.card at hcard
  change ¬ (U - U).card < (U + U).card
  omega

private theorem dvd_of_nat_sub_step {d : ℝ} {s p q k a b : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hd : d = s + (p : ℝ) / q)
    (e : (k : ℝ) * d = (a : ℝ) - b) : q ∣ k := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : q * (b + k * s) + k * p = q * a := by
    rify
    rw [hd] at e
    field_simp [hq'] at e
    linear_combination e
  have hkp : q ∣ k * p := by
    apply (Nat.dvd_add_right (Nat.dvd_mul_right q _)).mp
    rw [h]
    exact Nat.dvd_mul_right q a
  exact hcop.symm.dvd_of_dvd_mul_right hkp

/-- **An interval and a later natural-start progression with few terms or large step are not MSTD.**
Let $n \ge 3$, $m$ and $x$ be natural numbers with $x \ge n + 1$, and let $d = s + p/q$, where
$s, p, q$ are natural numbers with $0 < p < q$ and $\gcd(p, q) = 1$. Suppose that either
$2 \le m \le q - 1$, or $m \ge q$ and $qd > n - 1$. Write $I_n = \{0, 1, \dots, n - 1\}$ and
$J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$. Then $I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 5
(`integers-2026-A58-lem-5`). -/
public theorem not_isMSTDSet_intervalAP_rat_diff (n m x : ℕ) (d : ℝ) (hn : 3 ≤ n) (s p q : ℕ)
    (hp : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hd : d = s + (p : ℝ) / q)
    (hx : n + 1 ≤ x) (hm : (2 ≤ m ∧ m ≤ q - 1) ∨ (q ≤ m ∧ (n : ℝ) - 1 < q * d)) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet (x : ℝ) m d) := by
  classical
  let I := realIntervalSet n
  let J := realAPSet (x : ℝ) m d
  have hq : 0 < q := hp.trans hpq
  have hd₀ : 0 < d := by rw [hd]; positivity
  have hm₂ : 2 ≤ m := by rcases hm with h | h <;> omega
  have hx' : (n : ℝ) + 1 ≤ x := by exact_mod_cast hx
  have index_lt {i : ℕ} (hi : i < n) : (i : ℝ) + 1 ≤ n := by
    exact_mod_cast (Nat.succ_le_of_lt hi)
  -- Any positive index that produces an integer displacement must be at least q.
  have largeGap {k a b : ℕ} (hk : 0 < k) (hkm : k ≤ m)
      (e : (k : ℝ) * d = (a : ℝ) - b) : (n : ℝ) - 1 < (k : ℝ) * d := by
    have hqk := Nat.le_of_dvd hk (dvd_of_nat_sub_step hq hcop hd e)
    rcases hm with h | h
    · omega
    · have hqk' : (q : ℝ) ≤ k := by exact_mod_cast hqk
      exact h.2.trans_le (mul_le_mul_of_nonneg_right hqk' hd₀.le)
  have memJ {z : ℝ} : z ∈ J ↔ ∃ i : ℕ, i ≤ m ∧ (x : ℝ) + i * d = z := by
    simp only [J, realAPSet, mem_image, mem_range, Nat.lt_succ_iff]
  refine not_mstd_of_cross_differences I J ((n : ℝ) - 1) ?_ ?_ ?_
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp ha
    have hni : 1 + i ≤ n := by omega
    refine mem_realIntervalSet.mpr ⟨n - (1 + i), by omega, ?_⟩
    rw [Nat.cast_sub hni, Nat.cast_add, Nat.cast_one]
    ring
  · intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hz
    obtain ⟨j, _, rfl⟩ := memJ.mp ha
    obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp hb
    have h : 0 ≤ (j : ℝ) * d := by positivity
    linarith [index_lt hi]
  · have hJJ : (J + J).card ≤ 2 * m + 1 := by
      let T := (range (2 * m + 1)).image (fun i : ℕ => 2 * (x : ℝ) + i * d)
      have hin : J + J ⊆ T := by
        intro z hz
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
        obtain ⟨i, hi, rfl⟩ := memJ.mp ha
        obtain ⟨j, hj, rfl⟩ := memJ.mp hb
        refine mem_image.mpr ⟨i + j, mem_range.mpr (by omega), ?_⟩
        push_cast
        ring
      have hT : T.card ≤ 2 * m + 1 := by
        simpa only [card_range] using
          (card_image_le (s := range (2 * m + 1)) (f := fun i : ℕ => 2 * (x : ℝ) + i * d))
      exact (card_le_card hin).trans hT
    let V := range n ×ˢ range m
    let f (v : ℕ × ℕ) : ℝ := (x : ℝ) + ((v.2 : ℝ) + 1) * d - v.1
    have no_collision {i j i' j' : ℕ} (hi' : i' < n) (hj' : j' < m) (hlt : j < j')
        (e : f (i, j) = f (i', j')) : False := by
      change (x : ℝ) + ((j : ℝ) + 1) * d - i = x + ((j' : ℝ) + 1) * d - i' at e
      have hgap : ((j' - j : ℕ) : ℝ) * d = (i' : ℝ) - i := by
        rw [Nat.cast_sub hlt.le, sub_mul]
        linear_combination -e
      have h := largeGap (Nat.sub_pos_of_lt hlt) (by omega) hgap
      have h0 : (0 : ℝ) ≤ i := by positivity
      linarith [index_lt hi']
    have hinj : Set.InjOn f (V : Set (ℕ × ℕ)) := by
      rintro ⟨i, j⟩ ha ⟨i', j'⟩ hb e
      simp only [V, Finset.mem_coe, mem_product, mem_range] at ha hb
      have hj : j = j' := by
        rcases lt_trichotomy j j' with h | h | h
        · exact (no_collision hb.1 hb.2 h e).elim
        · exact h
        · exact (no_collision ha.1 ha.2 h e.symm).elim
      subst j'
      change (x : ℝ) + ((j : ℝ) + 1) * d - i = x + ((j : ℝ) + 1) * d - i' at e
      have hi : (i : ℝ) = i' := by linarith
      exact Prod.ext (by exact_mod_cast hi) rfl
    have hV : V.image f ⊆ (J - I) \ (I - I) := by
      intro z hz
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hz
      simp only [V, mem_product, mem_range] at hij
      have he : (x : ℝ) + ((j + 1 : ℕ) : ℝ) * d - i = f (i, j) := by
        simp only [f, Nat.cast_add, Nat.cast_one]
      refine mem_sdiff.mpr ⟨mem_sub.mpr ⟨_, memJ.mpr ⟨j + 1, by omega, rfl⟩, _,
        mem_realIntervalSet.mpr ⟨i, hij.1, rfl⟩, he⟩, ?_⟩
      intro hf
      obtain ⟨u, hu, v, hv, huv⟩ := mem_sub.mp hf
      obtain ⟨a, ha, rfl⟩ := mem_realIntervalSet.mp hu
      obtain ⟨b, _, rfl⟩ := mem_realIntervalSet.mp hv
      have e : ((j + 1 : ℕ) : ℝ) * d = ((a + i : ℕ) : ℝ) - ((b + x : ℕ) : ℝ) := by
        rw [← he] at huv
        simp only [Nat.cast_add, Nat.cast_one] at huv ⊢
        linear_combination -huv
      have h := largeGap (by omega) (by omega) e
      have h0 : (0 : ℝ) ≤ b := by positivity
      simp only [Nat.cast_add, Nat.cast_one] at h e
      linarith [index_lt ha, index_lt hij.1]
    have hcount : n * m ≤ ((J - I) \ (I - I)).card := by
      simpa only [card_image_of_injOn hinj, V, card_product, card_range] using card_le_card hV
    have hmul : 3 * m ≤ n * m := Nat.mul_le_mul_right m hn
    omega

end MetaMathlibExt
