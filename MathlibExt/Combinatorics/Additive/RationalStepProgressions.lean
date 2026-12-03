/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RealProgressionFinsetFacts
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTD

/-!
# Separated arithmetic progressions with rational step

Reflecting the initial interval turns cross sums into translates of cross differences. Each
positive cross difference outside the interval's difference set contributes a second difference
by negation. The denominator of the step controls how many of these differences are distinct.
For small steps, we use the top two differences of each translate when they are distinct.
For unit numerator, scaling turns the cross differences into a contiguous integer interval.
For Lemma 10, write the initial interval as a unit-step progression and apply
`not_isMSTDSet_union_two_ap`, the general separated case of Theorem 1. The positivity of the
rational step and the strict gap suffice; the natural-number exclusions and the length split
are kept in the statement from the paper.

## References

* Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions with
  Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, pp. 1–24,
  Theorem 1 (p. 4) and Lemma 10 (p. 12).
  https://math.colgate.edu/~integers/aa58/aa58.pdf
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

-- If a whole denominator's worth of steps spans at least two, the two top differences
-- from each translated interval already suffice. They avoid the initial difference interval.
private theorem not_mstd_of_two_top_differences (n m x : ℕ) (d : ℝ) (hn : 3 ≤ n)
    (s p q : ℕ) (hq : 0 < q) (hcop : Nat.Coprime p q) (hd : d = s + (p : ℝ) / q)
    (hd₀ : 0 < d) (hqd : 2 ≤ (q : ℝ) * d) (hx : n + 1 ≤ x) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet (x : ℝ) m d) := by
  classical
  let I := realIntervalSet n
  let J := realAPSet (x : ℝ) m d
  have hx' : (n : ℝ) + 1 ≤ x := by exact_mod_cast hx
  have index_lt {i : ℕ} (hi : i < n) : (i : ℝ) + 1 ≤ n := by
    exact_mod_cast Nat.succ_le_of_lt hi
  refine not_mstd_of_cross_differences I J ((n : ℝ) - 1) ?_ ?_ ?_
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp ha
    have hni : 1 + i ≤ n := by omega
    refine mem_realIntervalSet.mpr ⟨n - (1 + i), by omega, ?_⟩
    rw [Nat.cast_sub hni, Nat.cast_add, Nat.cast_one]
    ring
  · intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hz
    obtain ⟨j, _, rfl⟩ := mem_realAPSet_iff.mp ha
    obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp hb
    have hj : 0 ≤ (j : ℝ) * d := by positivity
    linarith [index_lt hi]
  · let V := range 2 ×ˢ range (m + 1)
    let f (v : ℕ × ℕ) : ℝ := (x : ℝ) + (v.2 : ℝ) * d - v.1
    have noCollision {i j i' j' : ℕ} (hi' : i' < 2) (hj : j < j')
        (he : f (i, j) = f (i', j')) : False := by
      change (x : ℝ) + (j : ℝ) * d - i = x + (j' : ℝ) * d - i' at he
      have hgap : ((j' - j : ℕ) : ℝ) * d = (i' : ℝ) - i := by
        rw [Nat.cast_sub hj.le, sub_mul]
        linear_combination -he
      have hle : (q : ℝ) ≤ ((j' - j : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.sub_pos_of_lt hj) (dvd_of_nat_sub_step hq hcop hd hgap)
      have hlarge := hqd.trans (mul_le_mul_of_nonneg_right hle hd₀.le)
      have hi' : (i' : ℝ) < 2 := by exact_mod_cast hi'
      have hi : (0 : ℝ) ≤ i := by positivity
      linarith
    have hinj : Set.InjOn f (V : Set (ℕ × ℕ)) := by
      rintro ⟨i, j⟩ ha ⟨i', j'⟩ hb e
      simp only [V, Finset.mem_coe, mem_product, mem_range] at ha hb
      have hj : j = j' := by
        rcases lt_trichotomy j j' with h | h | h
        · exact (noCollision hb.1 h e).elim
        · exact h
        · exact (noCollision ha.1 h e.symm).elim
      subst j'
      change (x : ℝ) + (j : ℝ) * d - i = x + (j : ℝ) * d - i' at e
      have hi : (i : ℝ) = i' := by linarith
      exact Prod.ext (by exact_mod_cast hi) rfl
    have hsub : V.image f ⊆ (J - I) \ (I - I) := by
      intro z hz
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hz
      simp only [V, mem_product, mem_range] at hij
      refine mem_sdiff.mpr ⟨mem_sub.mpr ⟨_, mem_realAPSet_iff.mpr ⟨j, by omega, rfl⟩, _,
        mem_realIntervalSet.mpr ⟨i, by omega, rfl⟩, rfl⟩, ?_⟩
      rintro hmem
      obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.mp hmem
      obtain ⟨u, hu, rfl⟩ := mem_realIntervalSet.mp ha
      obtain ⟨v, _, rfl⟩ := mem_realIntervalSet.mp hb
      have hpos : 0 ≤ (j : ℝ) * d := by positivity
      have hi : (i : ℝ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
      have hv : (0 : ℝ) ≤ v := by positivity
      change (u : ℝ) - v = (x : ℝ) + (j : ℝ) * d - i at hab
      linarith [index_lt hu]
    have hcount : 2 * (m + 1) ≤ ((J - I) \ (I - I)).card := by
      simpa only [card_image_of_injOn hinj, V, card_product, card_range] using card_le_card hsub
    let R := (range (2 * m + 1)).image (fun j : ℕ => 2 * (x : ℝ) + j * d)
    have hadd : J + J ⊆ R := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      obtain ⟨i, hi, rfl⟩ := mem_realAPSet_iff.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_realAPSet_iff.mp hb
      refine mem_image.mpr ⟨i + j, mem_range.mpr (by omega), ?_⟩
      push_cast
      ring
    have hR : R.card ≤ 2 * m + 1 := by
      simpa only [card_range] using
        (card_image_le (s := range (2 * m + 1)) (f := fun j : ℕ => 2 * (x : ℝ) + j * d))
    have hJR := card_le_card hadd
    omega

/-- With step `1/q`, the cross differences fill an integer interval in units of `1/q`.
If that interval meets the central differences (or is adjacent), use the whole span;
otherwise count the three disjoint intervals. -/
private theorem not_mstd_of_unit_numerator (n m x q : ℕ) (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hx : n + 1 ≤ x) (hm : q ≤ m) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet (x : ℝ) m (1 / (q : ℝ))) := by
  classical
  let I := realIntervalSet n
  let J := realAPSet (x : ℝ) m (1 / (q : ℝ))
  let A := I ∪ J
  let f (z : ℤ) : ℝ := (z : ℝ) / (q : ℝ)
  let N : ℤ := (n : ℤ) - 1
  let X : ℤ := (q : ℤ) * x
  let L : ℤ := X - (q : ℤ) * N
  let U : ℤ := X + m
  have hqI : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hN : 0 ≤ N := by dsimp [N]; omega
  have hNX : N ≤ (x : ℤ) := by dsimp [N]; omega
  have hgap : 0 < (x : ℤ) - N := by dsimp [N]; omega
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hQU : (q : ℤ) * N ≤ U := by
    exact (mul_le_mul_of_nonneg_left hNX hqI.le).trans (by dsimp [U, X]; omega)
  have hL : 0 < L := by
    change 0 < (q : ℤ) * x - (q : ℤ) * N
    rw [← mul_sub]
    exact mul_pos hqI hgap
  have hLU : L ≤ U := by
    have h := mul_nonneg hqI.le hN
    dsimp [L, U]
    omega
  have hU : 0 ≤ U := hL.le.trans hLU
  have hspan : 2 * N ≤ (q : ℤ) * N := mul_le_mul_of_nonneg_right hq2 hN
  have hf : Function.Injective f := by
    intro a b h
    change (a : ℝ) / (q : ℝ) = (b : ℝ) / (q : ℝ) at h
    exact_mod_cast (div_left_inj₀ hqR.ne').mp h
  have fadd (i j : ℤ) : f (i + j) = f i + f j := by simp [f, add_div]
  have fsub (i j : ℤ) : f (i - j) = f i - f j := by simp [f, sub_div]
  have fI (i : ℤ) : f ((q : ℤ) * i) = (i : ℝ) := by
    simp [f, Int.cast_mul, hqR.ne']
  have fJ (j : ℤ) : f (X + j) = (x : ℝ) + (j : ℝ) * (1 / (q : ℝ)) := by
    rw [fadd, show f X = (x : ℝ) by simp [X, fI]]
    simp [f, div_eq_mul_inv]
  have fromI (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ N) : f ((q : ℤ) * i) ∈ I := by
    refine mem_realIntervalSet.mpr ⟨i.toNat, ?_, ?_⟩
    · dsimp [N] at hi'; omega
    · rw [fI, ← Int.toNat_of_nonneg hi]; norm_cast
  have fromJ (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ m) : f (X + j) ∈ J := by
    refine mem_realAPSet_iff.mpr ⟨j.toNat, by omega, ?_⟩
    rw [fJ, ← Int.toNat_of_nonneg hj]; norm_cast
  have inI {z : ℝ} (hz : z ∈ I) : ∃ i : ℤ, 0 ≤ i ∧ i ≤ N ∧ f ((q : ℤ) * i) = z := by
    obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp hz
    exact ⟨i, by positivity, by dsimp [N]; omega, by rw [fI]; norm_cast⟩
  have inJ {z : ℝ} (hz : z ∈ J) : ∃ j : ℤ, 0 ≤ j ∧ j ≤ m ∧ f (X + j) = z := by
    obtain ⟨j, hj, rfl⟩ := mem_realAPSet_iff.mp hz
    exact ⟨j, by positivity, by exact_mod_cast hj, by rw [fJ]; norm_cast⟩
  have diffJI (i j : ℤ) (hi : 0 ≤ i) (hi' : i ≤ N) (hj : 0 ≤ j) (hj' : j ≤ m) :
      f (X + j - (q : ℤ) * i) ∈ J - I := by
    rw [fsub]
    exact mem_sub.mpr ⟨_, fromJ j hj hj', _, fromI i hi hi', rfl⟩
  have cross (z : ℤ) (hz : L ≤ z) (hz' : z ≤ U) : f z ∈ J - I := by
    by_cases h : X ≤ z
    · convert diffJI 0 (z - X) (by omega) hN (by omega) (by dsimp [U] at hz'; omega) using 2
      ring
    · let y := z - L
      let k := y / (q : ℤ)
      let j := y % (q : ℤ)
      have hy : 0 ≤ y := by dsimp [y]; omega
      have hy' : y < (N + 1) * (q : ℤ) := by dsimp [y, L]; nlinarith
      have hk : 0 ≤ k := Int.ediv_nonneg hy hqI.le
      have hk' : k < N + 1 := Int.ediv_lt_of_lt_mul hqI hy'
      have hj : 0 ≤ j := Int.emod_nonneg _ hqI.ne'
      have hj' : j < (q : ℤ) := Int.emod_lt_of_pos _ hqI
      have hm' : (q : ℤ) ≤ m := by exact_mod_cast hm
      have hkj : k * (q : ℤ) + j = y := Int.ediv_mul_add_emod _ _
      have he : X + j - (q : ℤ) * (N - k) = z := by
        dsimp [y, L] at hkj
        linear_combination hkj
      rw [← he]
      exact diffJI (N - k) j (by omega) (by omega) hj (by omega)
  have inDiff (z : ℤ) (hz : L ≤ z) (hz' : z ≤ U) : f z ∈ A - A := by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.mp (cross z hz hz')
    exact mem_sub.mpr ⟨a, mem_union_right I ha, b, mem_union_left J hb, hab⟩
  have negDiff {z : ℤ} (hz : f z ∈ A - A) : f (-z) ∈ A - A := by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.mp hz
    exact mem_sub.mpr ⟨b, hb, a, ha, by simpa [f, neg_div] using congrArg Neg.neg hab⟩
  have centralDiff (z : ℤ) (hz : -(m : ℤ) ≤ z) (hz' : z ≤ m) : f z ∈ A - A := by
    have insertDiff (u : ℤ) (hu : 0 ≤ u) (hu' : u ≤ m) : f u ∈ A - A := by
      exact mem_sub.mpr ⟨f (X + u), mem_union_right I (fromJ u hu hu'), f (X + 0),
        mem_union_right I (fromJ 0 (by omega) (by omega)), by rw [← fsub]; congr 1; ring⟩
    by_cases hp : 0 ≤ z
    · exact insertDiff z hp hz'
    · simpa only [neg_neg] using negDiff (insertDiff (-z) (by omega) (by omega))
  let Within (F : Finset ℝ) (a b : ℤ) := ∀ z ∈ F, ∃ t : ℤ, a ≤ t ∧ t ≤ b ∧ f t = z
  have addBounds {F G : Finset ℝ} {a b c e : ℤ} (hF : Within F a b) (hG : Within G c e) :
      Within (F + G) (a + c) (b + e) := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
    obtain ⟨i, hia, hib, rfl⟩ := hF u hu
    obtain ⟨j, hjc, hje, rfl⟩ := hG v hv
    exact ⟨i + j, by omega, by omega, fadd i j⟩
  have cardUpper {F : Finset ℝ} {a b : ℤ} (hb : a ≤ b + 1) (hF : Within F a b) :
      (F.card : ℤ) ≤ b + 1 - a := by
    have hsub : F ⊆ (Icc a b).image f := by
      intro z hz
      obtain ⟨t, ht, ht', e⟩ := hF z hz
      exact mem_image.mpr ⟨t, mem_Icc.mpr ⟨ht, ht'⟩, e⟩
    have hcard : (F.card : ℤ) ≤ ((Icc a b).image f).card := by exact_mod_cast card_le_card hsub
    rwa [card_image_of_injective _ hf, Int.card_Icc_of_le a b hb] at hcard
  have cardLower {a b : ℤ} (hb : a ≤ b + 1) (hF : ∀ u ∈ Icc a b, f u ∈ A - A) :
      b + 1 - a ≤ ((A - A).card : ℤ) := by
    have hsub : (Icc a b).image f ⊆ A - A := by
      rintro z hz
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
      exact hF u hu
    have hcard : ((((Icc a b).image f).card : ℕ) : ℤ) ≤ (A - A).card := by
      exact_mod_cast card_le_card hsub
    rwa [card_image_of_injective _ hf, Int.card_Icc_of_le a b hb] at hcard
  have iBounds : Within I 0 ((q : ℤ) * N) := by
    intro z hz
    obtain ⟨i, hi, hi', e⟩ := inI hz
    exact ⟨(q : ℤ) * i, mul_nonneg hqI.le hi, mul_le_mul_of_nonneg_left hi' hqI.le, e⟩
  have jBounds : Within J X U := by
    intro z hz
    obtain ⟨j, hj, hj', e⟩ := inJ hz
    exact ⟨X + j, by omega, by dsimp [U]; omega, e⟩
  change ¬ (A - A).card < (A + A).card
  have finish (h : ((A + A).card : ℤ) ≤ (A - A).card) : ¬ (A - A).card < (A + A).card := by
    exact not_lt_of_ge (by exact_mod_cast h)
  apply finish
  by_cases hnear : L ≤ (m : ℤ) + 1
  · have aBounds : Within A 0 U := by
      intro z hz
      rcases mem_union.mp hz with hi | hj
      · obtain ⟨i, hi₀, hi₁, e⟩ := iBounds z hi
        exact ⟨i, hi₀, hi₁.trans hQU, e⟩
      · obtain ⟨j, hj₀, hj₁, e⟩ := jBounds z hj
        exact ⟨j, hX.trans hj₀, hj₁, e⟩
    have hsum := cardUpper (show (0 : ℤ) + 0 ≤ U + U + 1 by omega) (addBounds aBounds aBounds)
    have hdiff := cardLower (show -U ≤ U + 1 by omega) (by
      intro z hz
      obtain ⟨hz₀, hz₁⟩ := mem_Icc.mp hz
      by_cases hM : -(m : ℤ) ≤ z ∧ z ≤ m
      · exact centralDiff z hM.1 hM.2
      · by_cases hpos : 0 ≤ z
        · exact inDiff z (by omega) hz₁
        · simpa only [neg_neg] using negDiff (inDiff (-z) (by omega) (by omega)))
    omega
  · let Lo := Icc (-U) (-L)
    let Mid := Icc (-(m : ℤ)) (m : ℤ)
    let Hi := Icc L U
    have hDis₁ : Disjoint Lo Mid := by
      refine Finset.disjoint_left.mpr (fun z hz₁ hz₂ => ?_)
      have hlo := (mem_Icc.mp hz₁).2
      have hmid := (mem_Icc.mp hz₂).1
      omega
    have hDis₂ : Disjoint (Lo ∪ Mid) Hi := by
      refine Finset.disjoint_left.mpr (fun z hz₁ hz₂ => ?_)
      have hhi := (mem_Icc.mp hz₂).1
      rcases mem_union.mp hz₁ with hlo | hmid
      · have h := (mem_Icc.mp hlo).2; omega
      · have h := (mem_Icc.mp hmid).2; omega
    have hsub : ((Lo ∪ Mid) ∪ Hi).image f ⊆ A - A := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      rcases mem_union.mp hi with h | h
      · rcases mem_union.mp h with hlo | hmid
        · obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hlo
          simpa only [neg_neg] using negDiff (inDiff (-i) (by omega) (by omega))
        · obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hmid
          exact centralDiff i hi₀ hi₁
      · obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp h
        exact inDiff i hi₀ hi₁
    have hdiff : ((((Lo ∪ Mid) ∪ Hi).image f).card : ℤ) ≤ ((A - A).card : ℤ) := by
      exact_mod_cast card_le_card hsub
    rw [card_image_of_injective _ hf, card_union_of_disjoint hDis₂,
      card_union_of_disjoint hDis₁, Nat.cast_add, Nat.cast_add] at hdiff
    dsimp [Lo, Mid, Hi] at hdiff
    rw [Int.card_Icc_of_le (-U) (-L) (by omega),
      Int.card_Icc_of_le (-(m : ℤ)) (m : ℤ) (by omega),
      Int.card_Icc_of_le L U (by omega)] at hdiff
    have hII : ((I + I).card : ℤ) ≤ 2 * N + 1 := by
      let R := (Icc (0 : ℤ) (2 * N)).image (fun i : ℤ => (i : ℝ))
      have hsub : I + I ⊆ R := by
        intro z hz
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
        obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp ha
        obtain ⟨j, hj, rfl⟩ := mem_realIntervalSet.mp hb
        refine mem_image.mpr ⟨(i : ℤ) + j, mem_Icc.mpr ⟨by omega, ?_⟩, by push_cast; rfl⟩
        dsimp [N]; omega
      have hcard : ((I + I).card : ℤ) ≤ (Icc (0 : ℤ) (2 * N)).card := by
        exact_mod_cast (card_le_card hsub).trans card_image_le
      rw [Int.card_Icc_of_le 0 (2 * N) (by omega), sub_zero] at hcard
      exact hcard
    have hIJ := cardUpper (show 0 + X ≤ (q : ℤ) * N + U + 1 by
      have h := mul_nonneg hqI.le hN
      dsimp [U]; omega) (addBounds iBounds jBounds)
    have hJJ := cardUpper (show X + X ≤ U + U + 1 by dsimp [U]; omega)
      (addBounds jBounds jBounds)
    have hsub : A + A ⊆ ((I + I) ∪ (I + J)) ∪ (J + J) := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      rcases mem_union.mp ha with hi | hj <;> rcases mem_union.mp hb with hi' | hj'
      · exact mem_union_left _ (mem_union_left _ (mem_add.mpr ⟨a, hi, b, hi', rfl⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_add.mpr ⟨a, hi, b, hj', rfl⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_add.mpr ⟨b, hi', a, hj, add_comm _ _⟩))
      · exact mem_union_right _ (mem_add.mpr ⟨a, hj, b, hj', rfl⟩)
    have hsum : ((A + A).card : ℤ) ≤ (I + I).card + (I + J).card + (J + J).card := by
      have h := card_le_card hsub
      have h₁ := card_union_le (I + I) (I + J)
      have h₂ := card_union_le ((I + I) ∪ (I + J)) (J + J)
      exact_mod_cast (show (A + A).card ≤ (I + I).card + (I + J).card + (J + J).card by omega)
    dsimp [U, L] at hIJ hJJ hdiff
    omega

/-- **An interval and a later progression with natural start and small step are not MSTD.** Let
$n \ge 3$, $m$ and $x$ be natural numbers with $x \ge n + 1$, and let $d = s + p/q$, where
$s, p, q$ are natural numbers with $0 < p < q$ and $\gcd(p, q) = 1$. Suppose that $m \ge q$ and
$qd \le n - 1$. Write $I_n = \{0, 1, \dots, n - 1\}$ and
$J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$. Then $I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 6
(`integers-2026-A58-lem-6`). -/
public theorem not_isMSTDSet_intervalAP_rat_diff_of_le (n m x : ℕ) (d : ℝ) (hn : 3 ≤ n)
    (s p q : ℕ) (hp : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hd : d = s + (p : ℝ) / q)
    (hqd : q * d ≤ (n : ℝ) - 1) (hx : n + 1 ≤ x) (hm : q ≤ m) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet (x : ℝ) m d) := by
  have hq : 0 < q := hp.trans hpq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq' : (q : ℝ) ≠ 0 := hqR.ne'
  have hscale : (q : ℝ) * d = ((s * q + p : ℕ) : ℝ) := by
    rw [hd]
    push_cast
    field_simp [hq']
  have hpos : 0 < s * q + p := by omega
  by_cases h : s * q + p = 1
  · rw [h, Nat.cast_one] at hscale
    have hd' : d = 1 / (q : ℝ) := by
      apply (eq_div_iff hq').mpr
      rw [mul_comm, hscale]
    have hnR : (2 : ℝ) ≤ n := by linarith
    rw [hd']
    exact not_mstd_of_unit_numerator n m x q (by exact_mod_cast hnR) (by omega) hx hm
  · have htwo : 2 ≤ s * q + p := by omega
    have hd₀ : 0 < d := by rw [hd]; positivity
    exact not_mstd_of_two_top_differences n m x d hn s p q hq hcop hd hd₀
      (hscale ▸ (by exact_mod_cast htwo)) hx

/-- **An interval and a later rational-step progression with no integer term are not MSTD.** Let
$n \ge 3$ and $m$ be natural numbers, let $x > n - 1$ be a real number that is not a natural
number, and let $d = s + p/q$, where $s, p, q$ are natural numbers with $0 < p < q$ and
$\gcd(p, q) = 1$. Suppose that $x + id$ is not a natural number for any natural number $i \le m$,
and that either $2 \le m \le q - 1$, or $m \ge q$ and $qd > n - 1$. Write
$I_n = \{0, 1, \dots, n - 1\}$ and $J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$. Then
$I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 10
(`integers-2026-A58-lem-10`). -/
public theorem not_isMSTDSet_intervalAP_real_rat_diff_of_forall_not_nat (n m : ℕ) (x d : ℝ)
    (hn : 3 ≤ n) (hxN : x ∉ Set.range ((↑) : ℕ → ℝ))
    (s p q : ℕ) (hp : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hd : d = s + (p : ℝ) / q)
    (hx : (n : ℝ) - 1 < x) (hnat : ∀ i ≤ m, x + i * d ∉ Set.range ((↑) : ℕ → ℝ))
    (hm : (2 ≤ m ∧ m ≤ q - 1) ∨ (q ≤ m ∧ (n : ℝ) - 1 < q * d)) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  -- The general separated result does not need the exclusions, coprimality, or length split.
  have _ := hxN
  have _ := hcop
  have _ := hnat
  have _ := hm
  have hdpos : 0 < d := by
    rw [hd]
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos
      (by exact_mod_cast hp) (by exact_mod_cast hp.trans hpq))
  have hn₁ : 1 ≤ n := by omega
  have hgap : 0 + ((n - 1 : ℕ) : ℝ) * 1 < x := by
    simpa only [Nat.cast_sub hn₁, Nat.cast_one, mul_one, zero_add] using hx
  convert not_isMSTDSet_union_two_ap 0 x 1 d (n - 1) m zero_lt_one hdpos hgap using 3
  ext y
  simp only [mem_realIntervalSet, mem_realAPSet_iff, mul_one, zero_add,
    show ∀ i : ℕ, i ≤ n - 1 ↔ i < n from fun i => by omega]

end MetaMathlibExt
