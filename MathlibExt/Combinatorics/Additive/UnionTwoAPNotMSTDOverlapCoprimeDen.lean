/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RealProgressionFinsetFacts
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.CoprimeDenominatorProgressions
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPNatOfTwoMulSubOneLe
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapLargeDiff

/-!
# An interval and an overlapping progression with incompatible start and step

For an irrational start and rational step, or for the coprime-denominator case, the two
cross-difference sets lie in distinct cosets of the integer span of `1` and `d`. Both avoid the
pure differences. Reflection matches pure sums and differences in either progression; the
ordered sumset bound makes up for any double counting of the pure differences.

For a rational start and irrational step we instead count the interval-minus-progression
differences using strictly positive step indices. They do not collide with differences whose
second term belongs to the interval, even when twice the start is an integer.

## References

* Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions with
  Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 19,
  pp. 19–20. https://math.colgate.edu/~integers/aa58/aa58.pdf#page=19
-/

namespace MetaMathlibExt

open scoped Pointwise

/-- An interval union is not sum-dominant if the extra differences disjoint from `A - I`
are at least as numerous as the sums from `J + J`, where `I` is the interval and `A = I ∪ J`. -/
public theorem not_isMSTDSet_of_extra_differences (n : ℕ) (J E : Finset ℝ)
    (hE : E ⊆ (realIntervalSet n ∪ J) - (realIntervalSet n ∪ J))
    (hdisj : Disjoint ((realIntervalSet n ∪ J) - realIntervalSet n) E)
    (hcard : (J + J).card ≤ E.card) : ¬ IsMSTDSet (realIntervalSet n ∪ J) := by
  classical
  let I := realIntervalSet n
  let A := I ∪ J
  have hI : I ⊆ A := Finset.subset_union_left
  have hJ : J ⊆ A := Finset.subset_union_right
  have hsum : A + A = (A + I) ∪ (J + J) := by
    have hJI : I + J ⊆ A + I := by
      rw [add_comm I J]
      exact Finset.add_subset_add hJ (by simp)
    have hAJ : A + J = (I + J) ∪ (J + J) := Finset.union_add
    change A + (I ∪ J) = _
    rw [Finset.add_union, hAJ, ← Finset.union_assoc, Finset.union_eq_left.mpr hJI]
  have hupper := Finset.card_union_le (A + I) (J + J)
  have hAI : (A + I).card = (A - I).card := card_add_realIntervalSet_eq_card_sub A n
  rw [hAI] at hupper
  have hsub : (A - I) ∪ E ⊆ A - A := Finset.union_subset
    (Finset.sub_subset_sub (fun _ h => h) hI) hE
  have hlower := Finset.card_le_card hsub
  have hdisj' : Disjoint (A - I) E := hdisj
  rw [Finset.card_union_of_disjoint hdisj'] at hlower
  change ¬ (A - A).card < (A + A).card
  rw [hsum]
  omega

private def stepSpan (d : ℝ) : AddSubgroup ℝ where
  carrier := {y | ∃ a b : ℤ, y = (a : ℝ) + (b : ℝ) * d}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
    exact ⟨a + c, b + e, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

private lemma card_realAPSet_add_eq_card_sub (x d : ℝ) (m : ℕ) :
    (realAPSet x m d + realAPSet x m d).card = (realAPSet x m d - realAPSet x m d).card := by
  classical
  let J := realAPSet x m d
  let c := 2 * x + (m : ℝ) * d
  have reflect {y : ℝ} (hy : y ∈ J) : c - y ∈ J := by
    obtain ⟨i, hi, rfl⟩ := mem_realAPSet_iff.mp hy
    exact mem_realAPSet_iff.mpr ⟨m - i, by omega, by dsimp [c]; rw [Nat.cast_sub hi]; ring⟩
  have h : (J - J).image (· + c) = J + J := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hw
      exact Finset.mem_add.mpr ⟨a, ha, c - b, reflect hb, by ring⟩
    · intro hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      exact Finset.mem_image.mpr ⟨a - (c - b), Finset.mem_sub.mpr
        ⟨a, ha, c - b, reflect hb, rfl⟩, by ring⟩
  change (J + J).card = (J - J).card
  rw [← h, Finset.card_image_of_injective _ (add_left_injective c)]

private lemma card_realAPSet_add_self_le (x d : ℝ) (m : ℕ) :
    (realAPSet x m d + realAPSet x m d).card ≤ 2 * (realAPSet x m d).card - 1 := by
  by_cases hd : d = 0
  · subst d
    have singleton (y : ℝ) (k : ℕ) : realAPSet y k 0 = {y} := by
      ext z
      simp only [mem_realAPSet_iff, mul_zero, add_zero, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, Nat.zero_le _, h.symm⟩⟩
    rw [realAPSet_add_self, singleton, singleton]
    simp
  · rw [card_realAPSet_add_self _ _ _ hd, card_realAPSet _ _ hd]
    omega

private lemma not_isMSTDSet_of_separate_cosets (n m : ℕ) (x d : ℝ) (hn : 0 < n)
    (hx : x ∉ stepSpan d) (h₂x : 2 * x ∉ stepSpan d) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  classical
  let I := realIntervalSet n
  let J := realAPSet x m d
  let A := I ∪ J
  let H := stepSpan d
  let C := I - J
  let B := I - I
  let D := J - J
  have memI {y : ℝ} (hy : y ∈ I) : y ∈ H := by
    obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp hy
    exact ⟨i, 0, by simp⟩
  have memJ {y : ℝ} (hy : y ∈ J) : y - x ∈ H := by
    obtain ⟨i, _, rfl⟩ := mem_realAPSet_iff.mp hy
    exact ⟨0, i, by simp⟩
  have memB {y : ℝ} (hy : y ∈ B) : y ∈ H := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hy
    exact H.sub_mem (memI ha) (memI hb)
  have memD {y : ℝ} (hy : y ∈ D) : y ∈ H := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hy
    simpa using H.sub_mem (memJ ha) (memJ hb)
  have memC {y : ℝ} (hy : y ∈ C) : y + x ∈ H := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hy
    simpa only [sub_sub_eq_add_sub, sub_add_eq_add_sub] using H.sub_mem (memI ha) (memJ hb)
  have memJI {y : ℝ} (hy : y ∈ J - I) : y - x ∈ H := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hy
    simpa only [sub_right_comm] using H.sub_mem (memJ ha) (memI hb)
  have hCD : Disjoint C D := Finset.disjoint_left.mpr fun _ hy hz =>
    hx (by simpa using H.sub_mem (memC hy) (memD hz))
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun _ hy hz =>
    hx (by simpa using H.sub_mem (memC hz) (memB hy))
  have hJC : Disjoint (J - I) C := Finset.disjoint_left.mpr fun y hy hz => by
    have heq : y + x - (y - x) = 2 * x := by ring
    exact h₂x (heq ▸ H.sub_mem (memC hz) (memJI hy))
  have hJD : Disjoint (J - I) D := Finset.disjoint_left.mpr fun _ hy hz =>
    hx (by simpa using H.sub_mem (memD hz) (memJI hy))
  have hIs : I = realAPSet 0 (n - 1) 1 := by
    ext y
    change y ∈ realIntervalSet n ↔ y ∈ realAPSet 0 (n - 1) 1
    simp only [mem_realIntervalSet, mem_realAPSet_iff, mul_one, zero_add]
    exact exists_congr fun i => and_congr_left' (by omega)
  have hIbound : B.card ≤ 2 * I.card - 1 := by
    change (I - I).card ≤ _
    rw [← card_add_realIntervalSet_eq_card_sub I n]
    simpa only [← hIs] using card_realAPSet_add_self_le 0 1 (n - 1)
  have hJbound : D.card ≤ 2 * J.card - 1 := by
    rw [show D.card = (J + J).card from (card_realAPSet_add_eq_card_sub x d m).symm]
    exact card_realAPSet_add_self_le x d m
  have hI : I.Nonempty := ⟨0, mem_realIntervalSet.mpr ⟨0, hn, by simp⟩⟩
  have hJ : J.Nonempty := ⟨x, mem_realAPSet_iff.mpr ⟨0, by omega, by simp⟩⟩
  have hCbound : I.card + J.card - 1 ≤ C.card := by
    change I.card + J.card - 1 ≤ (I - J).card
    simpa only [sub_eq_add_neg, Finset.card_neg] using
      cauchy_davenport_add_of_linearOrder_isCancelAdd hI hJ.neg
  have hinter : (D ∩ B).card ≤ C.card := by
    have hleft := Finset.card_le_card (Finset.inter_subset_left (s₁ := D) (s₂ := B))
    have hright := Finset.card_le_card (Finset.inter_subset_right (s₁ := D) (s₂ := B))
    omega
  let E := C ∪ (D \ B)
  have he : E ⊆ A - A := Finset.union_subset
    (Finset.sub_subset_sub Finset.subset_union_left Finset.subset_union_right)
    (Finset.sdiff_subset.trans
      (Finset.sub_subset_sub Finset.subset_union_right Finset.subset_union_right))
  have hdisj : Disjoint (A - I) E := by
    change Disjoint ((I ∪ J) - I) (C ∪ (D \ B))
    rw [Finset.union_sub, Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hBC, Finset.disjoint_sdiff⟩, ⟨hJC, hJD.mono_right Finset.sdiff_subset⟩⟩
  refine not_isMSTDSet_of_extra_differences n J E he hdisj ?_
  have hsplit := Finset.card_sdiff_add_card_inter D B
  have hcard : E.card = C.card + (D \ B).card :=
    Finset.card_union_of_disjoint (hCD.mono_right Finset.sdiff_subset)
  rw [card_realAPSet_add_eq_card_sub]
  change D.card ≤ E.card
  omega

private lemma not_isMSTDSet_of_rational_start (n m : ℕ) (r : ℚ) (d : ℝ)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hd : Irrational d) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet (r : ℝ) m d) := by
  classical
  let I := realIntervalSet n
  let J := realAPSet (r : ℝ) m d
  let A := I ∪ J
  let f (p : ℕ × ℕ) : ℝ := p.1 - ((r : ℝ) + (p.2 + 1 : ℕ) * d)
  let E := (Finset.range n ×ˢ Finset.range m).image f
  have hf : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨k, l⟩ heq
    change (i : ℝ) - ((r : ℝ) + (j + 1 : ℕ) * d) = k - ((r : ℝ) + (l + 1 : ℕ) * d) at heq
    have hjl : j = l := by
      by_contra hne
      have hcoef : (j : ℤ) - l ≠ 0 := by omega
      refine (hd.intCast_mul hcoef).ne_int ((i : ℤ) - k) ?_
      push_cast at heq ⊢
      linarith only [heq]
    subst l
    have hik : (i : ℝ) = k := by linarith only [heq]
    exact Prod.ext (by exact_mod_cast hik) rfl
  have hE : E ⊆ A - A := by
    intro y hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    exact Finset.mem_sub.mpr ⟨_, Finset.mem_union_left _
      (mem_realIntervalSet.mpr ⟨i, Finset.mem_range.mp hi, rfl⟩), _, Finset.mem_union_right _
      (mem_realAPSet_iff.mpr ⟨j + 1, Finset.mem_range.mp hj, rfl⟩), rfl⟩
  have hdisj : Disjoint (A - I) E := by
    rw [Finset.disjoint_left]
    intro y hy hyE
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hyE
    obtain ⟨a, ha, b, hb, heq⟩ := Finset.mem_sub.mp hy
    obtain ⟨k, _, rfl⟩ := mem_realIntervalSet.mp hb
    change a - (k : ℝ) = i - ((r : ℝ) + (j + 1 : ℕ) * d) at heq
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨l, _, rfl⟩ := mem_realIntervalSet.mp ha
      refine (hd.natCast_mul (m := j + 1) (by omega)).ne_rat (i - r - l + k) ?_
      push_cast at heq ⊢
      linarith only [heq]
    · obtain ⟨l, _, rfl⟩ := mem_realAPSet_iff.mp ha
      refine (hd.natCast_mul (m := j + 1 + l) (by omega)).ne_rat (i - 2 * r + k) ?_
      push_cast at heq ⊢
      linarith only [heq]
  refine not_isMSTDSet_of_extra_differences n J E hE hdisj ?_
  change (realAPSet (r : ℝ) m d + realAPSet (r : ℝ) m d).card ≤ E.card
  rw [card_realAPSet_add_self _ _ _ hd.ne_zero,
    Finset.card_image_of_injective _ hf, Finset.card_product, Finset.card_range, Finset.card_range]
  have hmul := Nat.mul_le_mul_right m hn
  omega

private lemma not_mem_stepSpan_of_irrational {x d : ℝ} (hx : Irrational x)
    (hd : d ∈ Set.range ((↑) : ℚ → ℝ)) : x ∉ stepSpan d := by
  obtain ⟨r, rfl⟩ := hd
  rintro ⟨a, b, hab⟩
  exact hx ⟨(a : ℚ) + (b : ℚ) * r, by push_cast; exact hab.symm⟩

private lemma not_mem_stepSpan_of_coprime (x d : ℝ) (s₁ s₂ p₁ p₂ q₁ q₂ : ℕ)
    (hc : Nat.Coprime p₁ q₁) (hcop : Nat.Coprime q₁ q₂) (hq : 3 ≤ q₁) (hx₀ : 0 < x)
    (hx : x = s₁ + (p₁ : ℝ) / q₁) (hd : d = s₂ + (p₂ : ℝ) / q₂) :
    x ∉ stepSpan d ∧ 2 * x ∉ stepSpan d := by
  have hq₂ : q₂ ≠ 0 := by
    rintro rfl
    simp at hcop
    omega
  have hq₂R : (q₂ : ℝ) ≠ 0 := by exact_mod_cast hq₂
  -- Scaling by q₂ clears the step's denominator without cancelling the start's.
  have hstart : (q₂ : ℝ) * x = (↑(s₁ * q₂) : ℝ) + (↑(p₁ * q₂) : ℝ) / q₁ := by
    rw [hx]
    push_cast
    ring
  have hstep : (q₂ : ℝ) * d = (↑(s₂ * q₂ + p₂) : ℝ) := by
    rw [hd]
    push_cast
    field_simp [hq₂R]
  have hnat : (q₂ : ℝ) * x ∉ Set.range ((↑) : ℕ → ℝ) ∧
      2 * ((q₂ : ℝ) * x) ∉ Set.range ((↑) : ℕ → ℝ) := by
    simpa only [Nat.cast_zero, zero_mul, add_zero] using
      add_mul_not_mem_nat_of_coprime_den ((q₂ : ℝ) * x) 0 (s₁ * q₂) 0 (p₁ * q₂) 0 q₁ 1
        (hc.mul_left hcop.symm) (Nat.coprime_one_right _) hq hstart (by simp) 0 0
  have hcast {y : ℝ} (hy : y ∈ stepSpan d) : ∃ z : ℤ, (q₂ : ℝ) * y = z := by
    obtain ⟨a, b, rfl⟩ := hy
    refine ⟨(q₂ : ℤ) * a + b * (s₂ * q₂ + p₂ : ℕ), ?_⟩
    push_cast at hstep ⊢
    rw [← hstep]
    ring
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hcast h
    exact not_int_of_not_nat _ (by positivity) hnat.1 z hz
  · intro h
    obtain ⟨z, hz⟩ := hcast h
    exact not_int_of_not_nat _ (by positivity) hnat.2 z (by simpa only [mul_left_comm] using hz)

/-- **An interval and an overlapping progression with incompatible start and step are not MSTD.**
Let $n \ge 3$ and $m \ge 2$ be natural numbers, and let $x$ and $d$ be real numbers with
$0 < x < n - 1$. Write $I_n = \{0, 1, \dots, n - 1\}$ and
$J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$. Suppose that one of the following holds:
(i) $x$ is irrational, and $d$ is rational but not a positive integer; (ii) $x$ is rational but
not a natural number, and $d$ is irrational; (iii) there are natural numbers
$s_1, s_2, p_1, p_2, q_1, q_2$ with $p_1 > 0$, $p_2 > 0$,
$\gcd(p_1, q_1) = \gcd(p_2, q_2) = \gcd(q_1, q_2) = 1$ and $q_1 \ge 3$ such that
$x = s_1 + p_1/q_1$ and $d = s_2 + p_2/q_2$, and $d$ is not a natural number. Then
$I_n \cup J(x, m, d)$ is not an MSTD set. Here the natural numbers include $0$.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 19
(`integers-2026-A58-lem-19`). -/
public theorem not_isMSTDSet_intervalAP_overlap_of_coprime_den (n m : ℕ) (x d : ℝ)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hx₀ : 0 < x)
    (hx₁ : x < (n : ℝ) - 1)
    (hcase : (Irrational x ∧ d ∈ Set.range ((↑) : ℚ → ℝ) ∧ ∀ k : ℕ, 0 < k → d ≠ k) ∨
      (x ∈ Set.range ((↑) : ℚ → ℝ) ∧ x ∉ Set.range ((↑) : ℕ → ℝ) ∧ Irrational d) ∨
      (∃ s₁ s₂ p₁ p₂ q₁ q₂ : ℕ, 0 < p₁ ∧ 0 < p₂ ∧ Nat.Coprime p₁ q₁ ∧ Nat.Coprime p₂ q₂ ∧
        Nat.Coprime q₁ q₂ ∧ 3 ≤ q₁ ∧ x = s₁ + (p₁ : ℝ) / q₁ ∧ d = s₂ + (p₂ : ℝ) / q₂ ∧
        d ∉ Set.range ((↑) : ℕ → ℝ))) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  have hn₀ : 0 < n := by
    exact_mod_cast (show (0 : ℝ) < n by linarith only [hx₀, hx₁])
  rcases hcase with ⟨hx, hd, _⟩ | ⟨⟨r, rfl⟩, _, hd⟩ |
    ⟨s₁, s₂, p₁, p₂, q₁, q₂, _, _, hc, _, hcop, hq, hx, hd, _⟩
  · exact not_isMSTDSet_of_separate_cosets n m x d hn₀
      (not_mem_stepSpan_of_irrational hx hd)
      (not_mem_stepSpan_of_irrational (by simpa using hx.natCast_mul (m := 2) (by decide)) hd)
  · exact not_isMSTDSet_of_rational_start n m r d hn hm hd
  · obtain ⟨h₁, h₂⟩ := not_mem_stepSpan_of_coprime x d s₁ s₂ p₁ p₂ q₁ q₂ hc hcop hq hx₀ hx hd
    exact not_isMSTDSet_of_separate_cosets n m x d hn₀ h₁ h₂

end MetaMathlibExt
