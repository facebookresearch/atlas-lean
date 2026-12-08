/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.FibonacciSquareAddOne
public import MathlibExt.NumberTheory.ShakovBlockAverage
public import MathlibExt.NumberTheory.TripSternTree

/-!
# A 2-regular sequence that counts the divisors of `n^2 + 1`

Proofs of Lemmas 5 and 6 from Anton Shakov, "A 2-Regular Sequence That Counts The Divisors of
`n^2 + 1`", *Journal of Integer Sequences* 28 (2025), Article 25.6.2
(<https://cs.uwaterloo.ca/journals/JIS/VOL28/Shakov/shakov5.html>).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.ShakovTwoRegularWanted

/-- The integer pair tree as a `TripSternTree (ℚ × ℚ)`: the
root is `(1, 0)` and each pair `(d, m)` has children
`L(d, m) = (d, m + d)` (a `false` edge) and
`R(d, m) = (((m + d)^2 + 1)/d, m + (m^2 + 1)/d)` (a `true`
edge). Nodes are computed over `ℚ` (the paper's maps involve
division); `integerPairTree.nodeAtPath w` reads the path `w`
from the root.

Source: Anton Shakov, "A 2-Regular Sequence That
Counts The Divisors of `n^2 + 1`", Journal of Integer
Sequences 28 (2025), Article 25.6.2, Section 3. -/
def integerPairTree : MetaMathlibExt.TripSternTree (ℚ × ℚ) where
  seed := (1, 0)
  leftTransition p := (p.1, p.2 + p.1)
  rightTransition p := (((p.2 + p.1) ^ 2 + 1) / p.1, p.2 + (p.2 ^ 2 + 1) / p.1)

/-- The four pairs on row `2` of the tree, left to right:
`(1, 2), (5, 3), (2, 3), (5, 2)`.

Source: Anton Shakov, "A 2-Regular Sequence That
Counts The Divisors of `n^2 + 1`", Journal of Integer
Sequences 28 (2025), Article 25.6.2, Section 3, Figure 1. -/
theorem integerPairTree_nodeAtPath_row_two :
    integerPairTree.nodeAtPath [false, false] = (1, 2) ∧
      integerPairTree.nodeAtPath [false, true] = (5, 3) ∧
      integerPairTree.nodeAtPath [true, false] = (2, 3) ∧
      integerPairTree.nodeAtPath [true, true] = (5, 2) := by
  norm_num [integerPairTree, MetaMathlibExt.TripSternTree.nodeAtPath]

/-- Left transition on valid natural pairs `(d, m)` with `1 ≤ d` and `d ∣ m^2 + 1`. -/
private lemma leftTransition_nat {d m : ℕ} (hdvd : d ∣ m ^ 2 + 1) :
    integerPairTree.leftTransition ((d : ℚ), (m : ℚ)) = ((d : ℚ), ((m + d : ℕ) : ℚ)) ∧
      d ∣ (m + d) ^ 2 + 1 := by
  refine ⟨?_, ?_⟩
  · simp [integerPairTree]
  · obtain ⟨q, hq⟩ := hdvd
    refine ⟨q + 2 * m + d, ?_⟩
    have h : (m + d) ^ 2 + 1 = (m ^ 2 + 1) + d * (2 * m + d) := by ring
    rw [h, hq]; ring

/-- Right transition on valid natural pairs `(d, m)` with `1 ≤ d` and `m^2 + 1 = d * q`. -/
private lemma rightTransition_nat {d m q : ℕ} (hd : 1 ≤ d) (hq : m ^ 2 + 1 = d * q) :
    integerPairTree.rightTransition ((d : ℚ), (m : ℚ)) =
        (((q + 2 * m + d : ℕ) : ℚ), ((m + q : ℕ) : ℚ)) ∧
      1 ≤ q + 2 * m + d ∧ (m + q) ^ 2 + 1 = (q + 2 * m + d) * q := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqQ : (m : ℚ) ^ 2 + 1 = (d : ℚ) * (q : ℚ) := by exact_mod_cast hq
  refine ⟨?_, by omega, ?_⟩
  · simp only [integerPairTree, Prod.mk.injEq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    constructor
    · rw [div_eq_iff hd0]
      have h1 : ((m : ℚ) + (d : ℚ)) ^ 2 + 1 =
          ((m : ℚ) ^ 2 + 1) + (2 * (m : ℚ) + (d : ℚ)) * (d : ℚ) := by
        ring
      rw [h1, hqQ]; ring
    · have hdiv : ((m : ℚ) ^ 2 + 1) / (d : ℚ) = (q : ℚ) := by
        rw [div_eq_iff hd0, hqQ]; ring
      rw [hdiv]
  · have h : (m + q) ^ 2 + 1 = (m ^ 2 + 1) + 2 * m * q + q ^ 2 := by ring
    rw [h, hq]; ring

/-- **Lemma 5**: every pair `(d, m)` on the integer pair
tree consists of integers with `d ≥ 1`, `m ≥ 0` and
`d ∣ m^2 + 1`.

Source: Anton Shakov, "A 2-Regular Sequence That
Counts The Divisors of `n^2 + 1`", Journal of Integer
Sequences 28 (2025), Article 25.6.2, Lemma 5 (`jis-2025-25.6.2-lem-5`). -/
theorem integerPairTree_nodeAtPath_dvd (w : List Bool) :
    ∃ d m : ℕ, integerPairTree.nodeAtPath w = ((d : ℚ), (m : ℚ)) ∧
      1 ≤ d ∧ d ∣ m ^ 2 + 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨1, 0, ?_, le_rfl, dvd_refl 1⟩
    simp [integerPairTree, MetaMathlibExt.TripSternTree.nodeAtEmptyPath]
  | append_singleton w b ih =>
    obtain ⟨d, m, hw, hd, hdvd⟩ := ih
    cases b with
    | false =>
      rw [MetaMathlibExt.TripSternTree.nodeAtPathAppendLeft, hw]
      obtain ⟨hL, hdvd'⟩ := leftTransition_nat hdvd
      exact ⟨d, m + d, hL, hd, hdvd'⟩
    | true =>
      rw [MetaMathlibExt.TripSternTree.nodeAtPathAppendRight, hw]
      obtain ⟨q, hq⟩ := hdvd
      obtain ⟨hR, hd', hq'⟩ := rightTransition_nat hd hq
      exact ⟨q + 2 * m + d, m + q, hR, hd', ⟨q, hq'⟩⟩

/-- Existence of a path for every valid natural pair `(d, m)`, by strong induction on `d + m`. -/
private lemma exists_integerPairTree_nodeAtPath (n : ℕ) :
    ∀ d m : ℕ, d + m = n → 1 ≤ d → d ∣ m ^ 2 + 1 →
      ∃ w : List Bool, integerPairTree.nodeAtPath w = ((d : ℚ), (m : ℚ)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d m hsum hd hdvd
    by_cases hm0 : m = 0
    · subst hm0
      have hd1 : d = 1 := by
        have h1 : d ∣ 1 := by simpa using hdvd
        exact le_antisymm (Nat.le_of_dvd Nat.one_pos h1) hd
      subst hd1
      exact ⟨[], by simp [integerPairTree, MetaMathlibExt.TripSternTree.nodeAtEmptyPath]⟩
    · by_cases hdm : d ≤ m
      · -- Preimage via left transition: `(d, m - d)` with `d + (m - d) = m < d + m`.
        have hdvd' : d ∣ (m - d) ^ 2 + 1 := by
          obtain ⟨q, hq⟩ := hdvd
          have hsub : (m - d) ^ 2 + 1 + d * (2 * (m - d) + d) = m ^ 2 + 1 := by
            zify [hdm]; ring
          have hle : d * (2 * (m - d) + d) ≤ d * q := by omega
          have hqle : 2 * (m - d) + d ≤ q := Nat.le_of_mul_le_mul_left hle (by omega)
          refine ⟨q - (2 * (m - d) + d), ?_⟩
          zify [hdm, hqle] at hsub hq ⊢
          linarith
        obtain ⟨w, hw⟩ := ih (d + (m - d)) (by omega) d (m - d) rfl hd hdvd'
        refine ⟨w ++ [false], ?_⟩
        rw [MetaMathlibExt.TripSternTree.nodeAtPathAppendLeft, hw, (leftTransition_nat hdvd').1]
        congr 1; exact_mod_cast Nat.sub_add_cancel hdm
      · -- Preimage via right transition: `1 ≤ m < d`, `m^2 + 1 = d * q`.
        have hmd : m < d := Nat.lt_of_not_ge hdm
        obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 1 ≤ q := by
          by_contra h0; push Not at h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          omega
        have hq_le : q ≤ m := by
          by_contra hgt; push Not at hgt
          have h1 : (m + 1) * (m + 1) ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
          have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have h2 : m ^ 2 + 1 < (m + 1) * (m + 1) := by nlinarith
          omega
        -- Set `m₀ = m - q` and `d₀ = d + q - 2 * m`; show `1 ≤ d₀` and `m₀^2 + 1 = d₀ * q`.
        have hd0_gt : 2 * m < d + q := by
          by_contra hle; push Not at hle
          have h1 : d * (d + q) ≤ d * (2 * m) := Nat.mul_le_mul_left d hle
          have h2 : d * (d + q) = d ^ 2 + (m ^ 2 + 1) := by rw [mul_add, ← hq]; ring
          have h3 : (d - m) ^ 2 + 1 ≤ 0 := by
            zify [hmd.le] at h1 h2 ⊢; nlinarith
          omega
        let m₀ := m - q
        let d₀ := d + q - 2 * m
        have hd0_pos : 1 ≤ d₀ := by omega
        have hq0 : m₀ ^ 2 + 1 = d₀ * q := by
          dsimp only [m₀, d₀]
          zify [hq_le, (by omega : 2 * m ≤ d + q)] at hq ⊢
          nlinarith
        have hlt : d₀ + m₀ < n := by omega
        obtain ⟨w, hw⟩ := ih (d₀ + m₀) hlt d₀ m₀ rfl hd0_pos ⟨q, hq0⟩
        refine ⟨w ++ [true], ?_⟩
        rw [MetaMathlibExt.TripSternTree.nodeAtPathAppendRight, hw,
          (rightTransition_nat hd0_pos hq0).1]
        have hd_eq : q + 2 * m₀ + d₀ = d := by omega
        have hm_eq : m₀ + q = m := by omega
        rw [hd_eq, hm_eq]

/-- Injectivity of `integerPairTree.nodeAtPath`: distinct paths yield distinct nodes. -/
private lemma nodeAtPath_injective : Function.Injective integerPairTree.nodeAtPath := by
  intro w₁
  induction w₁ using List.reverseRecOn with
  | nil =>
    intro w₂ h
    cases w₂ using List.reverseRecOn with
    | nil => rfl
    | append_singleton w₂ b =>
      obtain ⟨d, m, hw₂, hd, hdvd⟩ := integerPairTree_nodeAtPath_dvd w₂
      rw [MetaMathlibExt.TripSternTree.nodeAtEmptyPath] at h
      have hseed : integerPairTree.seed = (1, 0) := rfl
      rw [hseed] at h
      cases b with
      | false =>
        rw [MetaMathlibExt.TripSternTree.nodeAtPathAppendLeft, hw₂,
          (leftTransition_nat hdvd).1] at h
        have hm0 : ((m + d : ℕ) : ℚ) = 0 := (Prod.mk.inj h).2.symm
        have : m + d = 0 := by exact_mod_cast hm0
        omega
      | true =>
        obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 1 ≤ q := by
          by_contra h0; push Not at h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq; omega
        rw [MetaMathlibExt.TripSternTree.nodeAtPathAppendRight, hw₂,
          (rightTransition_nat hd hq).1] at h
        have hm0 : ((m + q : ℕ) : ℚ) = 0 := (Prod.mk.inj h).2.symm
        have : m + q = 0 := by exact_mod_cast hm0
        omega
  | append_singleton w₁ b₁ ih =>
    intro w₂ h
    cases w₂ using List.reverseRecOn with
    | nil =>
      obtain ⟨d, m, hw₁, hd, hdvd⟩ := integerPairTree_nodeAtPath_dvd w₁
      rw [MetaMathlibExt.TripSternTree.nodeAtEmptyPath] at h
      have hseed : integerPairTree.seed = (1, 0) := rfl
      rw [hseed] at h
      cases b₁ with
      | false =>
        rw [MetaMathlibExt.TripSternTree.nodeAtPathAppendLeft, hw₁,
          (leftTransition_nat hdvd).1] at h
        have hm0 : ((m + d : ℕ) : ℚ) = 0 := (Prod.mk.inj h).2
        have : m + d = 0 := by exact_mod_cast hm0
        omega
      | true =>
        obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 1 ≤ q := by
          by_contra h0; push Not at h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq; omega
        rw [MetaMathlibExt.TripSternTree.nodeAtPathAppendRight, hw₁,
          (rightTransition_nat hd hq).1] at h
        have hm0 : ((m + q : ℕ) : ℚ) = 0 := (Prod.mk.inj h).2
        have : m + q = 0 := by exact_mod_cast hm0
        omega
    | append_singleton w₂ b₂ =>
      obtain ⟨d₁, m₁, hw₁, hd₁, hdvd₁⟩ := integerPairTree_nodeAtPath_dvd w₁
      obtain ⟨d₂, m₂, hw₂, hd₂, hdvd₂⟩ := integerPairTree_nodeAtPath_dvd w₂
      cases b₁ <;> cases b₂
      · rw [MetaMathlibExt.TripSternTree.nodeAtPathAppendLeft,
          MetaMathlibExt.TripSternTree.nodeAtPathAppendLeft, hw₁, hw₂,
          (leftTransition_nat hdvd₁).1, (leftTransition_nat hdvd₂).1] at h
        have h1 : d₁ = d₂ := by exact_mod_cast (Prod.mk.inj h).1
        have h2 : m₁ + d₁ = m₂ + d₂ := by exact_mod_cast (Prod.mk.inj h).2
        have hm : m₁ = m₂ := by omega
        have hw_eq : integerPairTree.nodeAtPath w₁ = integerPairTree.nodeAtPath w₂ := by
          rw [hw₁, hw₂, h1, hm]
        rw [ih hw_eq]
      · obtain ⟨q₂, hq₂⟩ := hdvd₂
        rw [MetaMathlibExt.TripSternTree.nodeAtPathAppendLeft,
          MetaMathlibExt.TripSternTree.nodeAtPathAppendRight, hw₁, hw₂,
          (leftTransition_nat hdvd₁).1, (rightTransition_nat hd₂ hq₂).1] at h
        have h1 : d₁ = q₂ + 2 * m₂ + d₂ := by exact_mod_cast (Prod.mk.inj h).1
        have h2 : m₁ + d₁ = m₂ + q₂ := by exact_mod_cast (Prod.mk.inj h).2
        omega
      · obtain ⟨q₁, hq₁⟩ := hdvd₁
        rw [MetaMathlibExt.TripSternTree.nodeAtPathAppendRight,
          MetaMathlibExt.TripSternTree.nodeAtPathAppendLeft, hw₁, hw₂,
          (rightTransition_nat hd₁ hq₁).1, (leftTransition_nat hdvd₂).1] at h
        have h1 : q₁ + 2 * m₁ + d₁ = d₂ := by exact_mod_cast (Prod.mk.inj h).1
        have h2 : m₁ + q₁ = m₂ + d₂ := by exact_mod_cast (Prod.mk.inj h).2
        omega
      · obtain ⟨q₁, hq₁⟩ := hdvd₁
        obtain ⟨q₂, hq₂⟩ := hdvd₂
        have hR₁ := rightTransition_nat hd₁ hq₁
        have hR₂ := rightTransition_nat hd₂ hq₂
        rw [MetaMathlibExt.TripSternTree.nodeAtPathAppendRight,
          MetaMathlibExt.TripSternTree.nodeAtPathAppendRight, hw₁, hw₂, hR₁.1, hR₂.1] at h
        have h1 : q₁ + 2 * m₁ + d₁ = q₂ + 2 * m₂ + d₂ := by exact_mod_cast (Prod.mk.inj h).1
        have h2 : m₁ + q₁ = m₂ + q₂ := by exact_mod_cast (Prod.mk.inj h).2
        have hmul : (q₁ + 2 * m₁ + d₁) * q₁ = (q₁ + 2 * m₁ + d₁) * q₂ := by
          rw [← hR₁.2.2, h2, hR₂.2.2, ← h1]
        have hq_eq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_left (by omega) hmul
        have hm_eq : m₁ = m₂ := by omega
        have hd_eq : d₁ = d₂ := by omega
        have hw_eq : integerPairTree.nodeAtPath w₁ = integerPairTree.nodeAtPath w₂ := by
          rw [hw₁, hw₂, hd_eq, hm_eq]
        rw [ih hw_eq]

/-- **Lemma 6**: if `d ≥ 1`, `m ≥ 0` and `d ∣ m^2 + 1`,
then `(d, m)` appears on the integer pair tree exactly once
(at exactly one path).

Source: Anton Shakov, "A 2-Regular Sequence That
Counts The Divisors of `n^2 + 1`", Journal of Integer
Sequences 28 (2025), Article 25.6.2, Lemma 6 (`jis-2025-25.6.2-lem-6`). -/
theorem existsUnique_integerPairTree_nodeAtPath (d m : ℕ)
    (hd : 1 ≤ d) (hdvd : d ∣ m ^ 2 + 1) :
    ∃! w : List Bool,
      integerPairTree.nodeAtPath w = ((d : ℚ), (m : ℚ)) := by
  obtain ⟨w, hw⟩ := exists_integerPairTree_nodeAtPath (d + m) d m rfl hd hdvd
  exact ⟨w, hw, fun w' hw' => nodeAtPath_injective (hw'.trans hw.symm)⟩

end MathlibExt.NumberTheory.ShakovTwoRegularWanted
