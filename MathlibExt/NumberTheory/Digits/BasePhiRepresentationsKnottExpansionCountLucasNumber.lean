/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.Digits.BasePhiLucasPowers

/-!
# Knott expansions of Lucas numbers

We prove that for every `n ≥ 1` each of the Lucas numbers `lucasNumber (2 * n)` and
`lucasNumber (2 * n + 1)` has exactly `2 * n + 1` Knott expansions
(`knottExpansionCount_lucasNumber`).

The proof reads an expansion from its highest position down. If every position of an expansion
is at most `k` and neither `k` nor `k - 1` is occupied, its value is less than `φ ^ k`. An
expansion of `φ ^ a` with all positions at most `a` is either `{a}`, or it occupies `a - 1` and
continues with an expansion of `φ ^ (a - 2)`. Let such a tail lie below all other digits of a
Knott expansion. If the other digits are at positions `a + 2` or above, the tail is `{a}`; if
the tail avoids position `a` and the other digits are at positions `a` or above, it is
`{a - 1, a - 2}`. Any other tail would make the expansion end in the digits `011`.

* `lucasNumber (2 * n) = φ ^ (2 * n) + φ ^ (-(2 * n))`. A Knott expansion with positions at most
  `k = -(2 * n) + 2 * t` and value `φ ^ k + φ ^ (-(2 * n))` is, when `t ≥ 1`, either
  `{k, -(2 * n)}`, or it occupies `k - 1` and continues as such an expansion for `t - 1`; for
  `t = 0` the only one is `{-(2 * n), -(2 * n) - 1, -(2 * n) - 2}`.
* `lucasNumber (2 * n + 1) = φ ^ (2 * n + 1) - φ ^ (-(2 * n) - 1)`. A Knott expansion with
  positions at most `k = -(2 * n) + 2 * t` and value `φ ^ (k + 1) - φ ^ (-(2 * n) - 1)` is,
  when `t ≥ 1`, either the interval of positions from `-(2 * n) - 2` to `k - 1`, or it occupies
  `k` and continues as such an expansion for `t - 1`; for `t = 0` the only one is `{-(2 * n)}`.

In both cases there are `t + 1` such expansions, and `t = 2 * n` gives the theorem.

## References

* Michel Dekking and Ad van Loon, *Counting Base Phi Representations*, Fibonacci Quarterly 62
  (2024), no. 2, 112-124, Theorem 3.3.
-/

open scoped goldenRatio

namespace MetaMathlibExt

namespace KnottExpansionCountLucasNumber

open BasePhiRepresentations

private lemma phi_zpow_pos (i : ℤ) : 0 < φ ^ i := zpow_pos Real.goldenRatio_pos i

private lemma zpow_lt_iff {i j : ℤ} : φ ^ i < φ ^ j ↔ i < j :=
  zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio

private lemma zpow_le_iff {i j : ℤ} : φ ^ i ≤ φ ^ j ↔ i ≤ j :=
  zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio

-- The golden ratio recurrence with the exponents given by equations.
private lemma pow_rel {i j k : ℤ} (hj : j = i + 1) (hk : k = i + 2) :
    φ ^ k = φ ^ j + φ ^ i := by
  have h := pow_add_prev (i + 1)
  rw [show i + 1 - 1 = i by ring, show i + 1 + 1 = i + 2 by ring] at h
  rw [hj, hk]
  linarith

private lemma value_insert_of_notMem {S : Finset ℤ} {a : ℤ} (ha : a ∉ S) :
    basePhiValue (insert a S) = φ ^ a + basePhiValue S :=
  Finset.sum_insert ha

private lemma value_erase {S : Finset ℤ} {i : ℤ} (hi : i ∈ S) :
    basePhiValue (S.erase i) = basePhiValue S - φ ^ i := by
  rw [basePhiValue, basePhiValue, ← Finset.add_sum_erase S _ hi]
  ring

-- Positions at most `k` give a value below `φ ^ (k + 2)`.
private lemma value_lt_of_le {S : Finset ℤ} {k : ℤ} (hS : ∀ i ∈ S, i ≤ k) :
    basePhiValue S < φ ^ (k + 2) := by
  induction S using Finset.induction_on_max generalizing k with
  | empty => simpa [basePhiValue_empty] using phi_zpow_pos (k + 2)
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs : basePhiValue s < φ ^ (a - 1 + 2) := ih fun i hi => by
      have := ha i hi
      omega
    have hak : a ≤ k := hS a (Finset.mem_insert_self a s)
    rw [value_insert_of_notMem has]
    calc φ ^ a + basePhiValue s < φ ^ a + φ ^ (a - 1 + 2) := by linarith
      _ = φ ^ (a + 2) := by rw [pow_rel (i := a) (j := a + 1) rfl rfl]; ring_nf
      _ ≤ φ ^ (k + 2) := zpow_le_iff.mpr (by omega)

private lemma le_of_value_lt {S : Finset ℤ} {k : ℤ} (h : basePhiValue S < φ ^ (k + 1)) :
    ∀ i ∈ S, i ≤ k := fun i hi => by
  have := zpow_lt_iff.mp ((value_pow_le_of_mem hi).trans_lt h)
  omega

-- If the value reaches `φ ^ (k + 1)`, the position `k` is occupied.
private lemma mem_of_le_of_value {S : Finset ℤ} {k : ℤ} (hS : ∀ i ∈ S, i ≤ k)
    (hv : φ ^ (k + 1) ≤ basePhiValue S) : k ∈ S := by
  by_contra hk
  have h := value_lt_of_le (S := S) (k := k - 1) fun i hi => by
    have := hS i hi
    have : i ≠ k := fun e => hk (e ▸ hi)
    omega
  rw [show k - 1 + 2 = k + 1 by ring] at h
  linarith

private lemma eq_empty_of_value_eq_zero {S : Finset ℤ} (h : basePhiValue S = 0) : S = ∅ := by
  by_contra hne
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  linarith [value_pow_le_of_mem hi, phi_zpow_pos i]

private lemma eq_singleton_of_value {U : Finset ℤ} {a : ℤ} (hv : basePhiValue U = φ ^ a)
    (ha : a ∈ U) : U = {a} := by
  have h := value_erase ha
  rw [hv, sub_self] at h
  rw [← Finset.insert_erase ha, eq_empty_of_value_eq_zero h]
  rfl

-- An expansion of `φ ^ a` with positions at most `a` and without `a` continues at `a - 1`.
private lemma tail_step {U : Finset ℤ} {a : ℤ} (hv : basePhiValue U = φ ^ a)
    (hle : ∀ i ∈ U, i ≤ a) (ha : a ∉ U) :
    a - 1 ∈ U ∧ basePhiValue (U.erase (a - 1)) = φ ^ (a - 2) ∧
      ∀ i ∈ U.erase (a - 1), i ≤ a - 2 := by
  have ha1 : a - 1 ∈ U := mem_of_le_of_value (fun i hi => by
    have := hle i hi
    have : i ≠ a := fun e => ha (e ▸ hi)
    omega) (by rw [hv, sub_add_cancel])
  refine ⟨ha1, ?_, fun i hi => ?_⟩
  · rw [value_erase ha1, hv, pow_rel (i := a - 2) (j := a - 1) (k := a) (by ring) (by ring)]
    ring
  · have := hle i (Finset.mem_of_mem_erase hi)
    have := Finset.ne_of_mem_erase hi
    have : i ≠ a := fun e => ha (e ▸ Finset.mem_of_mem_erase hi)
    omega

private lemma knott_iff_of_isLeast {S : Finset ℤ} {m : ℤ} (hm : m ∈ S)
    (hmin : ∀ j ∈ S, m ≤ j) :
    SatisfiesKnottCondition S ↔ ¬ (m + 1 ∈ S ∧ m + 2 ∉ S) := by
  refine ⟨fun h => h m hm hmin, fun h m' hm' hmin' => ?_⟩
  obtain rfl : m' = m := le_antisymm (hmin' m hm) (hmin m' hm')
  exact h

-- A tail expanding `φ ^ a` below an occupied `a + 1` and an empty `a + 2` ends in `011`.
private lemma not_knott_of_tail (n : ℕ) : ∀ (U S : Finset ℤ) (a : ℤ), U.card = n →
    basePhiValue U = φ ^ a → (∀ i ∈ U, i ≤ a) → U ⊆ S → (∀ i ∈ S, i ∉ U → a + 1 ≤ i) →
    a + 1 ∈ S → a + 2 ∉ S → ¬ SatisfiesKnottCondition S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U S a hn hv hle hsub hout h1 h2 hK
  by_cases ha : a ∈ U
  · have hU := eq_singleton_of_value hv ha
    subst hU
    have hmin : ∀ j ∈ S, a ≤ j := fun j hj => by
      by_cases hja : j = a
      · omega
      · have := hout j hj (by simpa using hja)
        omega
    exact (knott_iff_of_isLeast (hsub (Finset.mem_singleton_self a)) hmin).mp hK ⟨h1, h2⟩
  · obtain ⟨ha1, hv', hle'⟩ := tail_step hv hle ha
    have hcard : (U.erase (a - 1)).card < n := by
      rw [← hn]
      exact Finset.card_erase_lt_of_mem ha1
    refine ih _ hcard (U.erase (a - 1)) S (a - 2) rfl hv' hle'
      ((Finset.erase_subset _ _).trans hsub) (fun i hi hni => ?_) ?_ ?_ hK
    · by_cases hiU : i ∈ U
      · have : i = a - 1 := by
          by_contra h
          exact hni (Finset.mem_erase.mpr ⟨h, hiU⟩)
        omega
      · have := hout i hi hiU
        omega
    · rw [show a - 2 + 1 = a - 1 by ring]
      exact hsub ha1
    · rw [show a - 2 + 2 = a by ring]
      intro haS
      have := hout a haS ha
      omega

-- Below digits starting at `a + 2`, the only Knott tail expanding `φ ^ a` is `{a}`.
private lemma tail_eq_singleton {U S : Finset ℤ} {a : ℤ} (hv : basePhiValue U = φ ^ a)
    (hle : ∀ i ∈ U, i ≤ a) (hsub : U ⊆ S) (hout : ∀ i ∈ S, i ∉ U → a + 2 ≤ i)
    (hK : SatisfiesKnottCondition S) : U = {a} := by
  by_cases ha : a ∈ U
  · exact eq_singleton_of_value hv ha
  · exfalso
    obtain ⟨ha1, hv', hle'⟩ := tail_step hv hle ha
    refine not_knott_of_tail _ (U.erase (a - 1)) S (a - 2) rfl hv' hle'
      ((Finset.erase_subset _ _).trans hsub) (fun i hi hni => ?_) ?_ ?_ hK
    · by_cases hiU : i ∈ U
      · have : i = a - 1 := by
          by_contra h
          exact hni (Finset.mem_erase.mpr ⟨h, hiU⟩)
        omega
      · have := hout i hi hiU
        omega
    · rw [show a - 2 + 1 = a - 1 by ring]
      exact hsub ha1
    · rw [show a - 2 + 2 = a by ring]
      intro haS
      have := hout a haS ha
      omega

-- Below digits starting at `a`, the only Knott tail expanding `φ ^ a` without `a` is
-- `{a - 1, a - 2}`.
private lemma tail_eq_pair {U S : Finset ℤ} {a : ℤ} (hv : basePhiValue U = φ ^ a)
    (hle : ∀ i ∈ U, i ≤ a - 1) (hsub : U ⊆ S) (hout : ∀ i ∈ S, i ∉ U → a ≤ i)
    (hK : SatisfiesKnottCondition S) : U = {a - 1, a - 2} := by
  have haU : a ∉ U := fun h => by
    have := hle a h
    omega
  obtain ⟨ha1, hv', hle'⟩ := tail_step hv (fun i hi => (hle i hi).trans (by omega)) haU
  by_cases ha2 : a - 2 ∈ U.erase (a - 1)
  · rw [← Finset.insert_erase ha1, eq_singleton_of_value hv' ha2]
  · exfalso
    obtain ⟨ha3, hv'', hle''⟩ := tail_step hv' hle' ha2
    have hsub' : U.erase (a - 1) ⊆ S := (Finset.erase_subset _ _).trans hsub
    have ha2S : a - 2 ∉ S := fun h => by
      have hn : a - 2 ∉ U := fun h' => ha2 (Finset.mem_erase.mpr ⟨by omega, h'⟩)
      have := hout _ h hn
      omega
    refine not_knott_of_tail _ ((U.erase (a - 1)).erase (a - 2 - 1)) S (a - 2 - 2) rfl hv''
      hle'' ((Finset.erase_subset _ _).trans hsub') (fun i hi hni => ?_) ?_ ?_ hK
    · by_cases hiU : i ∈ U
      · have : i = a - 1 ∨ i = a - 2 - 1 := by
          by_contra h
          push Not at h
          exact hni (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hiU⟩⟩)
        omega
      · have := hout i hi hiU
        omega
    · rw [show a - 2 - 2 + 1 = a - 2 - 1 by ring]
      exact hsub' ha3
    · rwa [show a - 2 - 2 + 2 = a - 2 by ring]

private lemma knott_of_knott_insert {S : Finset ℤ} {a : ℤ} (hlt : ∀ i ∈ S, i < a)
    (hK : SatisfiesKnottCondition (insert a S))
    (hgap : a - 2 ∈ S → a - 1 ∈ S → ∃ j ∈ S, j < a - 2) : SatisfiesKnottCondition S := by
  intro m hm hmin ⟨hm1, hm2⟩
  refine hK m (Finset.mem_insert_of_mem hm) (fun j hj => ?_)
    ⟨Finset.mem_insert_of_mem hm1, fun h => ?_⟩
  · rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (hlt m hm).le
    · exact hmin j hj
  · rcases Finset.mem_insert.mp h with he | he
    · obtain ⟨j, hj, hjlt⟩ := hgap (by rwa [show a - 2 = m by omega])
        (by rwa [show a - 1 = m + 1 by omega])
      have := hmin j hj
      omega
    · exact hm2 he

private lemma knott_insert {S : Finset ℤ} {a : ℤ} (hK : SatisfiesKnottCondition S)
    (hex : ∃ j ∈ S, j + 2 ≤ a) : SatisfiesKnottCondition (insert a S) := by
  intro m hm hmin ⟨hm1, hm2⟩
  obtain ⟨j, hj, hja⟩ := hex
  have hmj := hmin j (Finset.mem_insert_of_mem hj)
  have hmS : m ∈ S := by
    rcases Finset.mem_insert.mp hm with rfl | h
    · omega
    · exact h
  refine hK m hmS (fun i hi => hmin i (Finset.mem_insert_of_mem hi))
    ⟨?_, fun h => hm2 (Finset.mem_insert_of_mem h)⟩
  rcases Finset.mem_insert.mp hm1 with h | h
  · omega
  · exact h

private lemma ncard_insert_image {s : Set (Finset ℤ)} {x : Finset ℤ} {a : ℤ} (hs : s.Finite)
    (ha : ∀ S ∈ s, a ∉ S) (hx : a ∉ x) :
    (insert x ((fun S => insert a S) '' s)).ncard = s.ncard + 1 := by
  rw [Set.ncard_insert_of_notMem _ (hs.image _), Set.InjOn.ncard_image]
  · intro S hS T hT h
    have := congrArg (fun U => U.erase a) h
    simpa [Finset.erase_insert (ha S hS), Finset.erase_insert (ha T hT)] using this
  · rintro ⟨S, -, h⟩
    exact hx (h ▸ Finset.mem_insert_self a S)

/-! ### Even Lucas numbers -/

-- Expansions with positions at most `A + 2 * t` and value `φ ^ (A + 2 * t) + φ ^ A`.
private def evenSet (A : ℤ) (t : ℕ) : Set (Finset ℤ) :=
  {S | (∀ i ∈ S, i ≤ A + 2 * t) ∧ basePhiValue S = φ ^ (A + 2 * t) + φ ^ A ∧
    SatisfiesKnottCondition S}

private lemma evenSet_zero (A : ℤ) : evenSet A 0 = {{A, A - 1, A - 2}} := by
  ext S
  simp only [evenSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero, mul_zero,
    add_zero]
  constructor
  · rintro ⟨hle, hv, hK⟩
    have hA : A ∈ S := mem_of_le_of_value hle (by
      rw [hv, pow_rel (i := A - 1) (j := A) (k := A + 1) (by ring) (by ring)]
      linarith [zpow_le_iff.mpr (show A - 1 ≤ A by omega)])
    have hU := tail_eq_pair (U := S.erase A) (S := S) (a := A)
      (by rw [value_erase hA, hv]; ring)
      (fun i hi => by
        have := hle i (Finset.mem_of_mem_erase hi)
        have := Finset.ne_of_mem_erase hi
        omega)
      (Finset.erase_subset _ _)
      (fun i hi hni => by
        have : i = A := by
          by_contra h
          exact hni (Finset.mem_erase.mpr ⟨h, hi⟩)
        omega) hK
    rw [← Finset.insert_erase hA, hU]
  · rintro rfl
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega
    · rw [value_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        basePhiValue, Finset.sum_pair (by omega),
        pow_rel (i := A - 2) (j := A - 1) (k := A) (by ring) (by ring)]
    · rw [knott_iff_of_isLeast (m := A - 2) (by simp) (fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        omega)]
      rintro ⟨-, h⟩
      exact h (by simp)

private lemma evenSet_succ (A : ℤ) (t : ℕ) :
    evenSet A (t + 1) = insert {A + 2 * t + 2, A}
      ((fun S => insert (A + 2 * t + 1) S) '' evenSet A t) := by
  ext S
  have hk : A + 2 * ((t + 1 : ℕ) : ℤ) = A + 2 * t + 2 := by push_cast; ring
  simp only [evenSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, hk]
  constructor
  · rintro ⟨hle, hv, hK⟩
    by_cases hc : A + 2 * t + 2 ∈ S
    · left
      have hv' : basePhiValue (S.erase (A + 2 * t + 2)) = φ ^ A := by
        rw [value_erase hc, hv]
        ring
      have hU := tail_eq_singleton (U := S.erase (A + 2 * t + 2)) (S := S) (a := A) hv'
        (le_of_value_lt (by rw [hv']; exact zpow_lt_iff.mpr (by omega)))
        (Finset.erase_subset _ _)
        (fun i hi hni => by
          have : i = A + 2 * t + 2 := by
            by_contra h
            exact hni (Finset.mem_erase.mpr ⟨h, hi⟩)
          omega) hK
      rw [← Finset.insert_erase hc, hU]
    · right
      have hc1 : A + 2 * t + 1 ∈ S := mem_of_le_of_value (fun i hi => by
        have := hle i hi
        have : i ≠ A + 2 * t + 2 := fun e => hc (e ▸ hi)
        omega) (by
          rw [hv, show A + 2 * t + 1 + 1 = A + 2 * t + 2 by ring]
          linarith [phi_zpow_pos A])
      have hle' : ∀ i ∈ S.erase (A + 2 * t + 1), i ≤ A + 2 * t := fun i hi => by
        have := hle i (Finset.mem_of_mem_erase hi)
        have := Finset.ne_of_mem_erase hi
        have : i ≠ A + 2 * t + 2 := fun e => hc (e ▸ Finset.mem_of_mem_erase hi)
        omega
      have hv' : basePhiValue (S.erase (A + 2 * t + 1)) = φ ^ (A + 2 * t) + φ ^ A := by
        rw [value_erase hc1, hv, pow_rel (i := A + 2 * t) (j := A + 2 * t + 1) rfl rfl]
        ring
      refine ⟨S.erase (A + 2 * t + 1), ⟨hle', hv', ?_⟩, Finset.insert_erase hc1⟩
      refine knott_of_knott_insert (a := A + 2 * t + 1) (fun i hi => by
        have := hle' i hi
        omega) (by rwa [Finset.insert_erase hc1]) (fun h2 h1 => ?_)
      by_contra hno
      push Not at hno
      have hpair : S.erase (A + 2 * t + 1) = {A + 2 * t, A + 2 * t - 1} := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hi
          have := hle' i hi
          have := hno i hi
          omega
        · rintro (rfl | rfl)
          · rwa [show A + 2 * t + 1 - 1 = A + 2 * t by ring] at h1
          · rwa [show A + 2 * t + 1 - 2 = A + 2 * t - 1 by ring] at h2
      rw [hpair, basePhiValue, Finset.sum_pair (by omega)] at hv'
      have he : φ ^ (A + 2 * t - 1) = φ ^ A := by linarith
      have h₁ := zpow_le_iff.mp he.le
      have h₂ := zpow_le_iff.mp he.ge
      omega
  · rintro (rfl | ⟨S', ⟨hle, hv, hK⟩, rfl⟩)
    · refine ⟨fun i hi => ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        omega
      · rw [basePhiValue, Finset.sum_pair (by omega)]
      · rw [knott_iff_of_isLeast (m := A) (by simp) (fun j hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          omega)]
        rintro ⟨h, -⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        omega
    · have hnot : A + 2 * t + 1 ∉ S' := fun h => by
        have := hle _ h
        omega
      refine ⟨fun i hi => ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · omega
        · have := hle i hi
          omega
      · rw [value_insert_of_notMem hnot, hv,
          pow_rel (i := A + 2 * t) (j := A + 2 * t + 1) rfl rfl]
        ring
      · refine knott_insert hK ?_
        by_contra hno
        push Not at hno
        have hsub : S' ⊆ {A + 2 * t} := fun i hi => by
          have := hle i hi
          have := hno i hi
          rw [Finset.mem_singleton]
          omega
        rcases Finset.subset_singleton_iff.mp hsub with h | h
        · rw [h, basePhiValue_empty] at hv
          linarith [phi_zpow_pos (A + 2 * t), phi_zpow_pos A]
        · rw [h, basePhiValue, Finset.sum_singleton] at hv
          linarith [phi_zpow_pos A]

private lemma evenSet_ncard (A : ℤ) (t : ℕ) : (evenSet A t).ncard = t + 1 := by
  induction t with
  | zero => rw [evenSet_zero, Set.ncard_singleton]
  | succ t ih =>
    rw [evenSet_succ, ncard_insert_image (Set.finite_of_ncard_ne_zero (by omega)), ih]
    · intro S hS h
      have := hS.1 _ h
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega

/-! ### Odd Lucas numbers -/

-- Expansions with positions at most `B + 2 * t` and value `φ ^ (B + 2 * t + 1) - φ ^ (B - 1)`.
private def oddSet (B : ℤ) (t : ℕ) : Set (Finset ℤ) :=
  {S | (∀ i ∈ S, i ≤ B + 2 * t) ∧ basePhiValue S = φ ^ (B + 2 * t + 1) - φ ^ (B - 1) ∧
    SatisfiesKnottCondition S}

private lemma value_Icc (lo : ℤ) (d : ℕ) :
    basePhiValue (Finset.Icc lo (lo - 1 + d)) = φ ^ (lo + 1 + d) - φ ^ (lo + 1) := by
  induction d with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), basePhiValue_empty, Nat.cast_zero, add_zero, sub_self]
  | succ d ih =>
    have he : Finset.Icc lo (lo - 1 + (d + 1 : ℕ)) =
        insert (lo + d) (Finset.Icc lo (lo - 1 + d)) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      push_cast
      omega
    rw [he, value_insert_of_notMem (by simp), ih,
      pow_rel (i := lo + d) (j := lo + 1 + d) (k := lo + 1 + (d + 1 : ℕ)) (by ring)
        (by push_cast; ring)]
    ring

-- Below digits starting at `B + 2 * s + 1`, a Knott tail of this value is an interval.
private lemma odd_chain (B : ℤ) (S : Finset ℤ) (hK : SatisfiesKnottCondition S) (s : ℕ) :
    ∀ U : Finset ℤ, U ⊆ S → (∀ i ∈ S, i ∉ U → B + 2 * s + 1 ≤ i) →
      (∀ i ∈ U, i ≤ B + 2 * s) → basePhiValue U = φ ^ (B + 2 * s + 2) - φ ^ (B - 1) →
      U = Finset.Icc (B - 2) (B + 2 * s) := by
  induction s with
  | zero =>
    intro U hsub hout hle hv
    simp only [Nat.cast_zero, mul_zero, add_zero] at hout hle hv ⊢
    have hB : B ∈ U := mem_of_le_of_value hle (by
      rw [hv, pow_rel (i := B) (j := B + 1) rfl rfl]
      linarith [zpow_le_iff.mpr (show B - 1 ≤ B by omega)])
    have hU := tail_eq_pair (U := U.erase B) (S := S) (a := B)
      (by
        rw [value_erase hB, hv, pow_rel (i := B) (j := B + 1) rfl rfl,
          pow_rel (i := B - 1) (j := B) (k := B + 1) (by ring) (by ring)]
        ring)
      (fun i hi => by
        have := hle i (Finset.mem_of_mem_erase hi)
        have := Finset.ne_of_mem_erase hi
        omega)
      ((Finset.erase_subset _ _).trans hsub)
      (fun i hi hni => by
        by_cases hiU : i ∈ U
        · have : i = B := by
            by_contra h
            exact hni (Finset.mem_erase.mpr ⟨h, hiU⟩)
          omega
        · have := hout i hi hiU
          omega) hK
    rw [← Finset.insert_erase hB, hU]
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  | succ s ih =>
    intro U hsub hout hle hv
    have hc : B + 2 * ((s + 1 : ℕ) : ℤ) = B + 2 * s + 2 := by push_cast; ring
    rw [hc] at hout hle hv ⊢
    have hcU : B + 2 * s + 2 ∈ U := mem_of_le_of_value hle (by
      rw [hv, pow_rel (i := B + 2 * s + 2) (j := B + 2 * s + 2 + 1) rfl rfl]
      linarith [zpow_le_iff.mpr (show B - 1 ≤ B + 2 * s + 2 by omega)])
    have hv1 : basePhiValue (U.erase (B + 2 * s + 2)) =
        φ ^ (B + 2 * s + 2 + 1) - φ ^ (B - 1) := by
      rw [value_erase hcU, hv, pow_rel (i := B + 2 * s + 2) (j := B + 2 * s + 2 + 1) rfl rfl]
      ring
    have hle1 : ∀ i ∈ U.erase (B + 2 * s + 2), i ≤ B + 2 * s + 1 := fun i hi => by
      have := hle i (Finset.mem_of_mem_erase hi)
      have := Finset.ne_of_mem_erase hi
      omega
    have hc1 : B + 2 * s + 1 ∈ U.erase (B + 2 * s + 2) := mem_of_le_of_value hle1 (by
      rw [hv1, show B + 2 * s + 1 + 1 = B + 2 * s + 2 by ring,
        pow_rel (i := B + 2 * s + 1) (j := B + 2 * s + 2) (k := B + 2 * s + 2 + 1)
          (by ring) (by ring)]
      linarith [zpow_le_iff.mpr (show B - 1 ≤ B + 2 * s + 1 by omega)])
    have hU2 := ih ((U.erase (B + 2 * s + 2)).erase (B + 2 * s + 1))
      ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hsub))
      (fun i hi hni => by
        by_cases hiU : i ∈ U
        · have : i = B + 2 * s + 2 ∨ i = B + 2 * s + 1 := by
            by_contra h
            push Not at h
            exact hni (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hiU⟩⟩)
          omega
        · have := hout i hi hiU
          omega)
      (fun i hi => by
        have := hle1 i (Finset.mem_of_mem_erase hi)
        have := Finset.ne_of_mem_erase hi
        omega)
      (by
        rw [value_erase hc1, hv1,
          pow_rel (i := B + 2 * s + 1) (j := B + 2 * s + 2) (k := B + 2 * s + 2 + 1)
            (by ring) (by ring)]
        ring)
    rw [← Finset.insert_erase hcU, ← Finset.insert_erase hc1, hU2]
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega

private lemma oddSet_zero (B : ℤ) : oddSet B 0 = {{B}} := by
  have hB : φ ^ (B + 1) - φ ^ (B - 1) = φ ^ B := by
    rw [pow_rel (i := B - 1) (j := B) (k := B + 1) (by ring) (by ring)]
    ring
  ext S
  simp only [oddSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero, mul_zero, add_zero,
    hB]
  constructor
  · rintro ⟨hle, hv, hK⟩
    exact tail_eq_singleton hv hle subset_rfl (fun i hi hni => absurd hi hni) hK
  · rintro rfl
    refine ⟨fun i hi => (Finset.mem_singleton.mp hi).le, by simp [basePhiValue], ?_⟩
    rw [knott_iff_of_isLeast (m := B) (by simp) (fun j hj => (Finset.mem_singleton.mp hj).ge)]
    rintro ⟨h, -⟩
    simp at h

private lemma oddSet_succ (B : ℤ) (t : ℕ) :
    oddSet B (t + 1) = insert (Finset.Icc (B - 2) (B + 2 * t + 1))
      ((fun S => insert (B + 2 * t + 2) S) '' oddSet B t) := by
  ext S
  have hk : B + 2 * ((t + 1 : ℕ) : ℤ) = B + 2 * t + 2 := by push_cast; ring
  simp only [oddSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, hk]
  constructor
  · rintro ⟨hle, hv, hK⟩
    by_cases hc : B + 2 * t + 2 ∈ S
    · right
      have hv' : basePhiValue (S.erase (B + 2 * t + 2)) = φ ^ (B + 2 * t + 1) - φ ^ (B - 1) := by
        rw [value_erase hc, hv,
          pow_rel (i := B + 2 * t + 1) (j := B + 2 * t + 2) (k := B + 2 * t + 2 + 1)
            (by ring) (by ring)]
        ring
      have hle' : ∀ i ∈ S.erase (B + 2 * t + 2), i ≤ B + 2 * t :=
        le_of_value_lt (by
          rw [hv']
          linarith [phi_zpow_pos (B - 1)])
      refine ⟨S.erase (B + 2 * t + 2), ⟨hle', hv', ?_⟩, Finset.insert_erase hc⟩
      refine knott_of_knott_insert (a := B + 2 * t + 2) (fun i hi => by
        have := hle' i hi
        omega) (by rwa [Finset.insert_erase hc]) (fun _ h => ?_)
      have := hle' _ h
      omega
    · left
      have hc1 : B + 2 * t + 1 ∈ S := mem_of_le_of_value (fun i hi => by
        have := hle i hi
        have : i ≠ B + 2 * t + 2 := fun e => hc (e ▸ hi)
        omega) (by
          rw [hv, show B + 2 * t + 1 + 1 = B + 2 * t + 2 by ring,
            pow_rel (i := B + 2 * t + 1) (j := B + 2 * t + 2) (k := B + 2 * t + 2 + 1)
              (by ring) (by ring)]
          linarith [zpow_le_iff.mpr (show B - 1 ≤ B + 2 * t + 1 by omega)])
      have hU := odd_chain B S hK t (S.erase (B + 2 * t + 1)) (Finset.erase_subset _ _)
        (fun i hi hni => by
          have : i = B + 2 * t + 1 := by
            by_contra h
            exact hni (Finset.mem_erase.mpr ⟨h, hi⟩)
          omega)
        (fun i hi => by
          have := hle i (Finset.mem_of_mem_erase hi)
          have := Finset.ne_of_mem_erase hi
          have : i ≠ B + 2 * t + 2 := fun e => hc (e ▸ Finset.mem_of_mem_erase hi)
          omega)
        (by
          rw [value_erase hc1, hv,
            pow_rel (i := B + 2 * t + 1) (j := B + 2 * t + 2) (k := B + 2 * t + 2 + 1)
              (by ring) (by ring)]
          ring)
      rw [← Finset.insert_erase hc1, hU]
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
  · rintro (rfl | ⟨S', ⟨hle, hv, hK⟩, rfl⟩)
    · refine ⟨fun i hi => ?_, ?_, ?_⟩
      · rw [Finset.mem_Icc] at hi
        omega
      · rw [show B + 2 * t + 1 = B - 2 - 1 + ((2 * t + 4 : ℕ) : ℤ) by push_cast; ring, value_Icc,
          show B - 2 + 1 + ((2 * t + 4 : ℕ) : ℤ) = B + 2 * t + 2 + 1 by push_cast; ring,
          show B - 2 + 1 = B - 1 by ring]
      · rw [knott_iff_of_isLeast (m := B - 2) (by rw [Finset.mem_Icc]; omega) (fun j hj => by
          rw [Finset.mem_Icc] at hj
          omega)]
        simp only [Finset.mem_Icc]
        omega
    · have hnot : B + 2 * t + 2 ∉ S' := fun h => by
        have := hle _ h
        omega
      refine ⟨fun i hi => ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · omega
        · have := hle i hi
          omega
      · rw [value_insert_of_notMem hnot, hv,
          pow_rel (i := B + 2 * t + 1) (j := B + 2 * t + 2) (k := B + 2 * t + 2 + 1)
            (by ring) (by ring)]
        ring
      · refine knott_insert hK ?_
        obtain ⟨j, hj⟩ : S'.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          rintro rfl
          rw [basePhiValue_empty] at hv
          linarith [zpow_lt_iff.mpr (show B - 1 < B + 2 * t + 1 by omega)]
        exact ⟨j, hj, by have := hle j hj; omega⟩

private lemma oddSet_ncard (B : ℤ) (t : ℕ) : (oddSet B t).ncard = t + 1 := by
  induction t with
  | zero => rw [oddSet_zero, Set.ncard_singleton]
  | succ t ih =>
    rw [oddSet_succ, ncard_insert_image (Set.finite_of_ncard_ne_zero (by omega)), ih]
    · intro S hS h
      have := hS.1 _ h
      omega
    · simp

/-! ### Lucas numbers as sums of golden ratio powers -/

private lemma lucas_odd_value (n : ℕ) :
    (lucasNumber (2 * n + 1) : ℝ) = φ ^ (2 * (n : ℤ) + 1) - φ ^ (-(2 * (n : ℤ)) - 1) := by
  have h₀ := BasePhiLucasPowers.pair_value n
  have hrec : lucasNumber (2 * (n + 1)) = lucasNumber (2 * n + 1) + lucasNumber (2 * n) := by
    rw [show 2 * (n + 1) = 2 * n + 2 by ring]
    rfl
  have h₁ := BasePhiLucasPowers.pair_value (n + 1)
  rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, hrec, Nat.cast_add] at h₁
  have e₁ := pow_rel (i := 2 * (n : ℤ)) (j := 2 * (n : ℤ) + 1) (k := 2 * ((n : ℤ) + 1)) rfl
    (by ring)
  have e₂ := pow_rel (i := -(2 * ((n : ℤ) + 1))) (j := -(2 * (n : ℤ)) - 1) (k := -(2 * (n : ℤ)))
    (by ring) (by ring)
  linarith

private lemma knottExpansions_even (n : ℕ) (hn : 1 ≤ n) :
    knottExpansions (lucasNumber (2 * n)) = evenSet (-(2 * (n : ℤ))) (2 * n) := by
  have he : -(2 * (n : ℤ)) + 2 * ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by push_cast; ring
  ext S
  simp only [knottExpansions, evenSet, Set.mem_ofPred_eq, he,
    ← BasePhiLucasPowers.pair_value n]
  refine ⟨fun ⟨hv, hK⟩ => ⟨le_of_value_lt ?_, hv, hK⟩, fun ⟨_, hv, hK⟩ => ⟨hv, hK⟩⟩
  rw [hv, pow_rel (i := 2 * (n : ℤ) - 1) (j := 2 * (n : ℤ)) (k := 2 * (n : ℤ) + 1) (by ring)
    (by ring)]
  linarith [zpow_lt_iff.mpr (show -(2 * (n : ℤ)) < 2 * (n : ℤ) - 1 by omega)]

private lemma knottExpansions_odd (n : ℕ) :
    knottExpansions (lucasNumber (2 * n + 1)) = oddSet (-(2 * (n : ℤ))) (2 * n) := by
  have he : -(2 * (n : ℤ)) + 2 * ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by push_cast; ring
  ext S
  simp only [knottExpansions, oddSet, Set.mem_ofPred_eq, he, lucas_odd_value n]
  refine ⟨fun ⟨hv, hK⟩ => ⟨le_of_value_lt ?_, hv, hK⟩, fun ⟨_, hv, hK⟩ => ⟨hv, hK⟩⟩
  rw [hv]
  linarith [phi_zpow_pos (-(2 * (n : ℤ)) - 1)]

end KnottExpansionCountLucasNumber

/-- **Knott expansions of Lucas numbers.** For every $n \ge 1$, each of the Lucas numbers $L_{2n}$
and $L_{2n+1}$ (with $L_0 = 2$, $L_1 = 1$) has exactly $2n + 1$ Knott expansions.

Source: Michel Dekking and Ad van Loon, *Counting Base Phi Representations*,
Fibonacci Quarterly 62 (2024), Article 62-2/dekking11102023, Theorem 3.3
(`fq-2024-dekking11102023-thm-3.3`). -/
public theorem knottExpansionCount_lucasNumber (n : ℕ) (hn : 1 ≤ n) :
    knottExpansionCount (lucasNumber (2 * n)) = 2 * n + 1 ∧
      knottExpansionCount (lucasNumber (2 * n + 1)) = 2 * n + 1 := by
  refine ⟨?_, ?_⟩
  · rw [knottExpansionCount, KnottExpansionCountLucasNumber.knottExpansions_even n hn,
      KnottExpansionCountLucasNumber.evenSet_ncard]
  · rw [knottExpansionCount, KnottExpansionCountLucasNumber.knottExpansions_odd n,
      KnottExpansionCountLucasNumber.oddSet_ncard]

end MetaMathlibExt
