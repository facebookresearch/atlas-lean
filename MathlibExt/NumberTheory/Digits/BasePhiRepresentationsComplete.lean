/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.ChurchBicknellFibonacciConvolution
import MathlibExt.NumberTheory.Digits.BasePhiConjugate
import MathlibExt.NumberTheory.Digits.BasePhiLucasPowers
import MathlibExt.NumberTheory.Digits.BasePhiRepresentationsBergmanLowestPositionLucasInterval
public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
public import MathlibExt.NumberTheory.LucasSequence

/-!
# Counting base phi representations

This file proves the remaining theorems from Michel Dekking and Ad van Loon, *Counting Base Phi
Representations*, Fibonacci Quarterly 62 (2024), no. 2, 112–124:

* `knottExpansionCount_eq_of_recursion` (Theorem 2.3): recursion for $\mathrm{Tot}_\kappa(N)$.
* `knottExpansionCount_fib` (Theorem 3.2): $\mathrm{Tot}_\kappa(F_n) = F_n$ for $n \ge 1$.
* `bergman_tail_parity_iff_lucasInterval` (Proposition 5.1(a)): parity of the gap between the
  two lowest Bergman digits characterizes even vs. odd Lucas intervals.
-/

open scoped goldenRatio

namespace MetaMathlibExt

namespace BasePhiRepresentationsComplete

open BasePhiConjugate
open BasePhiLucasPowers
open BasePhiRepresentations

/-! ### Shared normalization and support helpers -/

private theorem value_nonneg (S : Finset ℤ) : 0 ≤ basePhiValue S :=
  Finset.sum_nonneg fun _ _ => (zpow_pos Real.goldenRatio_pos _).le

private theorem value_insert {S : Finset ℤ} {i : ℤ} (hi : i ∉ S) :
    basePhiValue (insert i S) = φ ^ i + basePhiValue S :=
  Finset.sum_insert hi

private theorem value_lt_all (S : Finset ℤ) (k : ℤ) (hk : ∀ i ∈ S, i < k) :
    basePhiValue S < φ ^ (k + 1) := by
  induction S using Finset.strongInductionOn generalizing k
  rename_i S ih
  by_cases hS : S.Nonempty
  · let m := S.max' hS
    have hm : m ∈ S := Finset.max'_mem _ _
    have hrest := ih (S.erase m) (Finset.erase_ssubset hm) m (fun i hi =>
      lt_of_le_of_ne (Finset.le_max' S i (Finset.mem_of_mem_erase hi))
        (Finset.ne_of_mem_erase hi))
    have heq : basePhiValue S = φ ^ m + basePhiValue (S.erase m) := by
      rw [← value_insert (Finset.notMem_erase m S), Finset.insert_erase hm]
    have hm' := hk m hm
    rw [heq]
    calc
      φ ^ m + basePhiValue (S.erase m) < φ ^ m + φ ^ (m + 1) := by linarith
      _ = φ ^ (m + 2) := by
        have h := pow_add_prev (m + 1)
        rw [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega] at h
        linarith
      _ ≤ φ ^ (k + 1) := zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, basePhiValue_empty]
    exact zpow_pos Real.goldenRatio_pos _

private theorem carry {S : Finset ℤ} {i : ℤ} (hi : i ∈ S)
    (hp : i - 1 ∈ S) (hn : i + 1 ∉ S) :
    basePhiValue (insert (i + 1) ((S.erase i).erase (i - 1))) = basePhiValue S := by
  have hp' : i - 1 ∈ S.erase i := Finset.mem_erase.mpr ⟨by omega, hp⟩
  have h₁ := value_insert (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at h₁
  have h₂ := value_insert (Finset.notMem_erase (i - 1) (S.erase i))
  rw [Finset.insert_erase hp'] at h₂
  rw [value_insert (fun h => hn (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))]
  linarith [pow_add_prev i]

private theorem exists_bergman_above (R : ℤ) (S : Finset ℤ) (hS : ∀ i ∈ S, R ≤ i) :
    ∃ T, IsBergmanExpansion T ∧ basePhiValue T = basePhiValue S ∧ ∀ i ∈ T, R ≤ i := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hB : IsBergmanExpansion S
    · exact ⟨S, hB, rfl, hS⟩
    · let A := S.filter (fun i => i - 1 ∈ S)
      have hA : A.Nonempty := by
        unfold IsBergmanExpansion at hB
        push Not at hB
        obtain ⟨i, hi, hj⟩ := hB
        exact ⟨i + 1, Finset.mem_filter.mpr ⟨hj, by simpa using hi⟩⟩
      let i := A.max' hA
      obtain ⟨hi, hp⟩ : i ∈ S ∧ i - 1 ∈ S :=
        Finset.mem_filter.mp (Finset.max'_mem _ _)
      have hn : i + 1 ∉ S := by
        intro hh
        have hle := Finset.le_max' A (i + 1)
          (Finset.mem_filter.mpr ⟨hh, by simpa using hi⟩)
        change i + 1 ≤ i at hle
        omega
      let U := insert (i + 1) ((S.erase i).erase (i - 1))
      have hfresh : i + 1 ∉ (S.erase i).erase (i - 1) :=
        fun h => hn (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hp' : i - 1 ∈ S.erase i := Finset.mem_erase.mpr ⟨by omega, hp⟩
      have hu : U.card < n := by
        have h₁ := Finset.card_erase_add_one hi
        have h₂ := Finset.card_erase_add_one hp'
        simp only [U, Finset.card_insert_of_notMem hfresh]
        omega
      obtain ⟨T, hT, hval, habove⟩ := ih U.card hu U (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · have := hS i hi; omega
        · exact hS j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))) rfl
      exact ⟨T, hT, hval.trans (carry hi hp hn), habove⟩

private theorem min_mem_of_bergman {S T : Finset ℤ} {R : ℤ}
    (hT : IsBergmanExpansion T) (hR : R ∈ T)
    (hv : basePhiValue S = basePhiValue T) (hS : ∀ i ∈ S, R ≤ i) : R ∈ S := by
  by_contra hn
  obtain ⟨U, hU, hval, hUmin⟩ := exists_bergman_above (R + 1) S (by
    intro i hi
    have := hS i hi
    have hne : i ≠ R := fun h => hn (h ▸ hi)
    omega)
  have heq := bergman_eq_of_value_eq hU hT (hval.trans hv)
  have := hUmin R (heq.symm ▸ hR)
  omega

private theorem knott_of_bergman {S T : Finset ℤ} {R : ℤ}
    (hT : IsBergmanExpansion T) (hR : R ∈ T)
    (hv : basePhiValue S = basePhiValue T) (hS : ∀ i ∈ S, R ≤ i) :
    SatisfiesKnottCondition S := by
  have hRS := min_mem_of_bergman hT hR hv hS
  intro m hm hmin hbad
  have heq : m = R := le_antisymm (hmin R hRS) (hS m hm)
  subst m
  obtain ⟨hp, hn⟩ := hbad
  let U := insert (R + 1 + 1) ((S.erase (R + 1)).erase R)
  have hUV : basePhiValue U = basePhiValue T := by
    have h := carry (i := R + 1) hp (by simpa using hm)
      (by simpa [add_assoc] using hn)
    simpa only [U, add_sub_cancel_right] using h.trans hv
  have hU : ∀ i ∈ U, R ≤ i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · omega
    · exact hS i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  have hRU := min_mem_of_bergman hT hR hUV hU
  rcases Finset.mem_insert.mp hRU with h | h
  · omega
  · exact Finset.notMem_erase _ _ h

private theorem min_eq_of_mem_of_le {S : Finset ℤ} {R : ℤ}
    (hR : R ∈ S) (hmin : ∀ i ∈ S, R ≤ i) : S.min = (R : WithTop ℤ) :=
  le_antisymm (Finset.min_le hR)
    (Finset.le_min fun i hi => WithTop.coe_le_coe.mpr (hmin i hi))

private theorem bergman_insert_above {S : Finset ℤ} {k : ℤ} (hB : IsBergmanExpansion S)
    (hk : ∀ i ∈ S, i + 1 < k) : IsBergmanExpansion (insert k S) := by
  intro i hi hj
  rcases Finset.mem_insert.mp hi with rfl | hi <;>
    rcases Finset.mem_insert.mp hj with hj | hj
  · omega
  · have := hk _ hj; omega
  · exact (hk _ hi).ne hj
  · exact hB i hi hj

private theorem bergman_insert_below {S : Finset ℤ} {k : ℤ} (hB : IsBergmanExpansion S)
    (hk : ∀ i ∈ S, k + 2 ≤ i) : IsBergmanExpansion (insert k S) := by
  intro i hi hj
  rcases Finset.mem_insert.mp hi with rfl | hi <;>
    rcases Finset.mem_insert.mp hj with hj | hj
  · omega
  · have := hk _ hj; omega
  · have := hk _ hi; omega
  · exact hB i hi hj

/-! ### Classification of Knott expansions -/

private theorem sum_run_even (m : ℤ) (q : ℕ) :
    basePhiValue ((Finset.range (2 * q)).image fun j : ℕ => m + (j : ℤ)) =
      basePhiValue ((Finset.range q).image fun r : ℕ => m + 2 * (r : ℤ) + 2) := by
  have hinj1 : Function.Injective (fun j : ℕ => m + (j : ℤ)) := fun a b h => by
    dsimp only at h; omega
  have hinj2 : Function.Injective (fun r : ℕ => m + 2 * (r : ℤ) + 2) := fun a b h => by
    dsimp only at h; omega
  simp only [basePhiValue_eq_sum, Finset.sum_image (fun _ _ _ _ h => hinj1 h),
    Finset.sum_image (fun _ _ _ _ h => hinj2 h)]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h := pow_add_prev (m + 2 * (q : ℤ) + 1)
    rw [show m + 2 * (q : ℤ) + 1 - 1 = m + ((2 * q : ℕ) : ℤ) by push_cast; omega,
      show m + 2 * (q : ℤ) + 1 + 1 = m + 2 * (q : ℤ) + 2 by omega] at h
    have h1 : m + ((2 * q + 1 : ℕ) : ℤ) = m + 2 * (q : ℤ) + 1 := by push_cast; omega
    rw [h1]
    linarith

private theorem sum_run_odd (m : ℤ) (q : ℕ) :
    basePhiValue ((Finset.range (2 * q + 1)).image fun j : ℕ => m + (j : ℤ)) =
      φ ^ m + basePhiValue ((Finset.range q).image fun r : ℕ => m + 2 * (r : ℤ) + 3) := by
  have hinj1 : Function.Injective (fun j : ℕ => m + (j : ℤ)) := fun a b h => by
    dsimp only at h; omega
  have hinj2 : Function.Injective (fun r : ℕ => m + 2 * (r : ℤ) + 3) := fun a b h => by
    dsimp only at h; omega
  simp only [basePhiValue_eq_sum, Finset.sum_image (fun _ _ _ _ h => hinj1 h),
    Finset.sum_image (fun _ _ _ _ h => hinj2 h)]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) + 1 = (2 * q + 2) + 1 by omega, Finset.sum_range_succ,
      show 2 * q + 2 = (2 * q + 1) + 1 by omega, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    have h := pow_add_prev (m + 2 * (q : ℤ) + 2)
    rw [show m + 2 * (q : ℤ) + 2 - 1 = m + ((2 * q + 1 : ℕ) : ℤ) by push_cast; omega,
      show m + 2 * (q : ℤ) + 2 + 1 = m + 2 * (q : ℤ) + 3 by omega] at h
    have h1 : m + ((2 * q + 2 : ℕ) : ℤ) = m + 2 * (q : ℤ) + 2 := by push_cast; omega
    rw [h1]
    linarith

/-- Non-natural Knott expansions of `N` with respect to the lowest Bergman position `R`. -/
private def extraKnott (R : ℤ) (N : ℕ) : Set (Finset ℤ) :=
  {S | basePhiValue S = N ∧ R - 2 ∈ S ∧ R - 1 ∈ S ∧ R ∈ S ∧ ∀ i ∈ S, R - 2 ≤ i}

private theorem knott_eq_natural_union_extra {N : ℕ} (hN : 1 ≤ N) {T : Finset ℤ} {R : ℤ}
    (hT : IsBergmanExpansion T) (hTN : basePhiValue T = N)
    (hRT : R ∈ T) (hTmin : ∀ i ∈ T, R ≤ i) :
    knottExpansions N = naturalExpansions N ∪ extraKnott R N := by
  classical
  have hTminEq := min_eq_of_mem_of_le hRT hTmin
  ext S
  simp only [Set.mem_union]
  constructor
  · intro hS
    obtain ⟨hSval, hSknott⟩ := hS
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, basePhiValue_empty] at hSval
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      linarith
    let m := S.min' hSne
    have hm : m ∈ S := Finset.min'_mem S hSne
    have hmle : ∀ i ∈ S, m ≤ i := fun i hi => Finset.min'_le S i hi
    by_cases hmR : R ≤ m
    · left
      rw [mem_naturalExpansions_iff_of_bergman hT hTN]
      have hRS := min_mem_of_bergman hT hRT (hSval.trans hTN.symm)
        (fun i hi => hmR.trans (hmle i hi))
      have hmEq : m = R := le_antisymm (hmle R hRS) hmR
      exact ⟨⟨hSval, hSknott⟩,
        (min_eq_of_mem_of_le (hmEq ▸ hm) (hmEq ▸ hmle)).trans hTminEq.symm⟩
    · right
      have hmlt : m < R := not_le.mp hmR
      have hex : ∃ l : ℕ, m + (l : ℤ) ∉ S := by
        refine ⟨(S.max' hSne - m + 1).toNat, fun h => ?_⟩
        have hle := Finset.le_max' S _ h
        have hnn : 0 ≤ S.max' hSne - m + 1 := by
          have := Finset.min'_le S (S.max' hSne) (Finset.max'_mem S hSne)
          omega
        have hcast : ((S.max' hSne - m + 1).toNat : ℤ) = S.max' hSne - m + 1 :=
          Int.toNat_of_nonneg hnn
        omega
      let l := Nat.find hex
      have hl_not : m + (l : ℤ) ∉ S := Nat.find_spec hex
      have hl_mem : ∀ j : ℕ, j < l → m + (j : ℤ) ∈ S := by
        intro j hj
        by_contra hnot
        exact Nat.find_min hex hj hnot
      have hl_pos : 1 ≤ l := by
        by_contra h
        have hl0 : l = 0 := by omega
        rw [hl0, Nat.cast_zero, add_zero] at hl_not
        exact hl_not hm
      have hl_ne2 : l ≠ 2 := by
        intro hl2
        have h1 : m + 1 ∈ S := by simpa using hl_mem 1 (by omega)
        have h2 : m + 2 ∉ S := by simpa [hl2] using hl_not
        exact hSknott m hm hmle ⟨h1, h2⟩
      let I : Finset ℤ := (Finset.range l).image fun j : ℕ => m + (j : ℤ)
      let Shi : Finset ℤ := S.filter (fun i => m + (l : ℤ) < i)
      have hdisjIS : Disjoint I Shi := Finset.disjoint_left.mpr fun i hi hhi => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        rw [Finset.mem_range] at hj
        have := (Finset.mem_filter.mp hhi).2
        omega
      have hSunion : S = I ∪ Shi := by
        ext i
        simp only [Finset.mem_union, I, Shi, Finset.mem_image, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hi
          by_cases hlt : i < m + (l : ℤ)
          · left
            have hle := hmle i hi
            refine ⟨(i - m).toNat, ?_, ?_⟩
            · have hcast : ((i - m).toNat : ℤ) = i - m := Int.toNat_of_nonneg (by omega)
              omega
            · have hcast : ((i - m).toNat : ℤ) = i - m := Int.toNat_of_nonneg (by omega)
              omega
          · right
            have hne : i ≠ m + (l : ℤ) := fun h => hl_not (h ▸ hi)
            exact ⟨hi, by omega⟩
        · rintro (⟨j, hj, rfl⟩ | ⟨hi, _⟩)
          · exact hl_mem j hj
          · exact hi
      have hSsplit : basePhiValue S = basePhiValue I + basePhiValue Shi := by
        rw [hSunion, basePhiValue_eq_sum, Finset.sum_union hdisjIS, ← basePhiValue_eq_sum,
          ← basePhiValue_eq_sum]
      rcases Nat.even_or_odd l with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hq2 : 2 ≤ q := by omega
        have hl2q : l = 2 * q := by omega
        have hIval : basePhiValue I =
            φ ^ (m + 2) +
              basePhiValue ((Finset.Ico 1 q).image fun r : ℕ => m + 2 * (r : ℤ) + 2) := by
          have h1 : basePhiValue I =
              basePhiValue ((Finset.range q).image fun r : ℕ => m + 2 * (r : ℤ) + 2) := by
            dsimp only [I]
            rw [hl2q]
            exact sum_run_even m q
          rw [h1]
          have hsplitR : (Finset.range q).image (fun r : ℕ => m + 2 * (r : ℤ) + 2) =
              insert (m + 2) ((Finset.Ico 1 q).image fun r : ℕ => m + 2 * (r : ℤ) + 2) := by
            ext x
            simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
            constructor
            · rintro ⟨r, hr, rfl⟩
              by_cases hr0 : r = 0
              · left; subst hr0; omega
              · right; exact ⟨r, ⟨by omega, hr⟩, rfl⟩
            · rintro (rfl | ⟨r, ⟨_, hr⟩, rfl⟩)
              · exact ⟨0, by omega, by omega⟩
              · exact ⟨r, hr, rfl⟩
          rw [hsplitR, value_insert]
          simp only [Finset.mem_image, Finset.mem_Ico]
          rintro ⟨r, ⟨hr1, _⟩, hr2⟩
          omega
        let U := ((Finset.Ico 1 q).image fun r : ℕ => m + 2 * (r : ℤ) + 2) ∪ Shi
        have hdisjU :
            Disjoint ((Finset.Ico 1 q).image fun r : ℕ => m + 2 * (r : ℤ) + 2) Shi := by
          refine Finset.disjoint_left.mpr fun x hx hhi => ?_
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_Ico] at hr
          have := (Finset.mem_filter.mp hhi).2
          omega
        have hUabove : ∀ i ∈ U, m + 4 ≤ i := by
          intro i hi
          rcases Finset.mem_union.mp hi with hi | hi
          · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
            rw [Finset.mem_Ico] at hr; omega
          · have := (Finset.mem_filter.mp hi).2; omega
        obtain ⟨T', hT', hT'val, hT'above⟩ := exists_bergman_above (m + 4) U hUabove
        have hBT' : IsBergmanExpansion (insert (m + 2) T') :=
          bergman_insert_below hT' (fun i hi => by have := hT'above i hi; omega)
        have hm2not : m + 2 ∉ T' := fun h => by have := hT'above _ h; omega
        have hvalEq : basePhiValue (insert (m + 2) T') = basePhiValue T := by
          rw [value_insert hm2not, hT'val, basePhiValue_eq_sum U, Finset.sum_union hdisjU,
            ← basePhiValue_eq_sum, ← basePhiValue_eq_sum, ← add_assoc, ← hIval, ← hSsplit,
            hSval, hTN]
        have hTeq : insert (m + 2) T' = T := bergman_eq_of_value_eq hBT' hT hvalEq
        have hm2R : m + 2 = R := by
          have h1 : R ≤ m + 2 := hTmin (m + 2) (hTeq ▸ Finset.mem_insert_self _ _)
          have h2 : m + 2 ≤ R := by
            have hRmem : R ∈ insert (m + 2) T' := hTeq.symm ▸ hRT
            rcases Finset.mem_insert.mp hRmem with rfl | hR'
            · exact le_rfl
            · have := hT'above R hR'; omega
          omega
        refine ⟨hSval, ?_, ?_, ?_, fun i hi => by have := hmle i hi; omega⟩
        · simpa [show R - 2 = m by omega] using hm
        · simpa [show R - 1 = m + (1 : ℕ) by omega] using hl_mem 1 (by omega)
        · simpa [show R = m + (2 : ℕ) by omega] using hl_mem 2 (by omega)
      · exfalso
        have hIval : basePhiValue I =
            φ ^ m +
              basePhiValue ((Finset.range q).image fun r : ℕ => m + 2 * (r : ℤ) + 3) := by
          dsimp only [I]
          rw [hq]
          exact sum_run_odd m q
        let U := ((Finset.range q).image fun r : ℕ => m + 2 * (r : ℤ) + 3) ∪ Shi
        have hdisjU :
            Disjoint ((Finset.range q).image fun r : ℕ => m + 2 * (r : ℤ) + 3) Shi := by
          refine Finset.disjoint_left.mpr fun x hx hhi => ?_
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_range] at hr
          have := (Finset.mem_filter.mp hhi).2
          omega
        have hUabove : ∀ i ∈ U, m + 2 ≤ i := by
          intro i hi
          rcases Finset.mem_union.mp hi with hi | hi
          · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi; omega
          · have := (Finset.mem_filter.mp hi).2; omega
        obtain ⟨T', hT', hT'val, hT'above⟩ := exists_bergman_above (m + 2) U hUabove
        have hBT' : IsBergmanExpansion (insert m T') :=
          bergman_insert_below hT' hT'above
        have hmnot : m ∉ T' := fun h => by have := hT'above _ h; omega
        have hvalEq : basePhiValue (insert m T') = basePhiValue T := by
          rw [value_insert hmnot, hT'val, basePhiValue_eq_sum U, Finset.sum_union hdisjU,
            ← basePhiValue_eq_sum, ← basePhiValue_eq_sum, ← add_assoc, ← hIval, ← hSsplit,
            hSval, hTN]
        have hTeq : insert m T' = T := bergman_eq_of_value_eq hBT' hT hvalEq
        have := hTmin m (hTeq ▸ Finset.mem_insert_self _ _)
        omega
  · rintro (h | ⟨hval, hm2, hm1, hm0, hle⟩)
    · exact h.1
    · refine ⟨hval, fun m hm hmin hbad => ?_⟩
      have hmEq : m = R - 2 := le_antisymm (hmin (R - 2) hm2) (hle m hm)
      rw [hmEq, show R - 2 + 2 = R by omega] at hbad
      exact hbad.2 hm0

private theorem disjoint_natural_extra {N : ℕ} {T : Finset ℤ} {R : ℤ}
    (hT : IsBergmanExpansion T) (hTN : basePhiValue T = N)
    (hRT : R ∈ T) (hTmin : ∀ i ∈ T, R ≤ i) :
    Disjoint (naturalExpansions N) (extraKnott R N) := by
  rw [Set.disjoint_left]
  intro S hnat hextra
  rw [mem_naturalExpansions_iff_of_bergman hT hTN] at hnat
  have hTminEq := min_eq_of_mem_of_le hRT hTmin
  have hle := Finset.min_le_of_eq hextra.2.1 (hnat.2.trans hTminEq)
  omega

/-! ### Extra-Knott slice counting (mirrors `BasePhiRepresentations`) -/

private noncomputable def slice (R : ℤ) (n : ℕ) (x : ℝ) : Finset (Finset ℤ) :=
  ((Finset.Ico R (R + n)).powerset).filter (fun S => basePhiValue S = x)

private theorem mem_slice {R : ℤ} {n : ℕ} {x : ℝ} {S : Finset ℤ} :
    S ∈ slice R n x ↔ (∀ i ∈ S, R ≤ i ∧ i < R + n) ∧ basePhiValue S = x := by
  classical
  simp only [slice, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_Ico]

private theorem slice_card_succ (R : ℤ) (n : ℕ) (x : ℝ) :
    (slice R (n + 1) x).card =
      (slice R n x).card + (slice R n (x - φ ^ (R + n : ℤ))).card := by
  classical
  let k : ℤ := R + n
  have hnot {S : Finset ℤ} {y : ℝ} (hS : S ∈ slice R n y) : k ∉ S :=
    fun h => lt_irrefl _ ((mem_slice.mp hS).1 k h).2
  have hsplit : slice R (n + 1) x =
      slice R n x ∪ (slice R n (x - φ ^ k)).image (insert k) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨hS, hval⟩ := mem_slice.mp h
      by_cases hk : k ∈ S
      · have hv := value_insert (Finset.notMem_erase k S)
        rw [Finset.insert_erase hk, hval] at hv
        refine Or.inr ⟨S.erase k, mem_slice.mpr ⟨?_, by linarith⟩, Finset.insert_erase hk⟩
        intro i hi
        obtain ⟨hl, hu⟩ := hS i (Finset.mem_of_mem_erase hi)
        have hne := Finset.ne_of_mem_erase hi
        exact ⟨hl, by dsimp [k] at hne; omega⟩
      · refine Or.inl (mem_slice.mpr ⟨?_, hval⟩)
        intro i hi
        obtain ⟨hl, hu⟩ := hS i hi
        have hne : i ≠ k := fun he => hk (he ▸ hi)
        exact ⟨hl, by dsimp [k] at hne; omega⟩
    · rintro (h | ⟨T, hT, rfl⟩)
      · obtain ⟨hS, hval⟩ := mem_slice.mp h
        refine mem_slice.mpr ⟨fun i hi => ?_, hval⟩
        obtain ⟨hl, hu⟩ := hS i hi
        exact ⟨hl, by omega⟩
      · obtain ⟨hS, hval⟩ := mem_slice.mp hT
        refine mem_slice.mpr ⟨?_, by rw [value_insert (hnot hT), hval]; ring⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · dsimp [k]; omega
        · obtain ⟨hl, hu⟩ := hS i hi
          exact ⟨hl, by omega⟩
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injOn]
  · intro S hS T hT he
    simpa [Finset.erase_insert (hnot hS), Finset.erase_insert (hnot hT)] using
      congrArg (fun U : Finset ℤ => U.erase k) he
  · exact Finset.disjoint_left.mpr fun S hS h => by
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h
      exact hnot hS (Finset.mem_insert_self _ _)

private def positions (R : ℤ) : List Bool → Finset ℤ
  | [] => ∅
  | a :: w => if a then insert (R + w.length) (positions R w) else positions R w

private theorem positions_bounds (R : ℤ) (w : List Bool) :
    ∀ i ∈ positions R w, R ≤ i ∧ i < R + w.length := by
  induction w with
  | nil => simp [positions]
  | cons a w ih =>
    cases a <;> simp only [positions, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    · intro i hi
      obtain ⟨hl, hu⟩ := ih i hi
      exact ⟨hl, by omega⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · omega
      · obtain ⟨hl, hu⟩ := ih i hi
        exact ⟨hl, by omega⟩

private theorem top_notMem (R : ℤ) (w : List Bool) : R + w.length ∉ positions R w :=
  fun h => lt_irrefl _ (positions_bounds R w _ h).2

private def digit (a : Bool) : ℝ := if a then 1 else 0

private theorem value_cons (R : ℤ) (a : Bool) (w : List Bool) :
    basePhiValue (positions R (a :: w)) =
      basePhiValue (positions R w) + digit a * φ ^ (R + w.length : ℤ) := by
  cases a <;> simp [positions, digit, value_insert (top_notMem R w), add_comm]

private theorem positions_replicate_false (R : ℤ) (w : List Bool) (m : ℕ) :
    positions R (List.replicate m false ++ w) = positions R w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simpa only [List.replicate_succ, List.cons_append, positions, Bool.false_eq_true,
      ↓reduceIte] using ih

/-- Number of subsets `S'' ⊆ [R + 1, R + 1 + u.length)` with value
`basePhiValue (positions (R + 1) u) - φ ^ R + c * φ ^ (R + 1 + u.length)`. -/
private noncomputable def extraCount (R : ℤ) (u : List Bool) (c : ℝ) : ℕ :=
  (slice (R + 1) u.length
    (basePhiValue (positions (R + 1) u) - φ ^ R + c * φ ^ (R + 1 + u.length : ℤ))).card

private theorem extraCount_cons (R : ℤ) (u : List Bool) (a : Bool) (c : ℝ) :
    extraCount R (a :: u) c =
      extraCount R u (φ * c + digit a) + extraCount R u (φ * c + digit a - 1) := by
  simp only [extraCount, List.length_cons, value_cons, slice_card_succ]
  rw [show (R + 1 + (u.length + 1 : ℕ) : ℤ) = R + 1 + u.length + 1 by omega,
    zpow_add_one₀ Real.goldenRatio_ne_zero]
  congr 2 <;> ring_nf

private theorem extraCount_eq_zero_of_ge (R : ℤ) (u : List Bool)
    (hpos : φ ^ R ≤ basePhiValue (positions (R + 1) u)) {c : ℝ} (hc : φ ≤ c) :
    extraCount R u c = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨hb, hv⟩ := mem_slice.mp hS
  have hlu := value_lt_all S (R + 1 + u.length) (fun i hi => (hb i hi).2)
  rw [zpow_add_one₀ Real.goldenRatio_ne_zero, hv] at hlu
  have hmul := mul_le_mul_of_nonneg_right hc
    (zpow_pos Real.goldenRatio_pos (R + 1 + u.length : ℤ)).le
  linarith

private theorem extraCount_neg_one (R : ℤ) (u : List Bool)
    (hB : IsBergmanExpansion (positions (R + 1) u)) : extraCount R u (-1) = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  have hv := (mem_slice.mp hS).2
  have hlt := bergman_value_lt hB (fun i hi => (positions_bounds (R + 1) u i hi).2)
  have hφ : 0 < φ ^ R := zpow_pos Real.goldenRatio_pos R
  linarith [value_nonneg S]

private theorem extraCount_zero (R : ℤ) (u : List Bool)
    (hB : IsBergmanExpansion (positions (R + 1) u))
    (hpos : φ ^ R ≤ basePhiValue (positions (R + 1) u)) :
    extraCount R (false :: u) 0 = extraCount R u 0 ∧
      extraCount R (false :: u) 1 = extraCount R u (φ - 1) ∧
      extraCount R (false :: u) (φ - 1) = extraCount R u 1 + extraCount R u 0 := by
  have hφ : φ * (φ - 1) = 1 := by nlinarith only [Real.goldenRatio_sq]
  simp [extraCount_cons, digit, hφ, extraCount_neg_one R u hB,
    extraCount_eq_zero_of_ge R u hpos le_rfl]

private theorem extraCount_one (R : ℤ) (u : List Bool)
    (hpos : φ ^ R ≤ basePhiValue (positions (R + 1) u)) :
    extraCount R (true :: u) 0 = extraCount R u 0 + extraCount R u 1 ∧
      extraCount R (true :: u) 1 = 0 ∧
      extraCount R (true :: u) (φ - 1) = extraCount R u 1 := by
  have hφ : φ * (φ - 1) = 1 := by nlinarith only [Real.goldenRatio_sq]
  have h₁ : φ ≤ φ + 1 := by linarith
  rw [extraCount_cons, extraCount_cons, extraCount_cons]
  simp only [digit, ↓reduceIte, mul_zero, zero_add, sub_self, mul_one, hφ, add_sub_cancel_right]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, extraCount_eq_zero_of_ge R u hpos h₁,
    extraCount_eq_zero_of_ge R u hpos le_rfl,
    extraCount_eq_zero_of_ge R u hpos Real.goldenRatio_lt_two.le]
  simp [add_comm]

private theorem extraCount_even_zeros (R : ℤ) (u : List Bool)
    (hB : IsBergmanExpansion (positions (R + 1) u))
    (hpos : φ ^ R ≤ basePhiValue (positions (R + 1) u)) (m : ℕ) :
    extraCount R (List.replicate (2 * m) false ++ u) 0 = extraCount R u 0 ∧
      extraCount R (List.replicate (2 * m) false ++ u) 1 =
        extraCount R u 1 + m * extraCount R u 0 ∧
      extraCount R (List.replicate (2 * m) false ++ u) (φ - 1) =
        extraCount R u (φ - 1) + m * extraCount R u 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let v := List.replicate (2 * m) false ++ u
    have hv : IsBergmanExpansion (positions (R + 1) v) := by
      simpa only [v, positions_replicate_false] using hB
    have hvpos : φ ^ R ≤ basePhiValue (positions (R + 1) v) := by
      simpa only [v, positions_replicate_false] using hpos
    obtain ⟨z₀, z₁, z₂⟩ := extraCount_zero R v hv hvpos
    obtain ⟨zz₀, zz₁, zz₂⟩ := extraCount_zero R (false :: v)
      (by simpa only [positions, Bool.false_eq_true, ↓reduceIte] using hv)
      (by simpa only [positions, Bool.false_eq_true, ↓reduceIte] using hvpos)
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.replicate_succ,
      List.replicate_succ, List.cons_append, List.cons_append]
    change extraCount R (false :: false :: v) 0 = _ ∧
      extraCount R (false :: false :: v) 1 = _ ∧
      extraCount R (false :: false :: v) (φ - 1) = _
    rw [zz₀, z₀, zz₁, z₂, zz₂, z₁, z₀, ih.1, ih.2.1, ih.2.2, Nat.succ_mul]
    omega

private theorem extraCount_prepend_gap (R : ℤ) (u : List Bool) (m : ℕ)
    (hB : IsBergmanExpansion (positions (R + 1) u))
    (hpos : φ ^ R ≤ basePhiValue (positions (R + 1) u))
    (h₁ : extraCount R u 1 = 0) :
    let v := List.replicate m false ++ u
    extraCount R (true :: v) 0 = extraCount R u 0 + extraCount R (true :: v) (φ - 1) ∧
      (Even m → extraCount R (true :: v) 0 = (m / 2 + 1) * extraCount R u 0) ∧
      (Odd m → extraCount R (true :: v) 0 =
        (m / 2 + 1) * extraCount R u 0 + extraCount R u (φ - 1)) := by
  dsimp only
  let w := List.replicate (2 * (m / 2)) false ++ u
  have hw : IsBergmanExpansion (positions (R + 1) w) := by
    simpa only [w, positions_replicate_false] using hB
  have hwpos : φ ^ R ≤ basePhiValue (positions (R + 1) w) := by
    simpa only [w, positions_replicate_false] using hpos
  obtain ⟨e₀, e₁, e₂⟩ := extraCount_even_zeros R u hB hpos (m / 2)
  change extraCount R w 0 = _ at e₀
  change extraCount R w 1 = _ at e₁
  change extraCount R w (φ - 1) = _ at e₂
  have hz : extraCount R (List.replicate m false ++ u) 0 = extraCount R u 0 := by
    rcases Nat.even_or_odd m with he | ho
    · rw [show m = 2 * (m / 2) by obtain ⟨a, ha⟩ := he; omega]
      exact e₀
    · rw [show m = 2 * (m / 2) + 1 by obtain ⟨a, ha⟩ := ho; omega,
        List.replicate_succ, List.cons_append]
      exact (extraCount_zero R w hw hwpos).1.trans e₀
  have hvpos : φ ^ R ≤ basePhiValue (positions (R + 1) (List.replicate m false ++ u)) := by
    simpa only [positions_replicate_false] using hpos
  obtain ⟨o₀, _, o₂⟩ := extraCount_one R (List.replicate m false ++ u) hvpos
  refine ⟨by rw [o₀, o₂, hz], ?_, ?_⟩
  · intro he
    have hm : m = 2 * (m / 2) := by obtain ⟨a, ha⟩ := he; omega
    rw [o₀, hz]
    nth_rw 1 [hm]
    change extraCount R u 0 + extraCount R w 1 = _
    rw [e₁, h₁, zero_add, Nat.succ_mul, add_comm]
  · intro ho
    have hm : m = 2 * (m / 2) + 1 := by obtain ⟨a, ha⟩ := ho; omega
    rw [o₀, hz]
    nth_rw 1 [hm]
    rw [List.replicate_succ, List.cons_append]
    change extraCount R u 0 + extraCount R (false :: w) 1 = _
    rw [(extraCount_zero R w hw hwpos).2.1, e₂, Nat.succ_mul]
    ac_rfl

/-! ### Base case `k = 1` for `extraCount` -/

private theorem sum_Ico_goldenRatio (R : ℤ) (m : ℕ) :
    ∑ i ∈ Finset.Ico (R + 1) (R + 1 + m), φ ^ i =
      φ ^ (R + 2 + m : ℤ) - φ ^ (R + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmem : R + 1 + (m : ℤ) ∉ Finset.Ico (R + 1) (R + 1 + (m : ℤ)) := by simp
    have hico : Finset.Ico (R + 1) (R + 1 + ((m + 1 : ℕ) : ℤ)) =
        insert (R + 1 + (m : ℤ)) (Finset.Ico (R + 1) (R + 1 + (m : ℤ))) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hico, Finset.sum_insert hmem, ih]
    have h := pow_add_prev (R + 2 + (m : ℤ))
    rw [show R + 2 + (m : ℤ) - 1 = R + 1 + (m : ℤ) by omega,
      show R + 2 + (m : ℤ) + 1 = R + 2 + ((m + 1 : ℕ) : ℤ) by push_cast; omega] at h
    linarith

private theorem slice_gap_base (R : ℤ) (m : ℕ) :
    (slice (R + 1) m (φ ^ (R + 1 + m : ℤ) - φ ^ R)).card = if Odd m then 1 else 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      simp only [Nat.not_odd_zero, ↓reduceIte, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hb, hv⟩ := mem_slice.mp hS
      have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
        have := hb i hi; omega
      rw [hSe, basePhiValue_empty] at hv
      have hlt : φ ^ R < φ ^ (R + 1 + (0 : ℕ) : ℤ) :=
        (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
      linarith
    | 1 =>
      simp only [Nat.odd_iff, Nat.one_mod, ↓reduceIte]
      have heq : slice (R + 1) 1 (φ ^ (R + 1 + (1 : ℕ) : ℤ) - φ ^ R) = {{R + 1}} := by
        ext S
        rw [mem_slice, Finset.mem_singleton]
        constructor
        · rintro ⟨hb, hv⟩
          have hsub : S ⊆ {R + 1} := fun i hi => by
            rw [Finset.mem_singleton]
            have := hb i hi; omega
          rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
          · exfalso
            rw [basePhiValue_empty] at hv
            have hlt : φ ^ R < φ ^ (R + 1 + (1 : ℕ) : ℤ) :=
              (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
            linarith
          · rfl
        · rintro rfl
          refine ⟨fun i hi => by rw [Finset.mem_singleton] at hi; omega, ?_⟩
          rw [basePhiValue_eq_sum, Finset.sum_singleton]
          have h := pow_add_prev (R + 1)
          rw [show R + 1 - 1 = R by omega, show R + 1 + 1 = R + 1 + (1 : ℕ) by omega] at h
          linarith
      rw [heq, Finset.card_singleton]
    | m + 2 =>
      have hcard := slice_card_succ (R + 1) (m + 1) (φ ^ (R + 1 + (m + 2 : ℕ) : ℤ) - φ ^ R)
      have hfirst :
          (slice (R + 1) (m + 1) (φ ^ (R + 1 + (m + 2 : ℕ) : ℤ) - φ ^ R)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro S hS
        obtain ⟨hb, hv⟩ := mem_slice.mp hS
        have hsub : S ⊆ Finset.Ico (R + 1) (R + 1 + (m + 1 : ℕ)) := fun i hi =>
          Finset.mem_Ico.mpr (hb i hi)
        have hle :
            basePhiValue S ≤ ∑ i ∈ Finset.Ico (R + 1) (R + 1 + (m + 1 : ℕ)), φ ^ i := by
          rw [basePhiValue_eq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            (zpow_pos Real.goldenRatio_pos _).le
        rw [sum_Ico_goldenRatio R (m + 1), hv] at hle
        have hpow : R + 2 + ((m + 1 : ℕ) : ℤ) = R + 1 + ((m + 2 : ℕ) : ℤ) := by
          push_cast; omega
        rw [hpow] at hle
        have hlt : φ ^ R < φ ^ (R + 2) :=
          (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
        linarith
      have hsub : φ ^ (R + 1 + (m + 2 : ℕ) : ℤ) - φ ^ R - φ ^ (R + 1 + (m + 1 : ℕ) : ℤ) =
          φ ^ (R + 1 + (m : ℕ) : ℤ) - φ ^ R := by
        have h := pow_add_prev (R + 1 + (m + 1 : ℕ) : ℤ)
        rw [show (R + 1 + (m + 1 : ℕ) : ℤ) - 1 = R + 1 + (m : ℕ) by push_cast; omega,
          show (R + 1 + (m + 1 : ℕ) : ℤ) + 1 = R + 1 + (m + 2 : ℕ) by push_cast; omega] at h
        linarith
      have hcard2 := slice_card_succ (R + 1) m (φ ^ (R + 1 + (m : ℕ) : ℤ) - φ ^ R)
      have hsecond : (slice (R + 1) m
          (φ ^ (R + 1 + (m : ℕ) : ℤ) - φ ^ R - φ ^ (R + 1 + (m : ℕ) : ℤ))).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro S hS
        have hv := (mem_slice.mp hS).2
        have hφ : 0 < φ ^ R := zpow_pos Real.goldenRatio_pos R
        linarith [value_nonneg S]
      rw [hcard, hfirst, zero_add, hsub, hcard2, hsecond, add_zero, ih m (by omega)]
      simp [Nat.odd_iff]

private theorem extraCount_base (R : ℤ) (m : ℕ) :
    let u := true :: List.replicate m false
    extraCount R u 0 = (if Odd m then 1 else 0) ∧
      extraCount R u 1 = 0 ∧
      extraCount R u (φ - 1) = (if Odd m then 1 else 0) := by
  dsimp only
  have hpos : positions (R + 1) (true :: List.replicate m false) = {R + 1 + m} := by
    have hrep : positions (R + 1) (List.replicate m false) = ∅ := by
      simpa [positions] using positions_replicate_false (R + 1) [] m
    simp [positions, hrep]
  have hval : basePhiValue (positions (R + 1) (true :: List.replicate m false)) =
      φ ^ (R + 1 + m : ℤ) := by
    rw [hpos, basePhiValue_eq_sum, Finset.sum_singleton]
  have hlen : (true :: List.replicate m false).length = m + 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · unfold extraCount
    rw [hlen, hval, zero_mul, add_zero, slice_card_succ]
    have hhi : (slice (R + 1) m
        (φ ^ (R + 1 + m : ℤ) - φ ^ R - φ ^ (R + 1 + (m : ℕ) : ℤ))).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      have hv := (mem_slice.mp hS).2
      have hφ : 0 < φ ^ R := zpow_pos Real.goldenRatio_pos R
      linarith [value_nonneg S]
    rw [hhi, add_zero]
    exact slice_gap_base R m
  · unfold extraCount
    rw [hlen, hval, one_mul]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hb, hv⟩ := mem_slice.mp hS
    have hsub : S ⊆ Finset.Ico (R + 1) (R + 1 + (m + 1 : ℕ)) := fun i hi =>
      Finset.mem_Ico.mpr (hb i hi)
    have hle : basePhiValue S ≤ ∑ i ∈ Finset.Ico (R + 1) (R + 1 + (m + 1 : ℕ)), φ ^ i := by
      rw [basePhiValue_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        (zpow_pos Real.goldenRatio_pos _).le
    rw [sum_Ico_goldenRatio R (m + 1), hv] at hle
    have h1 := pow_add_prev (R + 1 + (m + 1 : ℕ) : ℤ)
    rw [show (R + 1 + (m + 1 : ℕ) : ℤ) - 1 = R + 1 + (m : ℕ) by push_cast; omega,
      show (R + 1 + (m + 1 : ℕ) : ℤ) + 1 = R + 2 + (m + 1 : ℕ) by push_cast; omega] at h1
    have hlt : φ ^ R < φ ^ (R + 2) :=
      (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
    linarith
  · unfold extraCount
    rw [hlen, hval]
    have hmul : (φ - 1) * φ ^ (R + 1 + (m + 1 : ℕ) : ℤ) = φ ^ (R + 1 + (m : ℕ) : ℤ) := by
      have hφ : (φ - 1) * φ = 1 := by nlinarith only [Real.goldenRatio_sq]
      rw [show (R + 1 + (m + 1 : ℕ) : ℤ) = (R + 1 + (m : ℕ) : ℤ) + 1 by push_cast; omega,
        zpow_add_one₀ Real.goldenRatio_ne_zero]
      linear_combination (φ ^ (R + 1 + (m : ℕ) : ℤ)) * hφ
    rw [hmul, slice_card_succ]
    have hlo : (slice (R + 1) m
        (φ ^ (R + 1 + (m : ℕ) : ℤ) - φ ^ R + φ ^ (R + 1 + (m : ℕ) : ℤ))).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hb, hv⟩ := mem_slice.mp hS
      have hsub : S ⊆ Finset.Ico (R + 1) (R + 1 + (m : ℕ)) := fun i hi =>
        Finset.mem_Ico.mpr (hb i hi)
      have hle : basePhiValue S ≤ ∑ i ∈ Finset.Ico (R + 1) (R + 1 + (m : ℕ)), φ ^ i := by
        rw [basePhiValue_eq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          (zpow_pos Real.goldenRatio_pos _).le
      rw [sum_Ico_goldenRatio R m, hv] at hle
      have h1 := pow_add_prev (R + 1 + (m : ℕ) : ℤ)
      rw [show (R + 1 + (m : ℕ) : ℤ) + 1 = R + 2 + (m : ℕ) by omega] at h1
      have hlt1 : φ ^ (R + 1 + (m : ℕ) - 1 : ℤ) ≤ φ ^ (R + 1 + (m : ℕ) : ℤ) :=
        zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)
      have hlt2 : φ ^ R < φ ^ (R + 2) :=
        (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
      linarith
    rw [hlo, zero_add, add_sub_cancel_right]
    exact slice_gap_base R m

private theorem extraKnott_ncard_eq_extraCount (R : ℤ) (u : List Bool) (N : ℕ)
    (hB : IsBergmanExpansion (positions (R + 1) u))
    (hv : φ ^ R + basePhiValue (positions (R + 1) u) = N) :
    (extraKnott R N).ncard = extraCount R u 0 := by
  classical
  let f : Finset ℤ → Finset ℤ := fun S => insert (R - 2) (insert (R - 1) (insert R S))
  have himg : extraKnott R N = (f '' (slice (R + 1) u.length
      (basePhiValue (positions (R + 1) u) - φ ^ R) : Set (Finset ℤ))) := by
    ext S
    simp only [Set.mem_image, Finset.mem_coe, mem_slice]
    constructor
    · rintro ⟨hSval, hm2, hm1, hm0, hle⟩
      let S'' := ((S.erase (R - 2)).erase (R - 1)).erase R
      refine ⟨S'', ⟨fun i hi => ?_, ?_⟩, ?_⟩
      · simp only [S'', Finset.mem_erase] at hi
        obtain ⟨hi0, hi1, hi2, hiS⟩ := hi
        have hlo : R + 1 ≤ i := by have := hle i hiS; omega
        have hhi : i < R + 1 + u.length := by
          have hpow := value_pow_le_of_mem (S := S'')
            (by simp only [S'', Finset.mem_erase]; exact ⟨hi0, hi1, hi2, hiS⟩)
          have hS''val : basePhiValue S'' = basePhiValue (positions (R + 1) u) - φ ^ R := by
            have h1 := value_insert (Finset.notMem_erase (R - 2) S)
            rw [Finset.insert_erase hm2] at h1
            have hm1' : R - 1 ∈ S.erase (R - 2) := Finset.mem_erase.mpr ⟨by omega, hm1⟩
            have h2 := value_insert (Finset.notMem_erase (R - 1) (S.erase (R - 2)))
            rw [Finset.insert_erase hm1'] at h2
            have hm0' : R ∈ (S.erase (R - 2)).erase (R - 1) :=
              Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hm0⟩⟩
            have h3 := value_insert (Finset.notMem_erase R ((S.erase (R - 2)).erase (R - 1)))
            rw [Finset.insert_erase hm0'] at h3
            have hcarry := pow_add_prev (R - 1)
            rw [show R - 1 - 1 = R - 2 by omega, sub_add_cancel] at hcarry
            linarith
          have hlt := bergman_value_lt hB (fun j hj => (positions_bounds (R + 1) u j hj).2)
          have hφ : 0 < φ ^ R := zpow_pos Real.goldenRatio_pos R
          exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mp (by linarith)
        exact ⟨hlo, hhi⟩
      · have h1 := value_insert (Finset.notMem_erase (R - 2) S)
        rw [Finset.insert_erase hm2] at h1
        have hm1' : R - 1 ∈ S.erase (R - 2) := Finset.mem_erase.mpr ⟨by omega, hm1⟩
        have h2 := value_insert (Finset.notMem_erase (R - 1) (S.erase (R - 2)))
        rw [Finset.insert_erase hm1'] at h2
        have hm0' : R ∈ (S.erase (R - 2)).erase (R - 1) :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hm0⟩⟩
        have h3 := value_insert (Finset.notMem_erase R ((S.erase (R - 2)).erase (R - 1)))
        rw [Finset.insert_erase hm0'] at h3
        have hcarry := pow_add_prev (R - 1)
        rw [show R - 1 - 1 = R - 2 by omega, sub_add_cancel] at hcarry
        linarith
      · ext i
        simp only [f, S'', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | rfl | ⟨_, _, _, hi⟩)
          · exact hm2
          · exact hm1
          · exact hm0
          · exact hi
        · intro hi
          by_cases h2 : i = R - 2
          · left; exact h2
          · by_cases h1 : i = R - 1
            · right; left; exact h1
            · by_cases h0 : i = R
              · right; right; left; exact h0
              · right; right; right; exact ⟨h0, h1, h2, hi⟩
    · rintro ⟨S'', ⟨hb, hS''val⟩, rfl⟩
      have h0 : R ∉ S'' := fun h => by have := (hb R h).1; omega
      have h1 : R - 1 ∉ insert R S'' := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨by omega, fun h => by have := (hb _ h).1; omega⟩
      have h2 : R - 2 ∉ insert (R - 1) (insert R S'') := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨by omega, by omega, fun h => by have := (hb _ h).1; omega⟩
      have hcarry := pow_add_prev (R - 1)
      rw [show R - 1 - 1 = R - 2 by omega, sub_add_cancel] at hcarry
      refine ⟨?_, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ?_⟩
      · simp only [f, value_insert h2, value_insert h1, value_insert h0]
        linarith
      · intro i hi
        simp only [f, Finset.mem_insert] at hi
        rcases hi with rfl | rfl | rfl | hi
        · omega
        · omega
        · omega
        · have := (hb i hi).1; omega
  have hinj : Set.InjOn f (slice (R + 1) u.length
      (basePhiValue (positions (R + 1) u) - φ ^ R) : Set (Finset ℤ)) := by
    intro A hA B hB hAB
    have hA' := (mem_slice.mp (Finset.mem_coe.mp hA)).1
    have hB' := (mem_slice.mp (Finset.mem_coe.mp hB)).1
    ext i
    have hi := Finset.ext_iff.mp hAB i
    simp only [f, Finset.mem_insert] at hi
    constructor
    · intro h
      have hge := (hA' i h).1
      rcases hi.mp (Or.inr (Or.inr (Or.inr h))) with rfl | rfl | rfl | h'
      · omega
      · omega
      · omega
      · exact h'
    · intro h
      have hge := (hB' i h).1
      rcases hi.mpr (Or.inr (Or.inr (Or.inr h))) with rfl | rfl | rfl | h'
      · omega
      · omega
      · omega
      · exact h'
  rw [himg, ← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj,
    extraCount, zero_mul, add_zero]

/-! ### Lucas intervals partition `ℕ ≥ 2` -/

private theorem lucas_pos : ∀ k : ℕ, 1 ≤ lucasNumber k
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have hrec := cb_lucas_add_two k
    have h1 := lucas_pos k
    omega

private theorem lucas_intervals_cover (N : ℕ) (hN : 2 ≤ N) :
    (∃ n : ℕ, N ∈ Set.Icc (lucasNumber (2 * n)) (lucasNumber (2 * n + 1))) ∨
      (∃ n : ℕ, N ∈ Set.Icc (lucasNumber (2 * n + 1) + 1) (lucasNumber (2 * n + 2) - 1)) := by
  have hgrow : ∀ k : ℕ, k + 1 ≤ lucasNumber (2 * k + 1) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, cb_lucas_add_two]
      have hpos := lucas_pos (2 * k + 1 + 1)
      omega
  have hex : ∃ n : ℕ, N ≤ lucasNumber (2 * n + 1) := ⟨N, by have := hgrow N; omega⟩
  let n := Nat.find hex
  have hn : N ≤ lucasNumber (2 * n + 1) := Nat.find_spec hex
  have hn_pos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    rw [hn0] at hn
    have : lucasNumber (2 * 0 + 1) = 1 := rfl
    omega
  have hprev : lucasNumber (2 * (n - 1) + 1) < N := by
    have h := Nat.find_min hex (show n - 1 < n by omega)
    omega
  by_cases hle : lucasNumber (2 * n) ≤ N
  · exact Or.inl ⟨n, hle, hn⟩
  · refine Or.inr ⟨n - 1, ?_, ?_⟩
    · omega
    · rw [show 2 * (n - 1) + 2 = 2 * n by omega]
      omega

private theorem lucas_intervals_disjoint (N : ℕ) :
    ¬ ((∃ n : ℕ, N ∈ Set.Icc (lucasNumber (2 * n)) (lucasNumber (2 * n + 1))) ∧
       (∃ m : ℕ,
         N ∈ Set.Icc (lucasNumber (2 * m + 1) + 1) (lucasNumber (2 * m + 2) - 1))) := by
  rintro ⟨⟨n, hlo1, hhi1⟩, ⟨m, hlo2, hhi2⟩⟩
  have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → lucasNumber a ≤ lucasNumber b := by
    intro a b ha hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact le_rfl
      · have hle := ih (by omega)
        cases b with
        | zero => omega
        | succ c =>
          rw [show c + 1 + 1 = c + 2 by omega, cb_lucas_add_two]
          omega
  have hn1 : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    rw [hn0] at hlo1 hhi1
    have h0 : lucasNumber (2 * 0) = 2 := rfl
    have h1 : lucasNumber (2 * 0 + 1) = 1 := rfl
    omega
  by_cases hnm : n ≤ m
  · have hstep := hmono (2 * n + 1) (2 * m + 1) (by omega) (by omega)
    omega
  · have hstep := hmono (2 * m + 2) (2 * n) (by omega) (by omega)
    have hpos := lucas_pos (2 * m + 2)
    omega

/-- Auxiliary natural-expansion recursion sequence for Theorem 2.3. -/
private noncomputable def natRec (s : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => if Even (s 1) then s 1 / 2 + 1 else (s 1 + 1) / 2
  | k + 2 =>
    if Even (s (k + 2)) then (s (k + 2) / 2 + 1) * natRec s (k + 1)
    else ((s (k + 2) + 1) / 2 + 1) * natRec s (k + 1) - natRec s k

end BasePhiRepresentationsComplete

open BasePhiRepresentationsComplete

/-- **Recursion for the number of Knott expansions.** Let $\varphi$ be the golden ratio, let
$N \ge 2$ and $n$ be natural numbers, and let $p_0, \dots, p_n$ be integers with
$p_{k+1} \ge p_k + 2$ for all $k < n$ and $\sum_{k=0}^{n} \varphi^{p_k} = N$. Thus $N$ has the
base phi expansion $10^{s_n} \cdots 10^{s_1} 1$ with digits $1$ at positions $p_0 < \dots < p_n$,
where $s_k = p_k - p_{k-1} - 1$ for $1 \le k \le n$. Let $r_0, r_1, \dots$ be integers with
$r_0 = 1$; if $n \ge 1$, let $r_1 = s_1/2 + 1$ when $s_1$ is even and $r_1 = (s_1 + 1)/2 + 1$
when $s_1$ is odd; and for $2 \le k \le n$, let $r_k = (s_k/2 + 1)\, r_{k-1}$ when $s_k$ is even
and $r_k = ((s_k + 1)/2 + 1)\, r_{k-1} - r_{k-2}$ when $s_k$ is odd. Then the number of Knott
expansions of $N$ is $r_n$.

Source: Michel Dekking and Ad van Loon, *Counting Base Phi Representations*,
Fibonacci Quarterly 62 (2024), Article 62-2/dekking11102023, Theorem 2.3
(`fq-2024-dekking11102023-thm-2.3`). -/
public theorem knottExpansionCount_eq_of_recursion (N : ℕ) (hN : 2 ≤ N) (n : ℕ)
    (p : ℕ → ℤ) (hgap : ∀ k < n, p k + 2 ≤ p (k + 1))
    (hval : basePhiValue ((Finset.range (n + 1)).image p) = N)
    (s : ℕ → ℤ) (hs : ∀ k, 1 ≤ k → k ≤ n → s k = p k - p (k - 1) - 1)
    (r : ℕ → ℤ) (hr0 : r 0 = 1)
    (hr1 : 1 ≤ n → (Even (s 1) → 2 * r 1 = s 1 + 2) ∧ (Odd (s 1) → 2 * r 1 = s 1 + 3))
    (hr : ∀ k, 2 ≤ k → k ≤ n →
      (Even (s k) → 2 * r k = (s k + 2) * r (k - 1)) ∧
      (Odd (s k) → 2 * r k = (s k + 3) * r (k - 1) - 2 * r (k - 2))) :
    (knottExpansionCount N : ℤ) = r n := by
  classical
  -- First, `n ≥ 1` because `N ≥ 2` cannot be a single power of `φ`.
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.zero_add, Finset.range_one, Finset.image_singleton, basePhiValue_eq_sum,
      Finset.sum_singleton] at hval
    have hconj := BasePhiConjugate.conj_sum_eq (S := {p 0}) (k := N)
      (by simpa [basePhiValue_eq_sum] using hval)
    rw [Finset.sum_singleton] at hconj
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rcases lt_trichotomy (p 0) 0 with hlt | heq | hgt
    · have : φ ^ (p 0) < φ ^ (0 : ℤ) :=
        (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr hlt
      rw [zpow_zero] at this
      linarith
    · rw [heq, zpow_zero] at hval
      linarith
    · have hcast : ((p 0).toNat : ℤ) = p 0 := Int.toNat_of_nonneg (by omega)
      have h1 : |ψ ^ (p 0)| = |ψ| ^ (p 0).toNat := by
        conv_lhs => rw [← hcast]
        rw [zpow_natCast, abs_pow]
      have h2 : |ψ| < 1 := by
        rw [abs_of_neg Real.goldenConj_neg]
        linarith [Real.neg_one_lt_goldenConj]
      have h3 : |ψ| ^ (p 0).toNat < 1 := pow_lt_one₀ (abs_nonneg _) h2 (by omega)
      rw [hconj, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ))] at h1
      linarith
  -- Monotonicity of `p`.
  have hp_mono : ∀ a b : ℕ, a < b → b ≤ n → p a + 2 ≤ p b := by
    intro a b hab hbn
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b
      · subst heq; exact hgap a (by omega)
      · have h1 := ih (by omega) (by omega)
        have h2 := hgap b (by omega)
        omega
  let T : Finset ℤ := (Finset.range (n + 1)).image p
  let R : ℤ := p 0
  have hTBerg : IsBergmanExpansion T := by
    intro i hi hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hb, hbp⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range] at ha hb
    rcases lt_trichotomy a b with h | rfl | h
    · have := hp_mono a b h (by omega); omega
    · omega
    · have := hp_mono b a h (by omega); omega
  have hRT : R ∈ T := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hTmin : ∀ i ∈ T, R ≤ i := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at ha
    by_cases ha0 : a = 0
    · subst ha0; exact le_rfl
    · have := hp_mono 0 a (by omega) (by omega); omega
  -- Use the natural-expansion recursion sequence `natRec s` and the difference `d = r - natRec s`.
  let rn := natRec s
  have hrn1 :
      1 ≤ n → (Even (s 1) → 2 * rn 1 = s 1 + 2) ∧ (Odd (s 1) → 2 * rn 1 = s 1 + 1) := by
    intro _
    refine ⟨fun he => ?_, fun ho => ?_⟩
    · simp only [rn, natRec, he, ↓reduceIte]
      obtain ⟨a, ha⟩ := he; omega
    · have hne : ¬ Even (s 1) := Int.not_even_iff_odd.mpr ho
      simp only [rn, natRec, hne, ↓reduceIte]
      obtain ⟨a, ha⟩ := ho; omega
  have hrn : ∀ k, 2 ≤ k → k ≤ n →
      (Even (s k) → 2 * rn k = (s k + 2) * rn (k - 1)) ∧
      (Odd (s k) → 2 * rn k = (s k + 3) * rn (k - 1) - 2 * rn (k - 2)) := by
    intro k hk2 _
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
    refine ⟨fun he => ?_, fun ho => ?_⟩
    · simp only [rn, natRec, he, ↓reduceIte]
      obtain ⟨a, ha⟩ := he
      have hdiv : s (m + 2) / 2 = a := by omega
      rw [hdiv, ha]; ring
    · have hne : ¬ Even (s (m + 2)) := Int.not_even_iff_odd.mpr ho
      simp only [rn, natRec, hne, ↓reduceIte]
      obtain ⟨a, ha⟩ := ho
      have hdiv : (s (m + 2) + 1) / 2 = a + 1 := by omega
      rw [hdiv, ha]; ring
  have hnat : (naturalExpansionCount N : ℤ) = rn n :=
    naturalExpansionCount_eq_of_recursion N n p hgap hval s hs rn rfl hrn1 hrn
  -- Difference sequence `d k = r k - rn k`.
  let d : ℕ → ℤ := fun k => r k - rn k
  have hd0 : d 0 = 0 := by simp [d, hr0, rn, natRec]
  have hd1 : (Even (s 1) → d 1 = 0) ∧ (Odd (s 1) → d 1 = 1) := by
    obtain ⟨he1, ho1⟩ := hr1 hn
    obtain ⟨he2, ho2⟩ := hrn1 hn
    exact ⟨fun he => by dsimp [d]; linarith [he1 he, he2 he],
      fun ho => by dsimp [d]; linarith [ho1 ho, ho2 ho]⟩
  have hd_rec : ∀ k, 2 ≤ k → k ≤ n →
      (Even (s k) → 2 * d k = (s k + 2) * d (k - 1)) ∧
      (Odd (s k) → 2 * d k = (s k + 3) * d (k - 1) - 2 * d (k - 2)) := by
    intro k hk2 hkn
    obtain ⟨he1, ho1⟩ := hr k hk2 hkn
    obtain ⟨he2, ho2⟩ := hrn k hk2 hkn
    exact ⟨fun he => by dsimp [d]; linarith [he1 he, he2 he],
      fun ho => by dsimp [d]; linarith [ho1 ho, ho2 ho]⟩
  -- Build the upper word `u` on `[R + 1, ...)` inductively from `k = 1` to `n`.
  have hprefix (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : ∃ u : List Bool,
      R + 1 + u.length = p k + 1 ∧
      positions (R + 1) u = ((Finset.range (k + 1)).image p).erase R ∧
      IsBergmanExpansion (positions (R + 1) u) ∧
      φ ^ R ≤ basePhiValue (positions (R + 1) u) ∧
      extraCount R u 1 = 0 ∧
      (extraCount R u 0 : ℤ) = d k ∧
      (extraCount R u (φ - 1) : ℤ) + d (k - 1) = d k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hs1 : s 1 = p 1 - p 0 - 1 := by simpa using hs 1 le_rfl hkn
        have hgap0 : p 0 + 2 ≤ p 1 := by simpa using hgap 0 (by omega)
        let m := (s 1).toNat
        have hm : (m : ℤ) = s 1 := Int.toNat_of_nonneg (by omega)
        let u := true :: List.replicate m false
        have hrep : positions (R + 1) (List.replicate m false) = ∅ := by
          simpa [positions] using positions_replicate_false (R + 1) [] m
        have hupos : positions (R + 1) u = {p 1} := by
          simp only [u, positions, ↓reduceIte, List.length_replicate, hrep]
          have : R + 1 + (m : ℤ) = p 1 := by dsimp [R]; omega
          rw [this]
          rfl
        have herase : ((Finset.range 2).image p).erase R = {p 1} := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, a, ha, rfl⟩
            have ha1 : a = 1 := by
              by_contra h
              have : a = 0 := by omega
              subst this; exact hne rfl
            rw [ha1]
          · rintro rfl
            exact ⟨by dsimp [R]; omega, 1, by omega, rfl⟩
        obtain ⟨hb0, hb1, hb2⟩ := extraCount_base R m
        have hd1eq : ((if Odd m then 1 else 0 : ℕ) : ℤ) = d 1 := by
          rcases Nat.even_or_odd m with he | ho
          · have hnot : ¬ Odd m := Nat.not_odd_iff_even.mpr he
            simp only [hnot, ↓reduceIte, Nat.cast_zero]
            have hse : Even (s 1) := by obtain ⟨a, ha⟩ := he; exact ⟨a, by omega⟩
            exact (hd1.1 hse).symm
          · simp only [ho, ↓reduceIte, Nat.cast_one]
            have hso : Odd (s 1) := by obtain ⟨a, ha⟩ := ho; exact ⟨a, by omega⟩
            exact (hd1.2 hso).symm
        refine ⟨u, ?_, ?_, ?_, ?_, hb1, ?_, ?_⟩
        · simp only [u, List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_one]
          dsimp [R]; omega
        · rw [hupos, herase]
        · rw [hupos]; intro i hi hj; simp only [Finset.mem_singleton] at hi hj; omega
        · rw [hupos, basePhiValue_eq_sum, Finset.sum_singleton]
          exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by dsimp [R]; omega)
        · rw [hb0, hd1eq]
        · rw [hb2, hd1eq, show 1 - 1 = 0 by rfl, hd0, add_zero]
      · obtain ⟨u, hulen, hupos, hB, hpos, h₁, hA, hC⟩ := ih (by omega) (by omega)
        have hgapk := hgap k (by omega)
        have hsk : s (k + 1) = p (k + 1) - p k - 1 := by
          simpa using hs (k + 1) (by omega) hkn
        let m := (s (k + 1)).toNat
        have hm : (m : ℤ) = s (k + 1) := Int.toNat_of_nonneg (by omega)
        let v := List.replicate m false ++ u
        have hvpos' : positions (R + 1) v = positions (R + 1) u :=
          positions_replicate_false (R + 1) u m
        have htop : R + 1 + v.length = p (k + 1) := by
          simp only [v, List.length_append, List.length_replicate, Nat.cast_add]
          omega
        have hnewpos : positions (R + 1) (true :: v) =
            insert (p (k + 1)) (positions (R + 1) u) := by
          simp only [positions, ↓reduceIte, htop, hvpos']
        obtain ⟨hcarry, hEven, hOdd⟩ := extraCount_prepend_gap R u m hB hpos h₁
        have hcast : (extraCount R (true :: v) 0 : ℤ) = d (k + 1) := by
          obtain ⟨re, ro⟩ := hd_rec (k + 1) (by omega) hkn
          rw [Nat.add_sub_cancel] at re ro
          rw [show k + 1 - 2 = k - 1 by omega] at ro
          rcases Nat.even_or_odd m with he | ho
          · obtain ⟨a, ha⟩ := he
            have hdiv : m / 2 = a := by omega
            have hsa : s (k + 1) = 2 * (a : ℤ) := by omega
            have hc := congrArg (fun i : ℕ => (i : ℤ)) (hEven ⟨a, ha⟩)
            rw [hdiv] at hc
            push_cast at hc
            rw [hA] at hc
            change (extraCount R (true :: v) 0 : ℤ) = _ at hc
            have hrec := re ⟨(a : ℤ), by omega⟩
            rw [hsa] at hrec
            nlinarith only [hc, hrec]
          · obtain ⟨a, ha⟩ := ho
            have hdiv : m / 2 = a := by omega
            have hsa : s (k + 1) = 2 * (a : ℤ) + 1 := by omega
            have hc := congrArg (fun i : ℕ => (i : ℤ)) (hOdd ⟨a, ha⟩)
            rw [hdiv] at hc
            push_cast at hc
            rw [hA] at hc
            change (extraCount R (true :: v) 0 : ℤ) = _ at hc
            have hrec := ro ⟨(a : ℤ), by omega⟩
            rw [hsa] at hrec
            nlinarith only [hc, hrec, hC]
        have hvposVal : φ ^ R ≤ basePhiValue (positions (R + 1) v) := by
          rw [hvpos']; exact hpos
        refine ⟨true :: v, ?_, ?_, ?_, ?_, (extraCount_one R v hvposVal).2.1, hcast, ?_⟩
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one, ← add_assoc, htop]
        · rw [hnewpos, hupos, Finset.range_add_one (n := k + 1), Finset.image_insert]
          have hne : p (k + 1) ≠ R := by
            have := hp_mono 0 (k + 1) (by omega) hkn; dsimp [R]; omega
          rw [Finset.erase_insert_of_ne hne]
        · rw [hnewpos]
          refine bergman_insert_above hB fun i hi => ?_
          have hi' := (positions_bounds (R + 1) u i hi).2
          omega
        · rw [hnewpos, value_insert (by rw [← hvpos', ← htop]; exact top_notMem (R + 1) v)]
          linarith [zpow_pos Real.goldenRatio_pos (p (k + 1))]
        · change extraCount R (true :: v) 0 = _ + extraCount R (true :: v) (φ - 1) at hcarry
          have hc := congrArg (fun i : ℕ => (i : ℤ)) hcarry
          push_cast at hc
          rw [hA, hcast] at hc
          rw [Nat.add_sub_cancel]
          omega
  obtain ⟨u, _, hupos, hB, _, _, hcount, _⟩ := hprefix n hn le_rfl
  have hTsplit : φ ^ R + basePhiValue (positions (R + 1) u) = N := by
    rw [hupos, ← value_insert (Finset.notMem_erase R T), Finset.insert_erase hRT]
    exact hval
  have hfin_extra : (extraKnott R N).Finite := by
    refine Set.Finite.subset (Finset.finite_toSet
      ((Finset.Ico (R - 2) (R + 1 + u.length)).powerset)) ?_
    intro S ⟨hSval, _, _, _, hle⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro i hi
    rw [Finset.mem_Ico]
    refine ⟨hle i hi, ?_⟩
    have hpow := BasePhiRepresentations.value_pow_le_of_mem hi
    have hlt := BasePhiRepresentations.bergman_value_lt hTBerg (k := R + 1 + u.length)
      (fun j hj => by
      by_cases hjR : j = R
      · omega
      · have hj' : j ∈ positions (R + 1) u := by
          rw [hupos]; exact Finset.mem_erase.mpr ⟨hjR, hj⟩
        exact (positions_bounds (R + 1) u j hj').2)
    rw [hSval, ← hval] at hpow
    exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mp (hpow.trans_lt hlt)
  have hfin_nat : (naturalExpansions N).Finite := by
    refine Set.Finite.subset (Finset.finite_toSet
      ((Finset.Ico R (R + 1 + u.length)).powerset)) ?_
    intro S hS
    rw [mem_naturalExpansions_iff_of_bergman hTBerg hval] at hS
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro i hi
    rw [Finset.mem_Ico]
    refine ⟨Finset.min_le_of_eq hi (hS.2.trans (min_eq_of_mem_of_le hRT hTmin)), ?_⟩
    have hpow := BasePhiRepresentations.value_pow_le_of_mem hi
    have hlt := BasePhiRepresentations.bergman_value_lt hTBerg (k := R + 1 + u.length)
      (fun j hj => by
      by_cases hjR : j = R
      · omega
      · have hj' : j ∈ positions (R + 1) u := by
          rw [hupos]; exact Finset.mem_erase.mpr ⟨hjR, hj⟩
        exact (positions_bounds (R + 1) u j hj').2)
    rw [hS.1.1, ← hval] at hpow
    exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mp (hpow.trans_lt hlt)
  have hcard_knott : knottExpansionCount N = naturalExpansionCount N + extraCount R u 0 := by
    rw [knottExpansionCount, naturalExpansionCount,
      knott_eq_natural_union_extra (by omega) hTBerg hval hRT hTmin,
      Set.ncard_union_eq (disjoint_natural_extra hTBerg hval hRT hTmin) hfin_nat hfin_extra,
      extraKnott_ncard_eq_extraCount R u N hB hTsplit]
  have hcast : (knottExpansionCount N : ℤ) =
      (naturalExpansionCount N : ℤ) + (extraCount R u 0 : ℤ) := by
    exact_mod_cast hcard_knott
  rw [hcast, hnat, hcount]
  dsimp [d]
  ring

/-- **Knott expansions of Fibonacci numbers.** Let $F_n$ be the Fibonacci numbers ($F_0 = 0$,
$F_1 = 1$). For every $n \ge 1$, the number of Knott expansions of $F_n$ is $F_n$.

Source: Michel Dekking and Ad van Loon, *Counting Base Phi Representations*,
Fibonacci Quarterly 62 (2024), Article 62-2/dekking11102023, Theorem 3.2
(`fq-2024-dekking11102023-thm-3.2`). -/
public theorem knottExpansionCount_fib (n : ℕ) (hn : 1 ≤ n) :
    knottExpansionCount (Nat.fib n) = Nat.fib n := by
  -- Helper for `N = 1`.
  have h1 : knottExpansionCount 1 = 1 := by
    have hB : IsBergmanExpansion ({0} : Finset ℤ) := by
      intro i hi hj; simp only [Finset.mem_singleton] at hi hj; omega
    have hval : basePhiValue ({0} : Finset ℤ) = ((1 : ℕ) : ℝ) := by
      simp [basePhiValue_singleton_zero]
    have hEq : knottExpansions 1 = naturalExpansions 1 ∪ extraKnott 0 1 :=
      knott_eq_natural_union_extra le_rfl hB hval (Finset.mem_singleton_self 0)
        (fun i hi => by rw [Finset.mem_singleton] at hi; omega)
    have hextra_empty : extraKnott 0 1 = ∅ := by
      ext S
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hSval, hm2, hm1, hm0, _⟩
      have hsub : ({-2, -1, 0} : Finset ℤ) ⊆ S := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simpa using ‹_›
      have hle : basePhiValue ({-2, -1, 0} : Finset ℤ) ≤ basePhiValue S := by
        rw [basePhiValue_eq_sum, basePhiValue_eq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          (zpow_pos Real.goldenRatio_pos _).le
      have h2 : basePhiValue ({-2, -1, 0} : Finset ℤ) = 2 := by
        have : ({-2, -1, 0} : Finset ℤ) = {0, -1, -2} := by decide
        rw [this, basePhiValue_zero_neg_one_neg_two]
      rw [h2, hSval] at hle
      norm_num at hle
    rw [knottExpansionCount, hEq, hextra_empty, Set.union_empty]
    change naturalExpansionCount 1 = 1
    exact (naturalExpansionCount_fib 0).1
  -- Split by parity of `n`.
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm1 : 1 ≤ m := by omega
    rw [show n = 2 * m by omega]
    by_cases hm_eq : m = 1
    · subst hm_eq; simpa [Nat.fib] using h1
    · have hm2 : 2 ≤ m := by omega
      have hF2 : 2 ≤ Nat.fib (2 * m) := by
        have h := Nat.fib_mono (show 3 ≤ 2 * m by omega)
        have : Nat.fib 3 = 2 := rfl
        omega
      let p : ℕ → ℤ := fun k => 4 * (k : ℤ) + (2 - 2 * (m : ℤ))
      have hval :
          basePhiValue ((Finset.range ((m - 1) + 1)).image p) = (Nat.fib (2 * m) : ℝ) := by
        rw [Nat.sub_add_cancel hm1]
        have hstep (k : ℕ) :
            basePhiValue ((Finset.range k).image
              fun j : ℕ => 4 * (j : ℤ) + (2 - 2 * (k : ℤ))) =
              Nat.fib (2 * k) := by
          induction k with
          | zero => simp [basePhiValue_eq_sum]
          | succ k ih =>
            have hinj (c : ℤ) : Function.Injective (fun j : ℕ => 4 * (j : ℤ) + c) :=
              fun a b h => by dsimp only at h; omega
            simp only [basePhiValue_eq_sum, Finset.sum_image (fun _ _ _ _ h => hinj _ h)] at ih ⊢
            rw [Finset.sum_range_succ]
            have hlast : 4 * (k : ℤ) + (2 - 2 * ((k + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) := by
              push_cast; ring
            rw [hlast]
            have hfac : ∑ j ∈ Finset.range k,
                φ ^ (4 * (j : ℤ) + (2 - 2 * ((k + 1 : ℕ) : ℤ))) =
                φ ^ (-2 : ℤ) *
                  ∑ j ∈ Finset.range k, φ ^ (4 * (j : ℤ) + (2 - 2 * (k : ℤ))) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              rw [show 4 * (j : ℤ) + (2 - 2 * ((k + 1 : ℕ) : ℤ)) =
                (-2 : ℤ) + (4 * (j : ℤ) + (2 - 2 * (k : ℤ))) by push_cast; ring,
                zpow_add₀ Real.goldenRatio_ne_zero]
            rw [hfac, ih, show 2 * (k + 1) = 2 * k + 2 by omega]
            have hψ : φ ^ (-2 : ℤ) = ψ + 1 := by
              rw [zpow_neg, zpow_ofNat, ← inv_pow, Real.inv_goldenRatio, neg_sq,
                Real.goldenConj_sq]
            rw [hψ, Nat.fib_add_two, Nat.cast_add]
            have hfib := Real.fib_succ_sub_goldenConj_mul_fib (2 * k)
            have hpow2k : φ ^ (2 * (k : ℤ)) = φ ^ (2 * k) := by
              rw [← zpow_natCast]; push_cast; rfl
            rw [hpow2k]
            linear_combination -hfib
        exact hstep m
      have hres := knottExpansionCount_eq_of_recursion (Nat.fib (2 * m)) hF2 (m - 1) p
        (fun k _ => by dsimp [p]; omega) hval (fun _ => 3)
        (fun k hk1 _ => by dsimp [p]; rw [Nat.cast_sub hk1]; omega)
        (fun k => (Nat.fib (2 * k + 2) : ℤ)) rfl
        (fun _ => ⟨fun ⟨a, ha⟩ => by omega, fun _ => by decide⟩)
        (fun k hk2 _ => ⟨fun ⟨a, ha⟩ => by omega, fun _ => by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
          have h1 : Nat.fib (2 * (j + 2) + 2) =
              Nat.fib (2 * j + 4) + Nat.fib (2 * j + 5) := Nat.fib_add_two
          have h2 : Nat.fib (2 * j + 5) =
              Nat.fib (2 * j + 3) + Nat.fib (2 * j + 4) := Nat.fib_add_two
          have h3 : Nat.fib (2 * j + 4) =
              Nat.fib (2 * j + 2) + Nat.fib (2 * j + 3) := Nat.fib_add_two
          have h4 : 2 * (j + 1) + 2 = 2 * j + 4 := by omega
          rw [h4]
          omega⟩)
      rw [show 2 * (m - 1) + 2 = 2 * m by omega] at hres
      exact_mod_cast hres
  · rw [hm]
    by_cases hm0 : m = 0
    · subst hm0; simpa [Nat.fib] using h1
    · have hm1 : 1 ≤ m := by omega
      have hF2 : 2 ≤ Nat.fib (2 * m + 1) := by
        have h := Nat.fib_mono (show 3 ≤ 2 * m + 1 by omega)
        have : Nat.fib 3 = 2 := rfl
        omega
      let p : ℕ → ℤ := fun k =>
        if k = 0 then -(2 * (m : ℤ)) else 4 * (k : ℤ) - 1 - 2 * (m : ℤ)
      have hval : basePhiValue ((Finset.range (m + 1)).image p) = (Nat.fib (2 * m + 1) : ℝ) := by
        have himg : (Finset.range (m + 1)).image p =
            insert (-(2 * (m : ℤ)))
              ((Finset.range m).image fun j : ℕ => 4 * (j : ℤ) + 3 + (-(2 * (m : ℤ)))) := by
          ext x
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨k, hk, rfl⟩
            by_cases hk0 : k = 0
            · left; simp [p, hk0]
            · right; refine ⟨k - 1, by omega, ?_⟩
              simp only [p, hk0, ↓reduceIte]
              rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; omega
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨0, by omega, by simp [p]⟩
            · exact ⟨j + 1, by omega, by simp [p]; omega⟩
        rw [himg]
        have hstep (k : ℕ) :
            basePhiValue (insert (-(2 * (k : ℤ)))
              ((Finset.range k).image fun j : ℕ => 4 * (j : ℤ) + 3 + (-(2 * (k : ℤ))))) =
              Nat.fib (2 * k + 1) := by
          induction k with
          | zero => simp [basePhiValue_eq_sum]
          | succ k ih =>
            have hnot (c : ℕ) : -(2 * (c : ℤ)) ∉
                (Finset.range c).image fun j : ℕ => 4 * (j : ℤ) + 3 + (-(2 * (c : ℤ))) := by
              intro h
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; omega
            have hinj (c : ℤ) : Function.Injective (fun j : ℕ => 4 * (j : ℤ) + 3 + c) :=
              fun a b h => by dsimp only at h; omega
            rw [basePhiValue_eq_sum, Finset.sum_insert (hnot (k + 1)),
              Finset.sum_image (fun _ _ _ _ h => hinj _ h), Finset.sum_range_succ]
            dsimp only
            rw [basePhiValue_eq_sum, Finset.sum_insert (hnot k),
              Finset.sum_image (fun _ _ _ _ h => hinj _ h)] at ih
            dsimp only at ih
            have hlast :
                4 * (k : ℤ) + 3 + (-(2 * ((k + 1 : ℕ) : ℤ))) = 2 * (k : ℤ) + 1 := by
              push_cast; ring
            rw [hlast]
            have hfac : φ ^ (-(2 * ((k + 1 : ℕ) : ℤ))) +
                ∑ j ∈ Finset.range k,
                  φ ^ (4 * (j : ℤ) + 3 + (-(2 * ((k + 1 : ℕ) : ℤ)))) =
                φ ^ (-2 : ℤ) * (φ ^ (-(2 * (k : ℤ))) +
                  ∑ j ∈ Finset.range k, φ ^ (4 * (j : ℤ) + 3 + (-(2 * (k : ℤ))))) := by
              rw [mul_add, Finset.mul_sum]
              congr 1
              · rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; push_cast; ring
              · apply Finset.sum_congr rfl
                intro j _
                rw [show 4 * (j : ℤ) + 3 + (-(2 * ((k + 1 : ℕ) : ℤ))) =
                  (-2 : ℤ) + (4 * (j : ℤ) + 3 + (-(2 * (k : ℤ)))) by push_cast; ring,
                  zpow_add₀ Real.goldenRatio_ne_zero]
            rw [← add_assoc, hfac, ih, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
            have hψ : φ ^ (-2 : ℤ) = ψ + 1 := by
              rw [zpow_neg, zpow_ofNat, ← inv_pow, Real.inv_goldenRatio, neg_sq,
                Real.goldenConj_sq]
            rw [hψ, Nat.fib_add_two, Nat.cast_add]
            have hfib := Real.fib_succ_sub_goldenConj_mul_fib (2 * k + 1)
            have hpow2k1 : φ ^ (2 * (k : ℤ) + 1) = φ ^ (2 * k + 1) := by
              rw [← zpow_natCast]; push_cast; rfl
            rw [hpow2k1]
            linear_combination -hfib
        exact hstep m
      let s : ℕ → ℤ := fun k => if k = 1 then 2 else 3
      have hres := knottExpansionCount_eq_of_recursion (Nat.fib (2 * m + 1)) hF2 m p
        (fun k _ => by
          by_cases hk0 : k = 0
          · subst hk0; simp [p]
          · simp [p, hk0]; omega)
        hval s
        (fun k hk1 _ => by
          by_cases hk : k = 1
          · subst hk; simp [p, s]
          · have hkm : k - 1 ≠ 0 := by omega
            have hk0 : k ≠ 0 := by omega
            simp only [p, s, hk, hkm, hk0, ↓reduceIte]
            rw [Nat.cast_sub hk1]; omega)
        (fun k => (Nat.fib (2 * k + 1) : ℤ)) rfl
        (fun _ => ⟨fun _ => by decide, fun ⟨a, ha⟩ => by simp [s] at ha; omega⟩)
        (fun k hk2 _ => ⟨fun ⟨a, ha⟩ => by simp [s, show k ≠ 1 by omega] at ha; omega,
          fun _ => by
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
            have hne1 : j + 2 ≠ 1 := by omega
            simp only [s, hne1, ↓reduceIte,
              show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
            have h1 : Nat.fib (2 * (j + 2) + 1) =
                Nat.fib (2 * j + 3) + Nat.fib (2 * j + 4) := Nat.fib_add_two
            have h2 : Nat.fib (2 * j + 4) =
                Nat.fib (2 * j + 2) + Nat.fib (2 * j + 3) := Nat.fib_add_two
            have h3 : Nat.fib (2 * j + 3) =
                Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) := Nat.fib_add_two
            have h4 : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
            rw [h4]
            omega⟩)
      exact_mod_cast hres

/-- **Lucas interval of $N$ from the gap between its two lowest Bergman digits.** Let $N \ge 2$
be a natural number, let $S$ be a finite set of integers with no two consecutive elements (a
Bergman expansion) whose base phi value is $N$, and let $a$ be an integer and $s$ a natural number
such that the elements of $S$ that are at most $a + s + 1$ are exactly $a$ and $a + s + 1$ (so the
expansion ends in the digits $10^s1$). Write $L_m$ for the $m$-th Lucas number. Then
$L_{2n} \le N \le L_{2n+1}$ for some natural number $n$ if and only if $s$ is odd, and
$L_{2n+1} + 1 \le N \le L_{2n+2} - 1$ for some natural number $n$ if and only if $s$ is even.

Source: Michel Dekking and Ad van Loon, *Counting Base Phi Representations*,
Fibonacci Quarterly 62 (2024), Article 62-2/dekking11102023, Proposition 5.1(a)
(`fq-2024-dekking11102023-prop-5.1`). -/
public theorem bergman_tail_parity_iff_lucasInterval (N : ℕ) (hN : 2 ≤ N)
    {S : Finset ℤ} (hS : IsBergmanExpansion S) (hSN : basePhiValue S = N) (a : ℤ) (s : ℕ)
    (htail : S.filter (· ≤ a + s + 1) = {a, a + s + 1}) :
    ((∃ n : ℕ, N ∈ Set.Icc (lucasNumber (2 * n)) (lucasNumber (2 * n + 1))) ↔ Odd s) ∧
      ((∃ n : ℕ, N ∈ Set.Icc (lucasNumber (2 * n + 1) + 1) (lucasNumber (2 * n + 2) - 1)) ↔
        Even s) := by
  have haS : a ∈ S := by
    have : a ∈ S.filter (· ≤ a + s + 1) := by rw [htail]; simp
    exact (Finset.mem_filter.mp this).1
  have hbS : a + s + 1 ∈ S := by
    have : a + s + 1 ∈ S.filter (· ≤ a + s + 1) := by rw [htail]; simp
    exact (Finset.mem_filter.mp this).1
  have hamin : ∀ i ∈ S, a ≤ i := by
    intro i hi
    by_cases hle : i ≤ a + s + 1
    · have : i ∈ S.filter (· ≤ a + s + 1) := Finset.mem_filter.mpr ⟨hi, hle⟩
      rw [htail, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> omega
    · omega
  have hleast : IsLeast (S : Set ℤ) a :=
    ⟨Finset.mem_coe.mpr haS, fun i hi => hamin i (Finset.mem_coe.mp hi)⟩
  -- `S.erase a` is a Bergman expansion with least element `b = a + s + 1`.
  let b : ℤ := a + s + 1
  have hbmem : b ∈ S.erase a := Finset.mem_erase.mpr ⟨by omega, hbS⟩
  have hbmin : ∀ i ∈ S.erase a, b ≤ i := by
    intro i hi
    obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
    by_cases hle : i ≤ b
    · have : i ∈ S.filter (· ≤ b) := Finset.mem_filter.mpr ⟨hiS, hle⟩
      rw [htail, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact (hne rfl).elim
      · exact le_rfl
    · omega
  have hB' : IsBergmanExpansion (S.erase a) :=
    fun i hi hj => hS i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)
  have hCpos : (0 : ℝ) < ∑ i ∈ S.erase a, ψ ^ (i - b) := by
    have hgt := BasePhiConjugate.conj_factor_gt hB' hbmem hbmin
    have hψpos : (0 : ℝ) < -ψ := by linarith [Real.goldenConj_neg]
    linarith
  have htail_sum : ∑ i ∈ S.erase a, ψ ^ i = ψ ^ b * ∑ i ∈ S.erase a, ψ ^ (i - b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← zpow_add₀ Real.goldenConj_ne_zero]
    congr 1; omega
  have hsplit : (N : ℝ) = ψ ^ a + ∑ i ∈ S.erase a, ψ ^ i := by
    have h1 := Finset.sum_erase_add S (fun i : ℤ => ψ ^ i) haS
    rw [BasePhiConjugate.conj_sum_eq hSN] at h1
    linarith
  have hψ_pos_even : ∀ k : ℤ, Even k → (0 : ℝ) < ψ ^ k := by
    intro k hk
    rw [BasePhiConjugate.even_pow_eq hk]
    exact zpow_pos Real.goldenRatio_pos _
  have hψ_neg_odd : ∀ k : ℤ, Odd k → ψ ^ k < 0 := by
    intro k ⟨t, ht⟩
    rw [ht, zpow_add₀ Real.goldenConj_ne_zero, zpow_mul, zpow_one]
    have hsq : (0 : ℝ) < ψ ^ (2 : ℤ) := by
      rw [zpow_ofNat, pow_two]
      exact mul_pos_of_neg_of_neg Real.goldenConj_neg Real.goldenConj_neg
    exact mul_neg_of_pos_of_neg (zpow_pos hsq _) Real.goldenConj_neg
  -- Forward implications from Lucas intervals to parity of `s`.
  have hfwd_even : (∃ n : ℕ, N ∈ Set.Icc (lucasNumber (2 * n)) (lucasNumber (2 * n + 1))) →
      Odd s := by
    rintro ⟨n, hmem⟩
    have haEq : -a = 2 * (n : ℤ) :=
      (bergman_lowest_position_lucasInterval N n hS hSN hleast).1 hmem
    have haEv : Even a := ⟨-(n : ℤ), by omega⟩
    have hNgt : φ ^ (-a) < (N : ℝ) := by
      have h1 : (lucasNumber (2 * n) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmem.1
      have h2 := BasePhiLucasPowers.lucas_even_gt n
      have hpow : (-a : ℤ) = ((2 * n : ℕ) : ℤ) := by push_cast; omega
      rw [hpow]; linarith
    rw [BasePhiConjugate.even_pow_eq haEv] at hsplit
    have hpos_rem : (0 : ℝ) < ψ ^ b * ∑ i ∈ S.erase a, ψ ^ (i - b) := by linarith
    rcases Nat.even_or_odd s with ⟨t, ht⟩ | ho
    · exfalso
      have hbOdd : Odd b := ⟨-(n : ℤ) + (t : ℤ), by dsimp [b]; omega⟩
      have hneg := mul_neg_of_neg_of_pos (hψ_neg_odd b hbOdd) hCpos
      linarith
    · exact ho
  have hfwd_odd :
      (∃ n : ℕ, N ∈ Set.Icc (lucasNumber (2 * n + 1) + 1) (lucasNumber (2 * n + 2) - 1)) →
      Even s := by
    rintro ⟨n, hmem⟩
    have haEq : -a = 2 * (n : ℤ) + 2 :=
      (bergman_lowest_position_lucasInterval N n hS hSN hleast).2 hmem
    have haEv : Even a := ⟨-(n : ℤ) - 1, by omega⟩
    have hNlt : (N : ℝ) < φ ^ (-a) := by
      have hLge : 2 ≤ lucasNumber (2 * n + 2) := by
        have h2 := BasePhiLucasPowers.lucas_even_gt (n + 1)
        have h1 : (1 : ℝ) < φ ^ ((2 * (n + 1) : ℕ) : ℤ) := by
          rw [← zpow_zero φ]
          exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
        have hgt1 : (1 : ℝ) < (lucasNumber (2 * n + 2) : ℝ) := by
          rw [show 2 * (n + 1) = 2 * n + 2 by omega] at h1 h2; linarith
        have : 1 < lucasNumber (2 * n + 2) := by exact_mod_cast hgt1
        omega
      have hN1 : N + 1 ≤ lucasNumber (2 * n + 2) := by have := hmem.2; omega
      have h1 : (N : ℝ) + 1 ≤ (lucasNumber (2 * n + 2) : ℝ) := by exact_mod_cast hN1
      have h2 := BasePhiLucasPowers.lucas_even_sub_one_lt n
      have hpow : (-a : ℤ) = ((2 * n + 2 : ℕ) : ℤ) := by push_cast; omega
      rw [hpow]; linarith
    rw [BasePhiConjugate.even_pow_eq haEv] at hsplit
    have hneg_rem : ψ ^ b * ∑ i ∈ S.erase a, ψ ^ (i - b) < 0 := by linarith
    rcases Nat.even_or_odd s with he | ⟨t, ht⟩
    · exact he
    · exfalso
      have hbEv : Even b := ⟨-(n : ℤ) + (t : ℤ), by dsimp [b]; omega⟩
      have hpos := mul_pos (hψ_pos_even b hbEv) hCpos
      linarith
  -- Both biconditionals follow from covering and disjointness of the Lucas intervals.
  rcases lucas_intervals_cover N hN with hEvenI | hOddI
  · have hnotOdd : ¬ ∃ n : ℕ,
        N ∈ Set.Icc (lucasNumber (2 * n + 1) + 1) (lucasNumber (2 * n + 2) - 1) :=
      fun h => lucas_intervals_disjoint N ⟨hEvenI, h⟩
    have hsOdd := hfwd_even hEvenI
    exact ⟨⟨fun _ => hsOdd, fun _ => hEvenI⟩,
      ⟨fun h => (hnotOdd h).elim, fun hsEv => (Nat.not_even_iff_odd.mpr hsOdd hsEv).elim⟩⟩
  · have hnotEven : ¬ ∃ n : ℕ,
        N ∈ Set.Icc (lucasNumber (2 * n)) (lucasNumber (2 * n + 1)) :=
      fun h => lucas_intervals_disjoint N ⟨h, hOddI⟩
    have hsEv := hfwd_odd hOddI
    exact ⟨⟨fun h => (hnotEven h).elim,
      fun hsOdd => (Nat.not_odd_iff_even.mpr hsEv hsOdd).elim⟩,
      ⟨fun _ => hsEv, fun _ => hOddI⟩⟩

end MetaMathlibExt
