/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.CandidateSparsificationMFE

/-!
# Candidate-only leading runs in partitionable multiloops

In `WMᵖ(i,j)` a leading run of unpaired bases can be evaluated by minimizing over
only the WM-candidate starts with right endpoint `j`. The two other alternatives are a
trailing unpaired base and the sparse minimum for fragments with at least two
branches. This identity uses the same closed-pair table and penalties as
`SparseZuker`; it does not assert an execution cost or a traceback algorithm.

Source: S. Will and H. Jabbari, *Sparse RNA folding revisited: space-efficient
minimum free energy structure prediction*, Algorithms for Molecular Biology 11
(2016), 7, Results, "Avoiding trace arrows", Lemma 5 and its proof. The compressed
source display is about the leading case; here the trailing fallback of the
canonical `fragWMp` is kept explicitly.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.RNA.SparseMultiloopPrefix

open Cslib.Bioinformatics.RNA.SparseZuker
open Cslib.Bioinformatics.RNA.CandidateSparsificationMFE

variable {α : Type*} [LinearOrderedAddCommMonoidWithTop α]

/-- The minimum of `(k - i) • c + (V(k,j) + b)` over WM-candidates `[k,j]` with `i < k < j`,
using `wmCandidateStarts` at the inclusive right endpoint `j`. The empty minimum is `⊤`.
Source: Will and Jabbari (2016), Lemma 5, candidate costs for an unpaired leading run. -/
def leadingCandidateMin (V : ℕ → ℕ → α) (b c : α) (i j : ℕ) : α :=
  ((wmCandidateStarts V b c j).filter (i < ·)).inf fun k =>
    (k - i) • c + (V k (j + 1 - k) + b)

/-- The sparse partitionable-fragment recursion on inclusive endpoints `i,j`. If `i < j`, take
 the minimum of a trailing unpaired base at cost `c`, the sparse two-or-more-branch term, and
`leadingCandidateMin`. If `j ≤ i`, the result is `⊤`.
Source: Will and Jabbari (2016), Lemma 5, adapted to retain the canonical trailing alternative. -/
def sparseWMp (V : ℕ → ℕ → α) (b c : α) (i j : ℕ) : α :=
  if i < j then
    min (fragWM V b c i (j - i) + c)
      (min (sparseWM2 V b c i (j + 1 - i)) (leadingCandidateMin V b c i j))
  else ⊤

private theorem fragWM_le_prepend (V : ℕ → ℕ → α) (b c : α) (i a len : ℕ) :
    fragWM V b c i (a + len) ≤ a • c + fragWM V b c (i + a) len := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    by_cases hs : a + 1 + len ≤ 1
    · rw [fragWM_eq V b c (i + (a + 1)) len, ite_eq_left (show len ≤ 1 by omega), add_top]
      exact le_top
    · have hstep : fragWM V b c i (a + 1 + len) ≤ fragWM V b c (i + 1) (a + len) + c := by
        rw [fragWM_eq, ite_eq_right hs, fragWMp, ite_eq_right hs,
          show a + 1 + len - 1 = a + len by omega]
        exact (min_le_right _ _).trans (min_le_left _ _)
      refine hstep.trans ?_
      calc
        _ ≤ (a • c + fragWM V b c (i + 1 + a) len) + c := add_le_add (ih (i + 1)) le_rfl
        _ = (a + 1) • c + fragWM V b c (i + (a + 1)) len := by
          rw [succ_nsmul, show i + 1 + a = i + (a + 1) by omega]
          ac_rfl

private theorem le_add_min {z p x y : α} (hx : z ≤ p + x) (hy : z ≤ p + y) :
    z ≤ p + min x y := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private theorem sparseWMp_le_trailing (V : ℕ → ℕ → α) (b c : α) {i j : ℕ} (hij : i < j) :
    sparseWMp V b c i j ≤ fragWM V b c i (j - i) + c := by
  rw [sparseWMp, ite_eq_left hij]
  exact min_le_left _ _

private theorem sparseWMp_le_two (V : ℕ → ℕ → α) (b c : α) {i j : ℕ} (hij : i < j) :
    sparseWMp V b c i j ≤ fragWM2 V b c i (j + 1 - i) := by
  rw [sparseWMp, ite_eq_left hij, ← sparseWM2_eq_fragWM2]
  exact (min_le_right _ _).trans (min_le_left _ _)

private theorem sparseWMp_le_leading (V : ℕ → ℕ → α) (b c : α) {i j : ℕ} (hij : i < j) :
    sparseWMp V b c i j ≤ leadingCandidateMin V b c i j := by
  rw [sparseWMp, ite_eq_left hij]
  exact (min_le_right _ _).trans (min_le_right _ _)

private theorem fragWM2_le_cut (V : ℕ → ℕ → α) (b c : α) {i e j : ℕ}
    (hie : i < e) (hej : e ≤ j) : fragWM2 V b c i (j + 1 - i) ≤
      fragWM V b c i (e - i) + fragWM V b c e (j + 1 - e) := by
  unfold fragWM2
  let a : Fin (j + 1 - i) := ⟨e - i, by omega⟩
  refine (Finset.inf_le (Finset.mem_univ a)).trans_eq ?_
  change (if 1 ≤ e - i then
    fragWM V b c i (e - i) + fragWM V b c (i + (e - i)) (j + 1 - i - (e - i)) else ⊤) = _
  rw [ite_eq_left (by omega), show i + (e - i) = e by omega,
    show j + 1 - i - (e - i) = j + 1 - e by omega]

private theorem sparseWMp_le_prefixedSuffix (V : ℕ → ℕ → α) (b c : α) (i j k : ℕ)
    (hik : i < k) (hkj : k ≤ j) :
    sparseWMp V b c i j ≤ (k - i) • c + fragWM V b c k (j + 1 - k) := by
  have hij : i < j := hik.trans_le hkj
  rcases hkj.eq_or_lt with rfl | hkj
  · rw [show k + 1 - k = 1 by omega, fragWM_eq, ite_eq_left le_rfl, add_top]
    exact le_top
  have hlen : ¬ j + 1 - k ≤ 1 := by omega
  rw [fragWM_eq, ite_eq_right hlen]
  by_cases hc : IsWMCandidate V b c k (j + 1 - k)
  · rw [min_eq_left hc.le]
    exact (sparseWMp_le_leading V b c hij).trans (Finset.inf_le (s :=
      (wmCandidateStarts V b c j).filter (i < ·)) (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkj, hc⟩, hik⟩))
  rw [min_eq_right (not_lt.mp hc), fragWMp, ite_eq_right hlen]
  apply le_add_min
  · -- A longer leading run advances the suffix start.
    have h := sparseWMp_le_prefixedSuffix V b c i j (k + 1) (by omega) (by omega)
    refine h.trans_eq ?_
    rw [show k + 1 - i = (k - i) + 1 by omega, succ_nsmul,
      show j + 1 - (k + 1) = j + 1 - k - 1 by omega]
    ac_rfl
  apply le_add_min
  · -- Keep the trailing alternative; the leading bases can precede the shorter fragment.
    have h := fragWM_le_prepend V b c i (k - i) (j - k)
    rw [show k - i + (j - k) = j - i by omega, show i + (k - i) = k by omega] at h
    refine (sparseWMp_le_trailing V b c hij).trans ((add_le_add h (le_refl c)).trans_eq ?_)
    rw [show j + 1 - k - 1 = j - k by omega, add_assoc]
  · -- If the suffix splits into two fragments, put the leading bases in the first fragment.
    let len := j + 1 - k
    have hn : (Finset.univ : Finset (Fin len)).Nonempty :=
      ⟨⟨0, by dsimp [len]; omega⟩, Finset.mem_univ _⟩
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf _ hn fun a : Fin len =>
      if 1 ≤ a.val then fragWM V b c k a.val + fragWM V b c (k + a.val) (len - a.val)
      else ⊤
    change sparseWMp V b c i j ≤ (k - i) • c + fragWM2 V b c k len
    rw [show fragWM2 V b c k len = _ from ha]
    split_ifs with ha
    · have he : k + a.val ≤ j := by
        have := a.isLt
        dsimp [len] at this
        omega
      have hp := fragWM_le_prepend V b c i (k - i) a.val
      rw [show k - i + a.val = k + a.val - i by omega, show i + (k - i) = k by omega] at hp
      refine (sparseWMp_le_two V b c hij).trans ((fragWM2_le_cut V b c (by omega) he).trans ?_)
      rw [show j + 1 - (k + a.val) = len - a.val by dsimp [len]; omega, ← add_assoc]
      exact add_le_add hp le_rfl
    · rw [add_top]
      exact le_top
termination_by j - k
decreasing_by omega

/-- The candidate-only leading run, the trailing fallback, and the sparse two-branch term compute
exactly the canonical partitionable `WMᵖ` energy on `[i,j]`. Table arguments of `fragWMp` are start
and length, so the length is `j + 1 - i`. Both sides are `⊤` when `j ≤ i`.
Source: Will and Jabbari (2016), Lemma 5, with the canonical trailing alternative retained. -/
theorem sparseWMp_eq_fragWMp (V : ℕ → ℕ → α) (b c : α) (i j : ℕ) :
    sparseWMp V b c i j = fragWMp V b c i (j + 1 - i) := by
  by_cases hij : i < j
  · have hlen : ¬ j + 1 - i ≤ 1 := by omega
    rw [fragWMp, ite_eq_right hlen]
    apply le_antisymm
    · have h := sparseWMp_le_prefixedSuffix V b c i j (i + 1) (by omega) (by omega)
      rw [show i + 1 - i = 1 by omega, one_nsmul,
        show j + 1 - (i + 1) = j + 1 - i - 1 by omega, add_comm c] at h
      rw [show j + 1 - i - 1 = j - i by omega] at h ⊢
      exact le_min h (le_min (sparseWMp_le_trailing V b c hij) (sparseWMp_le_two V b c hij))
    · rw [sparseWMp, ite_eq_left hij, sparseWM2_eq_fragWM2,
        show j + 1 - i - 1 = j - i by omega]
      apply le_min
      · exact (min_le_right _ _).trans (min_le_left _ _)
      apply le_min
      · exact (min_le_right _ _).trans (min_le_right _ _)
      apply Finset.le_inf
      intro k hk
      obtain ⟨hk, hik⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkj, -⟩ := Finset.mem_filter.mp hk
      have hkj := Finset.mem_range.mp hkj
      have hp := fragWM_le_prepend V b c (i + 1) (k - (i + 1)) (j + 1 - k)
      rw [show k - (i + 1) + (j + 1 - k) = j - i by omega,
        show i + 1 + (k - (i + 1)) = k by omega] at hp
      have hV : fragWM V b c k (j + 1 - k) ≤ V k (j + 1 - k) + b := by
        rw [fragWM_eq, ite_eq_right (by omega)]
        exact min_le_left _ _
      refine (min_le_left _ _).trans ((add_le_add hp (le_refl c)).trans ?_)
      calc
        _ ≤ ((k - (i + 1)) • c + (V k (j + 1 - k) + b)) + c :=
          add_le_add (add_le_add le_rfl hV) le_rfl
        _ = _ := by
          rw [show k - i = (k - (i + 1)) + 1 by omega, succ_nsmul]
          ac_rfl
  · rw [sparseWMp, ite_eq_right hij, fragWMp, ite_eq_left (by omega)]

/-- The sparse partitionable minimum can be used for the strict WM-candidate test, with the same
branch penalty and endpoint conventions. Source: Will and Jabbari (2016), Lemma 5 and the
WM-candidate criterion in Results. -/
theorem isWMCandidate_iff_lt_sparseWMp (V : ℕ → ℕ → α) (b c : α) (i j : ℕ) :
    IsWMCandidate V b c i (j + 1 - i) ↔ V i (j + 1 - i) + b < sparseWMp V b c i j := by
  rw [sparseWMp_eq_fragWMp, IsWMCandidate]

end Cslib.Bioinformatics.RNA.SparseMultiloopPrefix
