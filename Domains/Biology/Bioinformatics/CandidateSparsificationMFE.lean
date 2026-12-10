/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.SparseZuker

/-!
# Candidate starts for loop-based minimum free energy folding

Fix the inclusive right endpoint `j`. Store the starts of candidate right parts once, then
minimize over just the stored starts strictly after `i`. The two equations below identify these
finite minima (including the unpaired alternative) with the dense partition energies on `[i,j]`.
The distinction between a coordinate and a length matters: `V k (j + 1 - k)` closes `[k,j]`.

We use the exterior, closed-pair and multiloop tables of `SparseZuker`. Its equivalence proofs
use strong induction on the length of the right part: a further split moves the cut right, and
the triangle inequality absorbs the intervening fragment into the prefix. A final unpaired base
uses the separate unpaired alternative. In a multiloop each retained branch pays `b`, and each
unpaired base pays `c`; the candidate comparison is with `WMᵖ`, not just `WM²`.

Source: S. Will and H. Jabbari, “Sparse RNA folding revisited: space-efficient minimum free
energy structure prediction”, Algorithms for Molecular Biology 11 (2016), 7, Lemmas 1–2.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.CandidateSparsificationMFE

open Cslib.Bioinformatics.RNA.SparseZuker

variable {α : Type*} [LinearOrderedAddCommMonoidWithTop α]

/-- For any closed-pair table `V` over a linearly ordered additive commutative monoid with top
and any natural right endpoint `j`, the starts `k < j` for which the closed energy on `[k,j]`
is strictly less than its partitionable exterior energy. Table arguments are start and length.
Source: Will and Jabbari (2016), Results, W-candidate criterion and candidate lists by right end. -/
def wCandidateStarts (V : ℕ → ℕ → α) (j : ℕ) : Finset ℕ :=
  (Finset.range j).filter fun k => IsWCandidate V k (j + 1 - k)

/-- For any closed-pair table `V` and penalties `b,c` in a linearly ordered additive commutative
monoid with top and any natural right endpoint `j`, the starts `k < j` for which `V + b` on
`[k,j]` is strictly below `WMᵖ` there, including both unpaired alternatives at cost `c`.
Table arguments are start and length. Source: Will and Jabbari (2016), Results, WM-candidate
criterion and candidate lists by right end; `b` charges the retained branch. -/
def wmCandidateStarts (V : ℕ → ℕ → α) (b c : α) (j : ℕ) : Finset ℕ :=
  (Finset.range j).filter fun k => IsWMCandidate V b c k (j + 1 - k)

-- Bijection between absolute starts k and offsets a = k - i of eligible right parts.
private theorem inf_starts (Q : ℕ → Prop) [DecidablePred Q] (f : ℕ → α) (i j : ℕ)
    (hij : i ≤ j) :
    (((Finset.range j).filter Q).filter (i < ·)).inf f =
      Finset.univ.inf fun a : Fin (j + 1 - i) =>
        if 1 ≤ a.val ∧ a.val + 1 < j + 1 - i ∧ Q (i + a.val) then f (i + a.val) else ⊤ := by
  apply le_antisymm
  · refine Finset.le_inf fun a _ => ?_
    split_ifs with ha
    · exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ha.2.2⟩, by omega⟩)
    · exact le_top
  · refine Finset.le_inf fun k hk => ?_
    obtain ⟨hk, hik⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkj, hQ⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_range] at hkj
    let a : Fin (j + 1 - i) := ⟨k - i, by omega⟩
    refine (Finset.inf_le (Finset.mem_univ a)).trans_eq ?_
    change (if 1 ≤ k - i ∧ k - i + 1 < j + 1 - i ∧ Q (i + (k - i)) then
        f (i + (k - i)) else ⊤) = f k
    rw [show i + (k - i) = k by omega, ite_eq_left ⟨by omega, by omega, hQ⟩]

/-- For any closed-pair table `V` over a linearly ordered additive commutative monoid with top
and natural `i < j`, minimizing `W(i,j-1)` and `W(i,k-1) + V(k,j)` over the stored W-candidate
starts `i < k < j` gives the dense `Wᵖ(i,j)`. An empty inner minimum is top.
Source: Will and Jabbari (2016), Lemma 1, exterior recurrence; the equality for the finite set
of absolute start coordinates is derived here from `sparseWp_eq_extWp`. -/
theorem wCandidateStarts_min (V : ℕ → ℕ → α) (i j : ℕ) (hij : i < j) :
    min (extW V i (j - i)) (((wCandidateStarts V j).filter (i < ·)).inf fun k =>
      extW V i (k - i) + V k (j + 1 - k)) = extWp V i (j + 1 - i) := by
  rw [wCandidateStarts, inf_starts _ _ i j hij.le, ← sparseWp_eq_extWp, sparseWp,
    ite_eq_right (by omega), show j + 1 - i - 1 = j - i by omega]
  simp only [Nat.add_sub_cancel_left, Nat.sub_add_eq]

/-- For any closed-pair table `V` and penalties `b,c` in a linearly ordered additive commutative
monoid with top and natural `i ≤ j`, minimizing `WM²(i,j-1) + c` and `WM(i,k-1) + (V(k,j) + b)`
over the stored WM-candidate starts `i < k < j` gives the dense `WM²(i,j)`. At `i = j` the
prefix is empty; an empty inner minimum is top. Source: Will and Jabbari (2016), Lemma 1,
multiloop recurrence, with the branch charge as in the proof of Lemma 5; the equality for the
finite set of absolute start coordinates is derived here from `sparseWM2_eq_fragWM2`. -/
theorem wmCandidateStarts_min (V : ℕ → ℕ → α) (b c : α) (i j : ℕ) (hij : i ≤ j) :
    min (fragWM2 V b c i (j - i) + c) (((wmCandidateStarts V b c j).filter (i < ·)).inf
      fun k => fragWM V b c i (k - i) + (V k (j + 1 - k) + b)) =
        fragWM2 V b c i (j + 1 - i) := by
  rw [wmCandidateStarts, inf_starts _ _ i j hij, ← sparseWM2_eq_fragWM2 V b c i (j + 1 - i),
    sparseWM2, show j + 1 - i - 1 = j - i by omega]
  simp only [Nat.add_sub_cancel_left, Nat.sub_add_eq]

private theorem min_inf_cases (z : α) (S : Finset ℕ) (f : ℕ → α) :
    z = min z (S.inf f) ∨ ∃ e ∈ S, f e = min z (S.inf f) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨e, he, h⟩ := Finset.exists_mem_eq_inf S hS f
  rw [h]
  rcases le_total z (f e) with hz | hez
  · exact Or.inl (min_eq_left hz).symm
  · exact Or.inr ⟨e, he, (min_eq_right hez).symm⟩

private theorem join_le (W : ℕ → ℕ → α)
    (tri : ∀ i a l, 1 ≤ a → 1 ≤ l → W i (a + l) ≤ W i a + W (i + a) l)
    {i k e : ℕ} (hik : i < k) (hke : k < e) : W i (e - i) ≤ W i (k - i) + W k (e - k) := by
  have h := tri i (k - i) (e - k) (by omega) (by omega)
  rwa [show k - i + (e - k) = e - i by omega, show i + (k - i) = k by omega] at h

/-- For a closed-pair table `V` over a linearly ordered additive commutative monoid with top,
let `i < k < j` be natural positions with `[k,j]` not a W-candidate. Either leaving `j`
unpaired costs no more than the dense split `W(i,k-1) + W(k,j)`, or some W-candidate `[e,j]`
with `e > k` gives a closed split costing no more than that dense split.
Source: Will and Jabbari (2016), proof of Lemma 1 (regrouping); this witness for each discarded
split, not just an optimal split, is derived here. -/
theorem wSplit_replacement (V : ℕ → ℕ → α) {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hn : ¬ IsWCandidate V k (j + 1 - k)) :
    let x := extW V i (k - i) + extW V k (j + 1 - k)
    extW V i (j - i) ≤ x ∨ ∃ e ∈ wCandidateStarts V j, k < e ∧
      extW V i (e - i) + V e (j + 1 - e) ≤ x := by
  dsimp only
  rw [extW_eq V k (j + 1 - k), ite_eq_right (by omega), min_eq_left (not_lt.mp hn)]
  have h := min_inf_cases (extW V k (j - k)) ((wCandidateStarts V j).filter (k < ·))
    (fun e => extW V k (e - k) + V e (j + 1 - e))
  rw [wCandidateStarts_min V k j hkj] at h
  rcases h with h | ⟨e, he, h⟩
  · left
    rw [← h]
    exact join_le _ (extW_le_add V) hik hkj
  · obtain ⟨hs, hke⟩ := Finset.mem_filter.mp he
    refine Or.inr ⟨e, hs, hke, ?_⟩
    rw [← h, ← add_assoc]
    exact add_le_add (join_le _ (extW_le_add V) hik hke) le_rfl

-- For the multiloop proof keep the start lower bound as the leftmost unpaired bases are peeled.
private def Covered (z : α) (S : Finset ℕ) (f : ℕ → α) (lo : ℕ) (x : α) : Prop :=
  z ≤ x ∨ ∃ e ∈ S, lo ≤ e ∧ f e ≤ x

private theorem covered_mono {z x y : α} {S : Finset ℕ} {f : ℕ → α} {k e : ℕ}
    (h : Covered z S f e x) (hke : k ≤ e) (hxy : x ≤ y) : Covered z S f k y := by
  rcases h with h | ⟨u, hu, heu, h⟩
  · exact Or.inl (h.trans hxy)
  · exact Or.inr ⟨u, hu, hke.trans heu, h.trans hxy⟩

private theorem covered_min {z p x y : α} {S : Finset ℕ} {f : ℕ → α} {k : ℕ}
    (hx : Covered z S f k (p + x)) (hy : Covered z S f k (p + y)) :
    Covered z S f k (p + min x y) := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private theorem two_le_cut (V : ℕ → ℕ → α) (b c : α) {i k j : ℕ} (hik : i < k) (hkj : k < j) :
    fragWM2 V b c i (j - i) ≤ fragWM V b c i (k - i) + fragWM V b c k (j - k) := by
  unfold fragWM2
  let a : Fin (j - i) := ⟨k - i, by omega⟩
  refine (Finset.inf_le (Finset.mem_univ a)).trans_eq ?_
  dsimp only [a]
  rw [ite_eq_left (by omega), show i + (k - i) = k by omega,
    show j - i - (k - i) = j - k by omega]

private theorem wmCover (V : ℕ → ℕ → α) (b c : α) (i j k : ℕ) (hik : i < k) (hkj : k ≤ j) :
    Covered (fragWM2 V b c i (j - i) + c) (wmCandidateStarts V b c j)
      (fun e => fragWM V b c i (e - i) + (V e (j + 1 - e) + b)) k
      (fragWM V b c i (k - i) + fragWM V b c k (j + 1 - k)) := by
  rcases hkj.eq_or_lt with rfl | hkj
  · left
    rw [show k + 1 - k = 1 by omega, fragWM_eq V b c k 1, ite_eq_left le_rfl, add_top]
    exact le_top
  rw [fragWM_eq V b c k (j + 1 - k), ite_eq_right (by omega)]
  by_cases hc : IsWMCandidate V b c k (j + 1 - k)
  · rw [min_eq_left hc.le]
    exact Or.inr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkj, hc⟩, le_rfl, le_rfl⟩
  rw [min_eq_right (not_lt.mp hc), fragWMp, ite_eq_right (by omega)]
  apply covered_min
  · -- Move a left-unpaired base from the suffix to the prefix at the same price.
    apply covered_mono (wmCover V b c i j (k + 1) (by omega) (by omega)) (by omega)
    have hp : fragWM V b c i (k + 1 - i) ≤ fragWM V b c i (k - i) + c := by
      rw [fragWM, ite_eq_right (by omega), show k + 1 - i - 1 = k - i by omega]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [show j + 1 - (k + 1) = j + 1 - k - 1 by omega]
    exact (add_le_add hp le_rfl).trans_eq (by ac_rfl)
  apply covered_min
  · -- A right-unpaired base is already covered by the fallback.
    left
    rw [show j + 1 - k - 1 = j - k by omega, ← add_assoc]
    exact add_le_add (two_le_cut V b c hik hkj) le_rfl
  · -- A further split strictly shortens the suffix. Join its left part to the prefix.
    let n := j + 1 - k
    have hS : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by dsimp [n]; omega⟩, Finset.mem_univ _⟩
    obtain ⟨a, -, h⟩ := Finset.exists_mem_eq_inf _ hS fun d : Fin n =>
      if 1 ≤ d.val then fragWM V b c k d.val + fragWM V b c (k + d.val) (n - d.val) else ⊤
    rw [show fragWM2 V b c k (j + 1 - k) = _ from h]
    split_ifs with ha
    · have ht := a.isLt
      change a.val < j + 1 - k at ht
      apply covered_mono (wmCover V b c i j (k + a.val) (by omega) (by omega)) (by omega)
      have hp := fragWM_le_add V b c i (k - i) a.val (by omega) ha
      rw [show i + (k - i) = k by omega, show k - i + a.val = k + a.val - i by omega] at hp
      rw [show j + 1 - (k + a.val) = n - a.val by dsimp [n]; omega, ← add_assoc]
      exact add_le_add hp le_rfl
    · left
      rw [add_top]
      exact le_top
termination_by j - k
decreasing_by all_goals omega

/-- For a closed-pair table `V` and penalties `b,c` in a linearly ordered additive commutative
monoid with top, let `i < k < j` be natural positions with `[k,j]` not a WM-candidate. Either
`WM²(i,j-1) + c` costs no more than the dense split `WM(i,k-1) + WM(k,j)`, or some WM-candidate
`[e,j]` with `e > k` gives a split costing no more, charging `b` for that last branch.
Source: Will and Jabbari (2016), proof of Lemma 1; the explicit replacement witness for each
discarded split is derived here using the fragment triangle inequality. -/
theorem wmSplit_replacement (V : ℕ → ℕ → α) (b c : α) {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hn : ¬ IsWMCandidate V b c k (j + 1 - k)) :
    let x := fragWM V b c i (k - i) + fragWM V b c k (j + 1 - k)
    fragWM2 V b c i (j - i) + c ≤ x ∨ ∃ e ∈ wmCandidateStarts V b c j, k < e ∧
      fragWM V b c i (e - i) + (V e (j + 1 - e) + b) ≤ x := by
  rcases wmCover V b c i j k hik hkj.le with h | ⟨e, he, hke, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨e, he, lt_of_le_of_ne hke ?_, h⟩
    rintro rfl
    exact hn (Finset.mem_filter.mp he).2

end Domains.Biology.Bioinformatics.CandidateSparsificationMFE
