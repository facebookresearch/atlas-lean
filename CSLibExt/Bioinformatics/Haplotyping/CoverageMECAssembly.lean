/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECMasks
import Mathlib.Tactic.Set

/-!
# The coverage recurrence over bit masks

With sorted coverage lists, a group of the rows covering site `j` is a bit mask below
`2 ^ (rows j).length`. This file states the least prefix costs and the marginals over masks
(`maskCost`), the keys under which the marginal of site `i` is looked up from site `j`
(`projKey`, `restrKey`), and the consistency of masks along a chain of back pointers, from which
one grouping realizes every chosen mask.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC

variable {m n : ℕ} {M : FragmentMatrix m n} {rows : Fin n → List (Fin m)}

theorem IndexedCoverage.nodup (h : IndexedCoverage M rows) (j : Fin n) : (rows j).Nodup :=
  (h j).1.imp ne_of_lt

theorem IndexedCoverage.toFinset_eq (h : IndexedCoverage M rows) (j : Fin n) :
    (rows j).toFinset = coveringRows M j := by
  ext r
  rw [List.mem_toFinset, (h j).2 r]

theorem IndexedCoverage.length_eq (h : IndexedCoverage M rows) (j : Fin n) :
    (rows j).length = (coveringRows M j).card := by
  rw [← h.toFinset_eq j, List.toFinset_card_of_nodup (h.nodup j)]

theorem IndexedCoverage.maskSet_subset' (h : IndexedCoverage M rows) (j : Fin n) (P : ℕ) :
    maskSet (rows j) P ⊆ coveringRows M j := by
  rw [← h.toFinset_eq j]
  exact maskSet_subset _ _

variable (M rows)

-- The least prefix cost at site `j` of the group with mask `P`.
noncomputable def maskCost (j : Fin n) (P : ℕ) : ℕ := mecPrefix M j (maskSet (rows j) P)

-- The key at site `j` of the mask `P'` of site `j'`: its rows covering `j`.
def projKey (j' j : Fin n) (P' : ℕ) : ℕ := setMask (rows j) (maskSet (rows j') P')

-- The key at site `j` of the mask `P` of site `j`: its rows covering `j'`.
def restrKey (j' j : Fin n) (P : ℕ) : ℕ :=
  setMask (rows j) (maskSet (rows j) P ∩ (rows j').toFinset)

variable {M rows}

theorem maskCost_first (h : IndexedCoverage M rows) {i : Fin n} (hi : i.val = 0) (P : ℕ) :
    maskCost M rows i P = columnCost M i (maskSet (rows i) P) :=
  mecPrefix_first M hi (h.maskSet_subset' i P)

theorem maskCost_succ (h : IndexedCoverage M rows) {i j : Fin n} (hij : j.val = i.val + 1)
    (P : ℕ) :
    maskCost M rows j P = columnCost M j (maskSet (rows j) P) +
      marginal M i j (maskSet (rows j) P ∩ coveringRows M i) :=
  mecPrefix_succ M hij (h.maskSet_subset' j P)

-- Equal keys mean equal shared rows.
theorem projKey_eq_restrKey_iff (h : IndexedCoverage M rows) {i j : Fin n} {P P' : ℕ} :
    projKey rows i j P' = restrKey rows i j P ↔
      maskSet (rows i) P' ∩ coveringRows M j = maskSet (rows j) P ∩ coveringRows M i := by
  rw [projKey, restrKey, setMask_eq_iff, h.toFinset_eq, h.toFinset_eq]
  have hs : maskSet (rows j) P ⊆ coveringRows M j := h.maskSet_subset' j P
  constructor
  · intro e
    rw [e, Finset.inter_assoc, Finset.inter_comm (coveringRows M i), ← Finset.inter_assoc,
      Finset.inter_eq_left.mpr hs]
  · intro e
    rw [e, Finset.inter_assoc, Finset.inter_comm (coveringRows M i), ← Finset.inter_assoc,
      Finset.inter_eq_left.mpr hs]

theorem marginal_le_maskCost (h : IndexedCoverage M rows) {i j : Fin n} {P P0 : ℕ}
    (hk : projKey rows i j P0 = restrKey rows i j P) :
    marginal M i j (maskSet (rows j) P ∩ coveringRows M i) ≤ maskCost M rows i P0 :=
  Nat.sInf_le ⟨maskSet (rows i) P0, h.maskSet_subset' i P0,
    (projKey_eq_restrKey_iff h).mp hk, rfl⟩

theorem exists_maskCost_eq_marginal (h : IndexedCoverage M rows) {i j : Fin n} (P : ℕ)
    (_hsub : maskSet (rows j) P ∩ coveringRows M i ⊆ coveringRows M i) :
    ∃ Ps < 2 ^ (rows i).length, projKey rows i j Ps = restrKey rows i j P ∧
      maskCost M rows i Ps = marginal M i j (maskSet (rows j) P ∩ coveringRows M i) := by
  obtain ⟨P', hP'i, hP'j, hc⟩ := Nat.sInf_mem (marginal_nonempty M (i := i) (j := j)
    (Q := maskSet (rows j) P ∩ coveringRows M i) Finset.inter_subset_right
    (Finset.inter_subset_left.trans (h.maskSet_subset' j P)))
  have hms : maskSet (rows i) (setMask (rows i) P') = P' := by
    rw [maskSet_setMask, h.toFinset_eq, Finset.inter_eq_left.mpr hP'i]
  refine ⟨setMask (rows i) P', setMask_lt _ _, ?_, ?_⟩
  · rw [projKey_eq_restrKey_iff h, hms]
    exact hP'j
  · rw [maskCost, hms]
    exact hc

/-! ### Consistent masks along the sites -/

-- Masks at all sites that agree on the rows adjacent sites share.
def Consistent (rows : Fin n → List (Fin m)) (Q : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → projKey rows i j (Q i) = restrKey rows i j (Q j)

theorem Consistent.mem_iff (h : IndexedCoverage M rows) {Q : Fin n → ℕ}
    (hQ : Consistent rows Q) {r : Fin m} :
    ∀ (k : ℕ) (a b : Fin n), b.val = a.val + k → r ∈ coveringRows M a →
      r ∈ coveringRows M b → (r ∈ maskSet (rows a) (Q a) ↔ r ∈ maskSet (rows b) (Q b)) := by
  intro k
  induction k with
  | zero =>
    intro a b hab _ _
    rw [show b = a from Fin.ext (by omega)]
  | succ k ih =>
    intro a b hab ha hb
    have hc : a.val + 1 < n := by have := b.isLt; omega
    set c : Fin n := ⟨a.val + 1, hc⟩
    have hac : a ≤ c := by rw [Fin.le_iff_val_le_val]; simp [c]
    have hcb : c ≤ b := by rw [Fin.le_iff_val_le_val]; simp [c]; omega
    have hrc : r ∈ coveringRows M c := mem_coveringRows_between M ha hb hac hcb
    have e := (projKey_eq_restrKey_iff h).mp (hQ a c rfl)
    have step : r ∈ maskSet (rows a) (Q a) ↔ r ∈ maskSet (rows c) (Q c) := by
      have h1 : r ∈ maskSet (rows a) (Q a) ↔ r ∈ maskSet (rows a) (Q a) ∩ coveringRows M c := by
        simp [hrc]
      have h2 : r ∈ maskSet (rows c) (Q c) ↔ r ∈ maskSet (rows c) (Q c) ∩ coveringRows M a := by
        simp [ha]
      rw [h1, h2, e]
    rw [step]
    exact ih c b (by simp [c]; omega) hrc hb

theorem Consistent.mem_iff' (h : IndexedCoverage M rows) {Q : Fin n → ℕ}
    (hQ : Consistent rows Q) {r : Fin m} {a b : Fin n} (ha : r ∈ coveringRows M a)
    (hb : r ∈ coveringRows M b) :
    r ∈ maskSet (rows a) (Q a) ↔ r ∈ maskSet (rows b) (Q b) := by
  rcases le_total a.val b.val with hab | hab
  · exact hQ.mem_iff h (b.val - a.val) a b (by omega) ha hb
  · exact (hQ.mem_iff h (a.val - b.val) b a (by omega) hb ha).symm

end Cslib.Bioinformatics.Haplotyping.CoverageMEC
