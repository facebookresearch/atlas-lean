/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTree
import CSLibExt.Computability.Machines.RealExpRAM

/-!
# Ranked probability at the root boundary

For `n ≥ 2` leaves the ranked probability sums the root-boundary masses over surviving
lineage counts, normalized by the number of ranked histories. Only counts at or above the
minimum-lineage cutoff contribute: below the cutoff every allocation path crosses a prefix
that fails the lineage-compatibility test, so its ordered waiting-time weight vanishes.

Source: T. Stadler and J. H. Degnan, “A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree”, Algorithms for Molecular Biology
7, 7 (2012), Theorems 1–3 (Eqs. 1–4), Corollaries 4–5, Eqs. 8–10, “An algorithm”,
Remark 6 and “Computing probabilities of unranked gene tree topologies”.
<https://doi.org/10.1186/1748-7188-7-7>
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

open Cslib.Computability
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Finset

variable {n : ℕ}

/-- Each block of partition `t` lies in a block of partition `t + 1` when `t + 1 < n`:
the step merges two blocks and keeps the rest. -/
private theorem exists_subset_mem_succ {n : ℕ} (h : RankedHistory n) {t : ℕ}
    (ht : t + 1 < n) (W : Finset (Fin n)) (hW : W ∈ (partitionsOf h).getD t ∅) :
    ∃ Z ∈ (partitionsOf h).getD (t + 1) ∅, W ⊆ Z := by
  obtain ⟨X, -, Y, -, -, hstep⟩ := partitionsOf_getD_succ h ht
  by_cases hWX : W = X
  · exact ⟨X ∪ Y, by rw [hstep]; exact Finset.mem_insert_self _ _,
      by rw [hWX]; exact Finset.subset_union_left⟩
  · by_cases hWY : W = Y
    · exact ⟨X ∪ Y, by rw [hstep]; exact Finset.mem_insert_self _ _,
        by rw [hWY]; exact Finset.subset_union_right⟩
    · refine ⟨W, ?_, Finset.Subset.rfl⟩
      rw [hstep, Finset.mem_insert]
      exact Or.inr (Finset.mem_erase.mpr ⟨hWY, Finset.mem_erase.mpr ⟨hWX, hW⟩⟩)

/-- Each block of partition `i` lies in a block of partition `r` when `i ≤ r` and `r < n`,
by iterating single steps. -/
private theorem exists_subset_mem_le {n : ℕ} (h : RankedHistory n) {i r : ℕ}
    (hir : i ≤ r) (hr : r < n) (W : Finset (Fin n))
    (hW : W ∈ (partitionsOf h).getD i ∅) :
    ∃ Z ∈ (partitionsOf h).getD r ∅, W ⊆ Z := by
  revert hr
  refine Nat.le_induction ?_ ?_ r hir
  · intro _
    exact ⟨W, hW, Finset.Subset.rfl⟩
  · intro r' _ ih hr'
    obtain ⟨Z', hZ', hsub⟩ := ih (by omega)
    obtain ⟨Z, hZ, hsub2⟩ := exists_subset_mem_succ h hr' Z' hZ'
    exact ⟨Z, hZ, Finset.Subset.trans hsub hsub2⟩

/-- Every leaf lies in some block of partition `t` when `t < n`: singletons at `t = 0`,
then single steps. -/
private theorem exists_mem_cover {n : ℕ} (h : RankedHistory n) {t : ℕ} (ht : t < n)
    (x : Fin n) : ∃ Z ∈ (partitionsOf h).getD t ∅, x ∈ Z := by
  revert ht
  induction t with
  | zero =>
    intro _
    refine ⟨{x}, ?_, Finset.mem_singleton_self x⟩
    rw [partitionsOf_getD_zero]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨Z, hZ, hxZ⟩ := ih (by omega)
    obtain ⟨Z', hZ', hsub⟩ := exists_subset_mem_succ h ht Z hZ
    exact ⟨Z', hZ', hsub hxZ⟩

/-- Every leaf lies in some block of the lineage list after `r` mergers when `r < n`. -/
private theorem exists_mem_blocksAfter_cover {n : ℕ} (h : RankedHistory n) {r : ℕ}
    (hr : r < n) (x : Fin n) : ∃ Z ∈ blocksAfter h r, x ∈ Z := by
  obtain ⟨Z, hZ, hxZ⟩ := exists_mem_cover h hr x
  have hEq : (partitionsOf h).getD r ∅ = (blocksAfter h r).toFinset := by
    simp [partitionsOf, blocksOf, hr]
  rw [hEq] at hZ
  exact ⟨Z, List.mem_toFinset.mp hZ, hxZ⟩

/-- Each block of the lineage list after `i` mergers lies in a block of the list after `r`
mergers when `i ≤ r` and `r < n`. -/
private theorem refine_blocksAfter {n : ℕ} (h : RankedHistory n) {i r : ℕ} (hir : i ≤ r)
    (hr : r < n) (W : Finset (Fin n)) (hW : W ∈ blocksAfter h i) :
    ∃ Z ∈ blocksAfter h r, W ⊆ Z := by
  have hi : i < n := by omega
  have hEq : (partitionsOf h).getD i ∅ = (blocksAfter h i).toFinset := by
    simp [partitionsOf, blocksOf, hi]
  have hWi : W ∈ (partitionsOf h).getD i ∅ := by
    rw [hEq]
    exact List.mem_toFinset.mpr hW
  obtain ⟨Z, hZ, hsub⟩ := exists_subset_mem_le h hir hr W hWi
  refine ⟨Z, ?_, hsub⟩
  have hEq : (partitionsOf h).getD r ∅ = (blocksAfter h r).toFinset := by
    simp [partitionsOf, blocksOf, hr]
  rw [hEq] at hZ
  exact List.mem_toFinset.mp hZ

/-- Lineage compatibility passes from a finer population list to a coarser one covering it:
if every block of `P` lies in a block of `Q` and the length-`a` prefix fits `P`, then it
fits `Q`. -/
private theorem fits_of_refine {n : ℕ} {G : RankedHistory n} {P Q : List (Finset (Fin n))}
    {a : ℕ} (href : ∀ W ∈ P, ∃ Z ∈ Q, W ⊆ Z) (h : fits P G a = true) :
    fits Q G a = true := by
  simp only [fits, List.all_eq_true] at h ⊢
  intro B hB
  obtain ⟨W, hW, hBW⟩ := List.any_eq_true.mp (h B hB)
  obtain ⟨Z, hZ, hWZ⟩ := href W hW
  exact List.any_eq_true.mpr
    ⟨Z, hZ, decide_eq_true (Finset.Subset.trans (of_decide_eq_true hBW) hWZ)⟩

/-- The empty prefix fits any lineage list after `r` mergers with `r < n` when `2 ≤ n`:
singletons lie in covering blocks. -/
private theorem fits_blocksAfter_zero {n : ℕ} (G h : RankedHistory n) {r : ℕ}
    (hn : 2 ≤ n) (hr : r < n) : fits (blocksAfter h r) G 0 = true := by
  simp only [fits, List.all_eq_true]
  intro B hB
  have h0 : 0 < n := by omega
  have hEq : (partitionsOf G).getD 0 ∅ = (blocksAfter G 0).toFinset := by
    simp [partitionsOf, blocksOf, h0]
  have hB0 : B ∈ (partitionsOf G).getD 0 ∅ := by
    rw [hEq]
    exact List.mem_toFinset.mpr hB
  rw [partitionsOf_getD_zero] at hB0
  obtain ⟨x, -, hfx⟩ := Finset.mem_image.mp hB0
  have hBx : B = {x} := hfx.symm
  subst hBx
  obtain ⟨Z, hZ, hxZ⟩ := exists_mem_blocksAfter_cover h hr x
  exact List.any_eq_true.mpr ⟨Z, hZ, decide_eq_true (Finset.singleton_subset_iff.mpr hxZ)⟩

/-- The ordered waiting-time weight with `m` prescribed mergers vanishes when some prefix
strictly between the start and the end fails compatibility. -/
private theorem intervalMass_eq_zero_of_not_fits {n : ℕ} (P : List (Finset (Fin n)))
    (G : RankedHistory n) {q m : ℕ} {t : ℝ}
    (h : ∃ j, 1 ≤ j ∧ j ≤ m ∧ fits P G (q + j) = false) :
    intervalMass P G q m t = 0 := by
  revert q t h
  induction m with
  | zero =>
    intro q t h
    obtain ⟨j, hj1, hj2, -⟩ := h
    exact absurd hj2 (by omega)
  | succ m ih =>
    intro q t h
    obtain ⟨j, hj1, hjm, hjf⟩ := h
    by_cases hj : j = 1
    · subst hj
      simp only [intervalMass]
      have hnc : ¬(q < n - 1 ∧ fits P G (q + 1)) := fun hc => by
        have htrue : fits P G (q + 1) = true := hc.2
        rw [hjf] at htrue
        exact Bool.false_ne_true htrue
      rw [ite_eq_right hnc]
    · simp only [intervalMass]
      by_cases hc : q < n - 1 ∧ fits P G (q + 1)
      · rw [ite_eq_left hc]
        have h0 : ∀ u : ℝ, intervalMass P G (q + 1) m (t - u) = 0 := fun u =>
          ih (q := q + 1) (t := t - u)
            ⟨j - 1, by omega, by omega, by
              have e : q + 1 + (j - 1) = q + j := by omega
              rwa [e]⟩
        simp only [h0, mul_zero]
        exact intervalIntegral.integral_zero
      · rw [ite_eq_right hc]

/-- An allocation sum vanishes when every terminal count with nonzero payoff fails
compatibility with the final populations, every epoch refines those populations, and the
starting prefix is compatible. -/
private theorem pathSum_eq_zero_of_infeasible {n : ℕ} (G : RankedHistory n) (K : ℕ → ℝ)
    (es : List (List (Finset (Fin n)) × ℝ)) {q : ℕ} (Pstar : List (Finset (Fin n)))
    (hK : ∀ a, K a ≠ 0 → fits Pstar G a = false)
    (href : ∀ e ∈ es, ∀ W ∈ e.1, ∃ Z ∈ Pstar, W ⊆ Z)
    (hq : fits Pstar G q = true) :
    pathSum G K es q = 0 := by
  revert q href hq
  induction es with
  | nil =>
    intro q _ hq
    simp only [pathSum]
    by_contra hne
    rw [hK q hne] at hq
    exact Bool.false_ne_true hq
  | cons e tail ih =>
    intro q href hq
    obtain ⟨P, t⟩ := e
    simp only [pathSum]
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases hfit : fits Pstar G (q + m) = true
    · have hz : pathSum G K tail (q + m) = 0 :=
        ih (q := q + m) (fun e' he' => href e' (List.mem_cons_of_mem _ he')) hfit
      rw [hz, mul_zero]
    · have hm1 : 1 ≤ m := by
        by_contra hcon
        have hm0 : m = 0 := by omega
        subst hm0
        rw [Nat.add_zero] at hfit
        exact absurd hq hfit
      have hPf : fits P G (q + m) = false := by
        by_contra hcon
        have htrue : fits P G (q + m) = true := by
          cases hEq : fits P G (q + m) <;> simp_all
        have hrefP : ∀ W ∈ P, ∃ Z ∈ Pstar, W ⊆ Z := href (P, t) (by simp)
        exact hfit (fits_of_refine hrefP htrue)
      have hI : intervalMass P G q m t = 0 :=
        intervalMass_eq_zero_of_not_fits P G ⟨m, hm1, le_refl m, hPf⟩
      rw [hI, zero_mul]

/-- The lineage cutoff is at least one for `2 ≤ n`: the maximal compatible prefix is
below `n`. -/
private theorem one_le_minimumLineages {n : ℕ} (S : DatedTree n) (G : RankedHistory n)
    {r : ℕ} (hn : 2 ≤ n) : 1 ≤ minimumLineages S G r := by
  simp only [minimumLineages]
  have hsup : ((range n).filter fun q => fits (blocksAfter S.history r) G q).sup id ≤
      n - 1 := by
    apply Finset.sup_le
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqmem, -⟩ := hq
    rw [Finset.mem_range] at hqmem
    change q ≤ n - 1
    omega
  omega

/-- The root-boundary mass vanishes below the cutoff for `2 ≤ n`: a surviving count `ℓ`
with `1 ≤ ℓ` below the cutoff forces an incompatible terminal prefix. -/
private theorem boundaryMass_eq_zero_of_lt {n : ℕ} (S : DatedTree n) (G : RankedHistory n)
    (hn : 2 ≤ n) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hlt : ℓ < minimumLineages S G (n - 2)) :
    boundaryMass S G (n - 2) ℓ = 0 := by
  have hlen : ((List.finRange (n - 2)).map (epoch S)).length = n - 2 := by simp
  simp only [boundaryMass, List.take_of_length_le hlen.le]
  refine pathSum_eq_zero_of_infeasible G _ _ (blocksAfter S.history (n - 2)) ?hK ?href ?hq
  · intro a ha
    have hna : n - a = ℓ := by
      by_contra hc
      simp [hc] at ha
    have ha_lt : a < n := by omega
    have hsup_lt : ((range n).filter fun q =>
        fits (blocksAfter S.history (n - 2)) G q).sup id < a := by
      by_contra hcon
      push Not at hcon
      have hle := Nat.sub_le_sub_left hcon n
      simp only [minimumLineages] at hlt
      omega
    by_contra hcon
    have htrue : fits (blocksAfter S.history (n - 2)) G a = true := by
      cases hEq : fits (blocksAfter S.history (n - 2)) G a <;> simp_all
    have hmem : a ∈ (range n).filter
        (fun q => fits (blocksAfter S.history (n - 2)) G q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, htrue⟩
    have hle : id a ≤ ((range n).filter fun q =>
        fits (blocksAfter S.history (n - 2)) G q).sup id := Finset.le_sup hmem
    have hid : id a = a := rfl
    omega
  · intro e he W hW
    rw [List.mem_map] at he
    obtain ⟨e', -, rfl⟩ := he
    exact refine_blocksAfter S.history (by have := e'.isLt; omega) (by omega) W hW
  · exact fits_blocksAfter_zero G S.history hn (by omega)

/-- For $n\ge2$ leaves the ranked probability is
$P(G\mid S)=\sum_{\ell=g_{n-2}}^n B_{n-2}(\ell)/H_\ell$ (Theorem 1), where $B$ is the
mass of the prescribed prefix at the root boundary and $g$ its minimum-lineage cutoff.
The divisor $H_\ell=\ell!(\ell-1)!/2^{\ell-1}$ counts complete pair-merger histories of
$\ell$ surviving lineages, not unranked topologies. -/
public theorem rankedProbability_root (S : DatedTree n) (G : RankedHistory n) (hn : 2 ≤ n) :
    rankedProbability S G = ∑ ℓ ∈ Icc (minimumLineages S G (n - 2)) n,
      boundaryMass S G (n - 2) ℓ / (Fintype.card (RankedHistory ℓ) : ℝ) := by
  rw [rankedProbability_root_all S G (by omega)]
  symm
  have hsub : Icc (minimumLineages S G (n - 2)) n ⊆ Icc 1 n :=
    Finset.Icc_subset_Icc (one_le_minimumLineages S G hn) le_rfl
  refine Finset.sum_subset hsub ?_
  intro x hx hxI
  rw [Finset.mem_Icc] at hx hxI
  have hxlt : x < minimumLineages S G (n - 2) := by
    by_contra hcon
    push Not at hcon
    exact hxI ⟨hcon, hx.2⟩
  rw [boundaryMass_eq_zero_of_lt S G hn hx.1 hxlt, zero_div]

end Domains.Biology.PopulationGenetics.RankedGeneTree
