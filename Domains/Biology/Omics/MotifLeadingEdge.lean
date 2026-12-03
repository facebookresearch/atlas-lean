/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.MotifRecoveryEnrichment
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Leading-edge target selection on a recovery curve

For the bijective rankings of `G` genes by `N ≥ 2` motifs or tracks and the query set of
`Domains.Biology.Omics.MotifRecoveryEnrichment`, the background curve at a rank is the mean of
the `N` recovery curves there plus twice their standard deviation. The leading edge of a motif
is the smallest rank, up to a threshold, at which its recovery curve exceeds the background by
the most, and its predicted direct targets are the query genes ranked at or above it.

## Main results

* `leadingEdge`: the leading edge of a motif and its predicted direct targets.
* `leadingEdge_spec`: for `N ≥ 2` bijective rankings of `G` genes, a query set and a threshold
  `1 ≤ X_max ≤ G`, the predicted targets of a motif number its recovery at the leading edge;
  and, when the background is nondecreasing on the ranks `1, …, X_max`, the leading edge is
  rank `1` or a rank at which the recovery curve has just increased.

## References

* R. Janky, A. Verfaillie, H. Imrichová, B. Van de Sande, L. Standaert, V. Christiaens,
  G. Hulselmans, K. Herten, M. Naval Sanchez, D. Potier, D. Svetlichnyy, Z. Kalender Atak,
  M. Fiers, J.-C. Marine and S. Aerts,
  *iRegulon: from a gene list to a gene regulatory network using large motif and track
  collections*, PLoS Comput. Biol. **10** (2014), e1003731, Materials and Methods,
  “Detection of the target genes”, Figure 1B,
  [doi:10.1371/journal.pcbi.1003731](https://doi.org/10.1371/journal.pcbi.1003731).
-/

@[expose] public section

open scoped BigOperators

namespace Domains.Biology.Omics.MotifLeadingEdge

open Domains.Biology.Omics.MotifRecoveryEnrichment

variable {G N : ℕ}

open scoped Classical in
/-- **Leading-edge target selection on a recovery curve.** For `N ≥ 2` motifs or tracks,
`rank m` is a bijection from `G` genes to positions with one-based rank `1 + (rank m g).val`,
and `Q` is the query set. Write `r j x` for the recovery curve of `recoveryEnrichment`, the
number of query genes of rank at most `x` under `rank j`. The background at rank `x` is
`b x = r̄ x + 2 * s x`, where `r̄ x` and `s x` are the mean and the standard deviation of the
`N` values `r j x`, each with weight `1 / N`. For a rank threshold `1 ≤ X_max ≤ G`, the result
at motif `m` is the pair of:

* the leading edge `x*`, the smallest `x` with `1 ≤ x ≤ X_max` that maximizes `r m x - b x`;
* the predicted direct targets of `m`, the query genes of rank at most `x*`.

The source applies this to each motif reported as enriched; the construction does not use the
enrichment score and is defined here for every motif. See Janky et al., *iRegulon: from a gene
list to a gene regulatory network using large motif and track collections*, Materials and
Methods, “Detection of the target genes”, Figure 1B. -/
noncomputable def leadingEdge (rank : Fin N → Equiv.Perm (Fin G)) (Q : Finset (Fin G))
    (hN : 2 ≤ N) (Xmax : {X : ℕ // 1 ≤ X ∧ X ≤ G}) (m : Fin N) : ℕ × Finset (Fin G) :=
  let r (j : Fin N) (x : ℕ) : ℝ := ((recoveryEnrichment rank Q hN) j).1 x
  let b (x : ℕ) : ℝ := (𝔼 j, r j x) + 2 * Real.sqrt (𝔼 j, (r j x - 𝔼 k, r k x) ^ 2)
  have h : ∃ x ∈ Finset.Icc 1 Xmax.val, ∀ y ∈ Finset.Icc 1 Xmax.val,
      r m y - b y ≤ r m x - b x :=
    Finset.exists_max_image _ _ ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Xmax.2.1⟩⟩
  (Nat.find h, Q.filter fun g => (rank m g).val + 1 ≤ Nat.find h)

/-- **Leading edge at a jump of the recovery curve.** For `N ≥ 2` bijective rankings `rank` of
`G` genes, a query set `Q`, a rank threshold `1 ≤ X_max ≤ G` and a motif `m`, let `x*` be the
leading edge and `r`, `b` the recovery curves and the background of `leadingEdge`. Then:

* the predicted direct targets of `m` number `r m x*`;
* if `b` is nondecreasing on the ranks `1, …, X_max`, then `x* = 1` or `r m (x* - 1) < r m x*`.

The leading edge and the targets are those of Janky et al., *iRegulon: from a gene list to a
gene regulatory network using large motif and track collections*, Materials and Methods,
“Detection of the target genes”, Figure 1B. -/
theorem leadingEdge_spec (rank : Fin N → Equiv.Perm (Fin G)) (Q : Finset (Fin G))
    (hN : 2 ≤ N) (Xmax : {X : ℕ // 1 ≤ X ∧ X ≤ G}) (m : Fin N) :
    let r (j : Fin N) := ((recoveryEnrichment rank Q hN) j).1
    let b (x : ℕ) : ℝ := (𝔼 j, (r j x : ℝ)) +
      2 * Real.sqrt (𝔼 j, ((r j x : ℝ) - 𝔼 k, (r k x : ℝ)) ^ 2)
    let e := leadingEdge rank Q hN Xmax m
    e.2.card = r m e.1 ∧
      (MonotoneOn b (Set.Icc 1 Xmax.val) → e.1 = 1 ∨ r m (e.1 - 1) < r m e.1) := by
  intro r b e
  classical
  refine ⟨?_, fun hb => ?_⟩
  · change (Q.filter fun g => (rank m g).val + 1 ≤ e.1).card = r m e.1
    rw [Finset.card_filter]
    simp only [r, recoveryEnrichment_rec_eq_sum_indicator, Nat.add_one_le_iff]
  · let s (x : ℕ) : ℝ := r m x - b x
    have h : ∃ x ∈ Finset.Icc 1 Xmax.val, ∀ y ∈ Finset.Icc 1 Xmax.val, s y ≤ s x :=
      Finset.exists_max_image _ _ ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Xmax.2.1⟩⟩
    have he : e.1 = Nat.find h := rfl
    obtain ⟨hmem, hmax⟩ := Nat.find_spec h
    rw [← he, Finset.mem_Icc] at hmem
    simp only [← he] at hmax
    by_contra hcon
    obtain ⟨hne, hle⟩ := not_or.mp hcon
    have hprev : e.1 - 1 ∈ Finset.Icc 1 Xmax.val := Finset.mem_Icc.2 (by omega)
    refine Nat.find_min h (m := e.1 - 1) (by omega) ⟨hprev, fun y hy => (hmax y hy).trans ?_⟩
    have hbx : b (e.1 - 1) ≤ b e.1 :=
      hb (Set.mem_Icc.2 (by omega)) (Set.mem_Icc.2 hmem) (Nat.sub_le _ _)
    have hr : (r m e.1 : ℝ) ≤ r m (e.1 - 1) := by exact_mod_cast not_lt.mp hle
    simp only [s]
    linarith

end Domains.Biology.Omics.MotifLeadingEdge
