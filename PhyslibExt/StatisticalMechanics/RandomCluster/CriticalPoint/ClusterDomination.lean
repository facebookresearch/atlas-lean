/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ClusterMoments
public import MathlibExt.Probability.Percolation.SurfaceReassembly
public import MathlibExt.Probability.Percolation.DctDifferential
public import MathlibExt.Probability.Percolation.InfiniteClusterCount

/-!
# Cluster radius and size tails below a finite-volume criterion

Geometric tails for the radius and the size of the origin cluster in Bernoulli percolation when the
finite-volume criterion `φ_p(S) < 1` holds.

## i. Overview

If `phi d p S < 1` for a finite set `S ∋ 0` inside a box, crossing probabilities decay exponentially
(`crossProb_exp_decay_of_phi_lt_one`, MathlibExt), hence geometrically. The cluster-size large event
is contained in the crossing event, so cluster size has a geometric tail too. Hence for every `d'`
the moment series `∑ n ^ d' ℙ_p(·)` of the radius and of the size of the origin cluster converge
(`clusterRadiusMoment_summable`, `clusterSizeMoment_summable`). All results assume only
`hphi : phi d p hp S < 1` for a finite set `S ∋ 0` inside the box of radius `L - 1`, `L ≥ 1`.

## ii. Key results

- `crossProb_geometricTail`: geometric tail of the crossing probability.
- `clusterSizeMoment_summable`: every moment series of the size of the origin cluster converges.

## iii. Table of contents

- A. Geometric tails
- B. Cluster radius
- C. Cluster size

## iv. References

* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016).
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal
open Set Filter Topology MeasureTheory

namespace StatMech

namespace BeffaraDC

open StatMech.Percolation StatMech.Lattice

variable {d : ℕ}

/-! ## A. Geometric tails -/

lemma geometricTail_of_expDecay {f : ℕ → ℝ} {C c : ℝ} (hc : 0 < c)
    (hf : ∀ n, f n ≤ C * Real.exp (-c * n)) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∀ n, f n ≤ C * r ^ n := by
  refine ⟨Real.exp (-c), Real.exp_pos _, ?_, fun n => ?_⟩
  · rw [Real.exp_lt_one_iff]; linarith
  · have hrw : Real.exp (-c * n) = Real.exp (-c) ^ n := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [← hrw]; exact hf n

lemma crossProb_geometricTail (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d))
    (hoS : origin d ∈ (S : Set (Site d))) (hphi : phi d p hp S < 1)
    (L : ℕ) (hL : 1 ≤ L) (hSbox : (S : Set (Site d)) ⊆ box d (L - 1)) :
    ∃ C, 0 < C ∧ ∃ r, 0 < r ∧ r < 1 ∧
      ∀ n, crossProb d p hp n ≤ C * r ^ n := by
  obtain ⟨c, hc, C, hC, hbound⟩ :=
    crossProb_exp_decay_of_phi_lt_one p hp S hoS hphi L hL hSbox
  obtain ⟨r, hr0, hr1, hgeo⟩ := geometricTail_of_expDecay hc hbound
  exact ⟨C, hC, r, hr0, hr1, hgeo⟩

/-! ## B. Cluster radius -/

/-- The cluster-domination data for the radius of the origin cluster in Bernoulli bond percolation
  with density `p`: the tail at `n` is the one-arm probability `crossProb d p hp n` that the origin
  is joined to a site outside the box of radius `n - 1`, and the constant and the rate `r < 1` are
  chosen from the geometric bound on this tail given by `φ_p(S) < 1`. -/
noncomputable def clusterRadiusDomination (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d))
    (hoS : origin d ∈ (S : Set (Site d))) (hphi : phi d p hp S < 1)
    (L : ℕ) (hL : 1 ≤ L) (hSbox : (S : Set (Site d)) ⊆ box d (L - 1)) :
    ClusterSizeDomination :=
  let h := crossProb_geometricTail p hp S hoS hphi L hL hSbox
  clusterSizeDomination_of_geometricTail (dist := fun n => crossProb d p hp n)
    (C := h.choose) (r := h.choose_spec.2.choose)
    (fun n => crossProb_nonneg d p hp n)
    h.choose_spec.2.choose_spec.1.le
    h.choose_spec.2.choose_spec.2.1
    h.choose_spec.2.choose_spec.2.2

@[simp] lemma clusterRadiusDomination_dist (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d))
    (hoS : origin d ∈ (S : Set (Site d))) (hphi : phi d p hp S < 1)
    (L : ℕ) (hL : 1 ≤ L) (hSbox : (S : Set (Site d)) ⊆ box d (L - 1)) :
    (clusterRadiusDomination p hp S hoS hphi L hL hSbox).dist
      = fun n => crossProb d p hp n := rfl

lemma clusterRadiusMoment_summable (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d))
    (hoS : origin d ∈ (S : Set (Site d))) (hphi : phi d p hp S < 1)
    (L : ℕ) (hL : 1 ≤ L) (hSbox : (S : Set (Site d)) ⊆ box d (L - 1)) (d' : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ d' * crossProb d p hp n) :=
  (clusterRadiusDomination p hp S hoS hphi L hL hSbox).summand_summable d'

lemma clusterRadiusMoment_nonneg (p : ℝ≥0) (hp : p ≤ 1) (d' : ℕ) :
    0 ≤ clusterMoment (fun n => crossProb d p hp n) d' :=
  clusterMoment_nonneg (fun n => crossProb_nonneg d p hp n) d'

/-! ## C. Cluster size -/

lemma crossingEvent_eq_cluster_not_subset (n : ℕ)
    (ω : ConfigSpace (Sym2 (Site d))) :
    ω ∈ crossingEvent d n ↔ ¬ (cluster d ω (origin d) ⊆ box d (n - 1)) := by
  rw [mem_crossingEvent]
  constructor
  · rintro ⟨v, hconn, hv⟩ hsub
    exact hv (hsub hconn)
  · intro h
    rw [Set.not_subset] at h
    obtain ⟨v, hv, hvb⟩ := h
    exact ⟨v, hv, hvb⟩

lemma cluster_finite_card_le_of_subset {m : ℕ} (ω : ConfigSpace (Sym2 (Site d)))
    (hsub : cluster d ω (origin d) ⊆ box d m) :
    ∃ hfin : (cluster d ω (origin d)).Finite, hfin.toFinset.card ≤ (boxFinset d m).card := by
  refine ⟨(box_finite d m).subset hsub, ?_⟩
  refine Finset.card_le_card (fun y hy => ?_)
  rw [Set.Finite.mem_toFinset] at hy
  rw [mem_boxFinset]
  exact hsub hy

lemma clusterSize_large_subset_crossing (n : ℕ) (ω : ConfigSpace (Sym2 (Site d)))
    (hsize : ¬ ∃ hfin : (cluster d ω (origin d)).Finite,
        hfin.toFinset.card ≤ (boxFinset d (n - 1)).card) :
    ω ∈ crossingEvent d n := by
  rw [crossingEvent_eq_cluster_not_subset]
  intro hsub
  exact hsize (cluster_finite_card_le_of_subset ω hsub)

lemma clusterSize_le_boxCard_of_finite (ω : ConfigSpace (Sym2 (Site d)))
    (hfin : (cluster d ω (origin d)).Finite) :
    ∃ m, hfin.toFinset.card ≤ (boxFinset d m).card := by
  obtain ⟨m, hm⟩ := finite_subset_box (cluster d ω (origin d)) hfin
  refine ⟨m, Finset.card_le_card (fun y hy => ?_)⟩
  rw [Set.Finite.mem_toFinset] at hy
  rw [mem_boxFinset]
  exact hm hy

/-- The event that the origin cluster is not a finite set of size at most the number of sites in the
  box of radius `n - 1`. -/
def clusterSizeLargeEvent (d n : ℕ) : Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | ¬ ∃ hfin : (cluster d ω (origin d)).Finite,
      hfin.toFinset.card ≤ (boxFinset d (n - 1)).card}

lemma clusterSizeLargeEvent_subset_crossing (n : ℕ) :
    clusterSizeLargeEvent d n ⊆ crossingEvent d n :=
  fun _ hω => clusterSize_large_subset_crossing n _ hω

lemma clusterSizeLargeProb_le_crossProb (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (clusterSizeLargeEvent d n)
      ≤ crossProb d p hp n :=
  measureReal_mono (clusterSizeLargeEvent_subset_crossing n) (measure_ne_top _ _)

lemma clusterSizeTail_geometricTail (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d))
    (hoS : origin d ∈ (S : Set (Site d))) (hphi : phi d p hp S < 1)
    (L : ℕ) (hL : 1 ≤ L) (hSbox : (S : Set (Site d)) ⊆ box d (L - 1)) :
    ∃ C, 0 < C ∧ ∃ r, 0 < r ∧ r < 1 ∧
      ∀ n, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
              (clusterSizeLargeEvent d n)
            ≤ C * r ^ n := by
  obtain ⟨C, hC, r, hr0, hr1, hgeo⟩ :=
    crossProb_geometricTail p hp S hoS hphi L hL hSbox
  refine ⟨C, hC, r, hr0, hr1, fun n => ?_⟩
  exact le_trans (clusterSizeLargeProb_le_crossProb p hp n) (hgeo n)

/-- The cluster-domination data for the size of the origin cluster in Bernoulli bond percolation
  with density `p`: the tail at `n` is the probability of `clusterSizeLargeEvent d n` (the origin
  cluster is not a finite set of at most as many sites as the box of radius `n - 1`), and the
  constant and the rate `r < 1` are chosen from the geometric bound on this tail given by
  `φ_p(S) < 1`. -/
noncomputable def clusterSizeDomination (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d))
    (hoS : origin d ∈ (S : Set (Site d))) (hphi : phi d p hp S < 1)
    (L : ℕ) (hL : 1 ≤ L) (hSbox : (S : Set (Site d)) ⊆ box d (L - 1)) :
    ClusterSizeDomination :=
  let h := clusterSizeTail_geometricTail p hp S hoS hphi L hL hSbox
  clusterSizeDomination_of_geometricTail
    (dist := fun n => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (clusterSizeLargeEvent d n))
    (C := h.choose) (r := h.choose_spec.2.choose)
    (fun _ => measureReal_nonneg)
    h.choose_spec.2.choose_spec.1.le
    h.choose_spec.2.choose_spec.2.1
    h.choose_spec.2.choose_spec.2.2

/-- Finite moments of the size of the origin cluster for Bernoulli bond percolation on `ℤ^d` with
  edge density `p`, below the finite-volume criterion: if `φ_p(S) < 1` (`phi d p hp S`) for a
  finite set `S` that contains the origin and lies in the box of radius `L - 1`, `L ≥ 1`, then for
  every `d'` the series `∑ₙ n ^ d' ℙ_p(clusterSizeLargeEvent d n)` converges, where
  `clusterSizeLargeEvent d n` is the event that the origin cluster is not a finite set of at most
  as many sites as the box of radius `n - 1`. -/
lemma clusterSizeMoment_summable (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d))
    (hoS : origin d ∈ (S : Set (Site d))) (hphi : phi d p hp S < 1)
    (L : ℕ) (hL : 1 ≤ L) (hSbox : (S : Set (Site d)) ⊆ box d (L - 1)) (d' : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ d' *
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (clusterSizeLargeEvent d n)) :=
  (clusterSizeDomination p hp S hoS hphi L hL hSbox).summand_summable d'

end BeffaraDC

end StatMech
