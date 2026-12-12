/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CanonicalSheffieldFKG

/-!
# Diagonal limits of boundary-connection probabilities

The probability that the root (or a finite set) is joined to the boundary of the buffered box of
radius `n`, computed under the wired measure on that same box, converges to the percolation
probability as `n → ∞`.

## i. Overview

Two monotonicities drive the argument: the boundary-connection event shrinks as the box grows,
and for `q ≥ 1` the wired measure of a fixed increasing cylinder decreases as the volume grows
(comparison of boundary conditions). The diagonal sequence is therefore antitone and has a limit
`L`. Comparing with the fixed-cylinder limits under the infinite-volume wired measure, and using
continuity from above for the decreasing cylinders, identifies `L` with the percolation
probability (for the root) or with the probability that the set meets an infinite cluster.
All results are unconditional (only `0 < p < 1`, `1 ≤ q`, and finiteness of the set).

## ii. Key results

- `PeriodicGraph.wiredBufferedRootBoundary_diag_tendsto` : the diagonal root-to-boundary
  probabilities converge to `θ(p, q)`.
- `PeriodicGraph.wiredBufferedSetBoundary_diag_tendsto` : the diagonal set-to-boundary
  probabilities converge to the probability that the set meets an infinite cluster.

## iii. Table of contents

- A. Root-to-boundary connections
- B. Set-to-boundary connections

## iv. References

- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Chapter 4.
-/

@[expose] public section

open Filter MeasureTheory Set SimpleGraph Topology

namespace StatMech.FK.PeriodicPlanar

variable {V : Type*} [DecidableEq V] [Countable V]

/-! ## A. Root-to-boundary connections -/

lemma PeriodicGraph.wiredBufferedRootBoundary_diag_antitone
    (P : PeriodicGraph V) {p q : Real}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q) :
    Antitone (fun n =>
      (P.wiredBufferedMeasure n hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 V))).real
        (P.bufferedCylinder n (P.bufferedRootBoundaryEvent n))) := by
  apply antitone_nat_of_succ_le
  intro n
  calc
    (P.wiredBufferedMeasure (n + 1) hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 V))).real
        (P.bufferedCylinder (n + 1) (P.bufferedRootBoundaryEvent (n + 1)))
      <= (P.wiredBufferedMeasure (n + 1) hp hp1 (zero_lt_one.trans_le hq) :
          Measure (ConfigSpace (Sym2 V))).real
          (P.bufferedCylinder n (P.bufferedRootBoundaryEvent n)) :=
        measureReal_mono (P.bufferedRootBoundaryCylinder_antitone
          (Nat.le_succ n))
    _ <= (P.wiredBufferedMeasure n hp hp1 (zero_lt_one.trans_le hq) :
          Measure (ConfigSpace (Sym2 V))).real
          (P.bufferedCylinder n (P.bufferedRootBoundaryEvent n)) :=
        P.wiredBufferedMeasure_step_cylinder (le_refl n) hp hp1 hq
          (P.bufferedRootBoundaryEvent_isIncreasing n)

/-- Sandwich for a diagonal sequence: let `g m k ≥ 0` be such that `m ↦ g m k` is antitone on
`m ≥ k` and tends to `b k`, and `k ↦ g m k` is antitone for every `m`. If `b k → t`, then the
diagonal `g n n` also tends to `t`. -/
private lemma tendsto_diag_of_antitone_sandwich (g : ℕ → ℕ → ℝ) (b : ℕ → ℝ) {t : ℝ}
    (hg0 : ∀ m k, 0 ≤ g m k) (hstep : ∀ k m, k ≤ m → g (m + 1) k ≤ g m k)
    (hcyl : ∀ m k k', k ≤ k' → g m k' ≤ g m k)
    (hlim : ∀ k, Tendsto (fun m => g m k) atTop (nhds (b k)))
    (hb : Tendsto b atTop (nhds t)) :
    Tendsto (fun n => g n n) atTop (nhds t) := by
  have hanti : Antitone (fun n => g n n) := antitone_nat_of_succ_le fun n =>
    (hcyl (n + 1) n (n + 1) n.le_succ).trans (hstep n n le_rfl)
  have hbdd : BddBelow (Set.range fun n => g n n) :=
    ⟨0, by rintro x ⟨n, rfl⟩; exact hg0 n n⟩
  let L := ⨅ n, g n n
  have halim : Tendsto (fun n => g n n) atTop (nhds L) := tendsto_atTop_ciInf hanti hbdd
  have hLb : ∀ k, L ≤ b k := fun k =>
    ge_of_tendsto (hlim k) ((eventually_ge_atTop k).mono fun n hkn =>
      (ciInf_le hbdd n).trans (hcyl n k n hkn))
  have hbg : ∀ k, b k ≤ g k k := fun k =>
    le_of_tendsto (hlim k) ((eventually_ge_atTop k).mono fun m hkm =>
      antitoneOn_nat_Ici_of_succ_le (f := fun m => g m k) (hstep k) (le_refl k) hkm hkm)
  rw [le_antisymm (ge_of_tendsto hb (Eventually.of_forall hLb))
    (le_of_tendsto_of_tendsto' hb halim hbg)] at halim
  exact halim

/-- For `0 < p < 1` and `q ≥ 1`, the wired probability on the buffered box of radius `n` that the
root reaches its boundary converges to the wired percolation probability `θ(p, q)`. -/
lemma PeriodicGraph.wiredBufferedRootBoundary_diag_tendsto
    (P : PeriodicGraph V) {p q : Real}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q) :
    Tendsto
      (fun n =>
        (P.wiredBufferedMeasure n hp hp1 (zero_lt_one.trans_le hq) :
          Measure (ConfigSpace (Sym2 V))).real
          (P.bufferedCylinder n (P.bufferedRootBoundaryEvent n)))
      atTop (nhds (P.wiredPercolationProbability p q)) := by
  let mu := fun n =>
    (P.wiredBufferedMeasure n hp hp1 (zero_lt_one.trans_le hq) :
      Measure (ConfigSpace (Sym2 V)))
  let nu :=
    (P.wiredBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) :
      Measure (ConfigSpace (Sym2 V)))
  let C := fun n => P.bufferedCylinder n (P.bufferedRootBoundaryEvent n)
  exact tendsto_diag_of_antitone_sandwich (fun m k => (mu m).real (C k))
    (fun k => nu.real (C k)) (fun _ _ => measureReal_nonneg)
    (fun k _ hkm => P.wiredBufferedMeasure_step_cylinder hkm hp hp1 hq
      (P.bufferedRootBoundaryEvent_isIncreasing k))
    (fun _ _ _ hkk' => measureReal_mono (P.bufferedRootBoundaryCylinder_antitone hkk'))
    (fun k => P.wiredBufferedMeasure_tendsto_cylinder k hp hp1 hq
      (P.bufferedRootBoundaryEvent_isIncreasing k))
    (P.bufferedRootBoundaryCylinder_real_tendsto hp hp1 (zero_lt_one.trans_le hq))

/-! ## B. Set-to-boundary connections -/

/-- For `0 < p < 1`, `q ≥ 1` and a finite set `S` inside the buffered box of radius `N`, the wired
probability on the box of radius `N + n` that `S` reaches its boundary converges to the
infinite-volume probability that `S` meets an infinite cluster. -/
lemma PeriodicGraph.wiredBufferedSetBoundary_diag_tendsto
    (P : PeriodicGraph V) (S : Set V) (hSfinite : S.Finite) (N : Nat)
    (hS : S ⊆ (P.orbitBox (P.bufferedRadius N) : Set V))
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q) :
    Tendsto
      (fun n =>
        (P.wiredBufferedMeasure (N + n) hp hp1
          (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 V))).real
          (P.bufferedCylinder (N + n)
            (P.bufferedSetBoundaryEvent S (N + n))))
      atTop
      (nhds ((P.wiredBufferedInfiniteVolume hp hp1
        (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 V))).real
          (P.setHitsInfinite S))) := by
  let mu := fun n =>
    (P.wiredBufferedMeasure n hp hp1 (zero_lt_one.trans_le hq) :
      Measure (ConfigSpace (Sym2 V)))
  let nu :=
    (P.wiredBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) :
      Measure (ConfigSpace (Sym2 V)))
  let C := fun n => P.bufferedCylinder n (P.bufferedSetBoundaryEvent S n)
  let b := fun n => nu.real (C (N + n))
  have hblim : Tendsto b atTop (nhds (nu.real (P.setHitsInfinite S))) := by
    have htend := tendsto_measure_iInter_atTop
      (μ := nu)
      (fun n =>
        (P.bufferedSetBoundaryCylinder_isClopen S (N + n)).1.nullMeasurableSet)
      (P.bufferedSetBoundaryCylinder_antitone_from S N hS)
      ⟨0, measure_ne_top nu _⟩
    rw [P.iInter_bufferedSetBoundaryCylinder S hSfinite N hS] at htend
    have hreal :=
      (ENNReal.tendsto_toReal (measure_ne_top nu (P.setHitsInfinite S))).comp htend
    exact hreal
  exact tendsto_diag_of_antitone_sandwich (fun m k => (mu (N + m)).real (C (N + k))) b
    (fun _ _ => measureReal_nonneg)
    (fun k m hkm => by
      simpa only [mu, C, Nat.add_assoc] using
        P.wiredBufferedMeasure_step_cylinder (Nat.add_le_add_left hkm N) hp hp1 hq
          (P.bufferedSetBoundaryEvent_isIncreasing S (N + k)))
    (fun _ _ _ hkk' =>
      measureReal_mono (P.bufferedSetBoundaryCylinder_antitone_from S N hS hkk'))
    (fun k => (P.wiredBufferedMeasure_tendsto_cylinder (N + k) hp hp1 hq
      (P.bufferedSetBoundaryEvent_isIncreasing S (N + k))).comp
        (tendsto_atTop_mono (fun m => Nat.le_add_left m N) tendsto_id))
    hblim

end StatMech.FK.PeriodicPlanar
