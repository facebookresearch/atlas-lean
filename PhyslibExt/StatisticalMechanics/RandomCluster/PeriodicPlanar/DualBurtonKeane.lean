/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.BurtonKeaneUniqueness

/-!
# Burton–Keane uniqueness for the primal and dual infinite clusters

Under the free buffered infinite-volume measure of a periodic planar graph, positive percolation
gives a unique infinite cluster almost surely, and the same holds for the dual configuration;
with both, primal and dual unique infinite clusters coexist almost surely.

## i. Overview

The event "there is an infinite cluster" is translation invariant, so by ergodicity it has
probability `0` or `1`, and positive percolation at the root forces `1`. By the Burton–Keane
argument the number of infinite clusters is almost surely `0` or `1`, so the infinite cluster is
unique. For the dual configuration, the image measure under configuration duality inherits
ergodicity and finite energy (fixing a finite pattern of dual edges is fixing the complementary
pattern of primal edges), so the same argument applies on the dual graph.
The results are unconditional in the sense of this file: besides `0 < p < 1` and `1 ≤ q`, they
assume connectedness and positive primal (or dual) percolation. The dual results take a periodic
planar dual pair `D`, whose structure includes the infinite-volume dual laws (see `DualPair`),
though the proofs here use only the edge duality and the embeddings.

## ii. Key results

- `PeriodicPlaneEmbedding.freeBufferedInfiniteVolume_hasUniqueInfiniteCluster_measure_eq_one` :
  primal uniqueness of the infinite cluster.
- `PeriodicPlanarDualPair.freeBufferedInfiniteVolume_dual_hasUniqueInfiniteCluster_measure_eq_one`
  : dual uniqueness of the infinite cluster.
- `freeBufferedInfiniteVolume_commonUniqueInfiniteClusterEvent_measure_eq_one` (in
  `PeriodicPlanarDualPair`) : primal and dual unique infinite clusters coexist almost surely.

## iii. Table of contents

- A. Primal uniqueness
- B. Ergodicity and finite energy of the dual measure
- C. Dual uniqueness

## iv. References

- R. M. Burton and M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121
  (1989).
- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Theorem 5.99.
-/

@[expose] public section

open MeasureTheory Set SimpleGraph

set_option linter.unusedSectionVars false

namespace StatMech.FK.PeriodicPlanar

open StatMech.Lattice

variable {V W : Type} [DecidableEq V] [DecidableEq W]
  [Countable V] [Countable W]
  {P : PeriodicGraph V} {Pdual : PeriodicGraph W}

/-! ## A. Primal uniqueness -/

lemma PeriodicGraph.hasInfiniteCluster_configTranslate
    (P : PeriodicGraph V) (z : Site 2)
    (omega : ConfigSpace (Sym2 V)) :
    P.HasInfiniteCluster (P.configTranslate z omega) ↔
      P.HasInfiniteCluster omega := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨P.shift (-z) x, ?_⟩
    exact (P.cluster_infinite_configTranslate z omega
      (P.shift (-z) x)).mp (by simpa using hx)
  · rintro ⟨x, hx⟩
    exact ⟨P.shift z x, (P.cluster_infinite_configTranslate z omega x).2 hx⟩

lemma PeriodicGraph.hasInfiniteCluster_measure_eq_one_of_percolation_pos
    (P : PeriodicGraph V)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (herg : P.IsErgodic mu)
    (hpos : 0 < mu P.percolationEvent) :
    mu {omega | P.HasInfiniteCluster omega} = 1 := by
  have hinv : ∀ z : Site 2,
      P.configTranslate z ⁻¹' {omega | P.HasInfiniteCluster omega} =
        {omega | P.HasInfiniteCluster omega} := by
    intro z
    ext omega
    exact P.hasInfiniteCluster_configTranslate z omega
  have hsub : P.percolationEvent ⊆
      {omega | P.HasInfiniteCluster omega} := by
    intro omega hroot
    exact ⟨P.root, hroot⟩
  have hhasPos : 0 < mu {omega | P.HasInfiniteCluster omega} :=
    hpos.trans_le (measure_mono hsub)
  rcases herg.2 _ P.measurableSet_hasInfiniteCluster hinv with hzero | hone
  · rw [hzero] at hhasPos
    exact False.elim (lt_irrefl 0 hhasPos)
  · exact hone

lemma PeriodicGraph.hasUniqueInfiniteCluster_measure_eq_one_of_zero_or_one
    (P : PeriodicGraph V)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hzeroOne : ∃ k : ℕ∞,
      mu {omega | P.numInfiniteClusters omega = k} = 1 ∧
        (k = 0 ∨ k = 1))
    (hinfinite : mu {omega | P.HasInfiniteCluster omega} = 1) :
    mu {omega | P.HasUniqueInfiniteCluster omega} = 1 := by
  obtain ⟨k, hk, hk0 | hk1⟩ := hzeroOne
  · subst k
    have hcomp : mu {omega | P.HasInfiniteCluster omega}ᶜ = 0 :=
      (prob_compl_eq_zero_iff P.measurableSet_hasInfiniteCluster).2 hinfinite
    have hsub : {omega | P.numInfiniteClusters omega = 0} ⊆
        {omega | P.HasInfiniteCluster omega}ᶜ := by
      intro omega hzero hinf
      obtain ⟨x, hx⟩ := hinf
      have hnonempty : (P.infiniteClusters omega).Nonempty :=
        ⟨P.cluster omega x, hx, x, rfl⟩
      have hne : (P.infiniteClusters omega).encard ≠ 0 :=
        Set.encard_ne_zero.mpr hnonempty
      exact hne (by simpa [PeriodicGraph.numInfiniteClusters] using hzero)
    have hzero := measure_mono_null hsub hcomp
    rw [hk] at hzero
    exact False.elim (one_ne_zero hzero)
  · subst k
    rwa [P.numInfiniteClusters_eq_one_event] at hk

/-- On a connected periodic planar graph with `0 < p < 1` and `q ≥ 1`, if the root percolates with
positive probability under the free buffered infinite-volume measure, then almost surely there is
exactly one infinite cluster. -/
lemma PeriodicPlaneEmbedding.freeBufferedInfiniteVolume_hasUniqueInfiniteCluster_measure_eq_one
    (E : PeriodicPlaneEmbedding P) (hconn : P.graph.Connected)
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (hperc : 0 <
      (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        P.percolationEvent) :
    (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _)
      {omega | P.HasUniqueInfiniteCluster omega} = 1 := by
  let mu := (P.freeBufferedInfiniteVolume hp hp1
    (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 V)))
  have herg := E.freeBufferedInfiniteVolume_isErgodic hp hp1 hq
  have hpercMeasure : 0 < mu P.percolationEvent :=
    (ENNReal.toReal_pos_iff.mp hperc).1
  have hinfinite := P.hasInfiniteCluster_measure_eq_one_of_percolation_pos
    mu herg hpercMeasure
  exact P.hasUniqueInfiniteCluster_measure_eq_one_of_zero_or_one mu
    (E.freeBufferedInfiniteVolume_numInfiniteClusters_zero_or_one
      hconn hp hp1 hq) hinfinite

/-! ## B. Ergodicity and finite energy of the dual measure -/

namespace PeriodicPlanarDualPair

/-- The primal pattern on the dual-preimage edges corresponding to a dual pattern: each primal edge
takes the negated state of its dual edge. -/
def dualPatternPullback (D : PeriodicPlanarDualPair P Pdual)
    (I : Finset (Sym2 W)) (eta : ConfigSpace ↥I) :
    ConfigSpace ↥(I.map D.edgeDual.symm.toEmbedding) :=
  fun e => !eta ⟨D.edgeDual e.1, by simpa using e.2⟩

lemma dualConfigEquiv_setPattern
    (D : PeriodicPlanarDualPair P Pdual)
    (I : Finset (Sym2 W)) (eta : ConfigSpace ↥I)
    (omega : ConfigSpace (Sym2 V)) :
    setPattern I eta (dualConfigEquiv D.edgeDual omega) =
      dualConfigEquiv D.edgeDual
        (setPattern (I.map D.edgeDual.symm.toEmbedding)
          (D.dualPatternPullback I eta) omega) := by
  funext e
  by_cases he : e ∈ I
  · have hePre : D.edgeDual.symm e ∈
        I.map D.edgeDual.symm.toEmbedding := by
      exact Finset.mem_map.mpr ⟨e, he, rfl⟩
    rw [setPattern_of_mem eta he, dualConfigEquiv_apply,
      setPattern_of_mem (D.dualPatternPullback I eta) hePre]
    simp [dualPatternPullback]
  · have hePre : D.edgeDual.symm e ∉
        I.map D.edgeDual.symm.toEmbedding := by
      simpa using he
    rw [setPattern_of_not_mem eta he]
    change (!omega (D.edgeDual.symm e)) =
      !(setPattern (I.map D.edgeDual.symm.toEmbedding)
        (D.dualPatternPullback I eta) omega (D.edgeDual.symm e))
    rw [setPattern_of_not_mem (D.dualPatternPullback I eta) hePre]

lemma dualMeasure_setPattern_absolutelyContinuous
    (D : PeriodicPlanarDualPair P Pdual)
    (mu : Measure (ConfigSpace (Sym2 V)))
    (hpattern : ∀ (I : Finset (Sym2 V)) (eta : ConfigSpace ↥I),
      mu.map (setPattern I eta) ≪ mu)
    (I : Finset (Sym2 W)) (eta : ConfigSpace ↥I) :
    (D.dualMeasure mu).map (setPattern I eta) ≪ D.dualMeasure mu := by
  let Ipre := I.map D.edgeDual.symm.toEmbedding
  let etaPre := D.dualPatternPullback I eta
  have hfun : setPattern I eta ∘ dualConfigEquiv D.edgeDual =
      dualConfigEquiv D.edgeDual ∘ setPattern Ipre etaPre := by
    funext omega
    exact D.dualConfigEquiv_setPattern I eta omega
  have hac := (hpattern Ipre etaPre).map
    (continuous_dualConfigEquiv D.edgeDual).measurable
  unfold dualMeasure
  rw [Measure.map_map (measurable_setPattern I eta)
      (continuous_dualConfigEquiv D.edgeDual).measurable,
    hfun,
    ← Measure.map_map (continuous_dualConfigEquiv D.edgeDual).measurable
      (measurable_setPattern Ipre etaPre)]
  exact hac

lemma dualMeasure_isErgodic
    (D : PeriodicPlanarDualPair P Pdual)
    (mu : Measure (ConfigSpace (Sym2 V)))
    (herg : P.IsErgodic mu) :
    Pdual.IsErgodic (D.dualMeasure mu) := by
  refine ⟨D.dualMeasure_isTranslationInvariant mu herg.1, ?_⟩
  intro s hs hinv
  let A := (dualConfigEquiv D.edgeDual) ⁻¹' s
  have hAmeas : MeasurableSet A :=
    hs.preimage (continuous_dualConfigEquiv D.edgeDual).measurable
  have hAinv : ∀ z : Site 2, P.configTranslate z ⁻¹' A = A := by
    intro z
    ext omega
    change dualConfigEquiv D.edgeDual (P.configTranslate z omega) ∈ s ↔
      dualConfigEquiv D.edgeDual omega ∈ s
    rw [D.dualConfigEquiv_configTranslate]
    have hz := Set.ext_iff.mp (hinv z) (dualConfigEquiv D.edgeDual omega)
    simpa using hz
  have hzeroOne := herg.2 A hAmeas hAinv
  unfold dualMeasure
  rw [Measure.map_apply
    (continuous_dualConfigEquiv D.edgeDual).measurable hs]
  exact hzeroOne

lemma dualMeasure_hasFiniteEnergy
    (D : PeriodicPlanarDualPair P Pdual)
    (mu : Measure (ConfigSpace (Sym2 V)))
    (hpattern : ∀ (I : Finset (Sym2 V)) (eta : ConfigSpace ↥I),
      mu.map (setPattern I eta) ≪ mu) :
    HasFiniteEnergy (D.dualMeasure mu) := by
  apply hasFiniteEnergy_of_singleOpen (D.dualMeasure mu)
  intro e
  let eta : ConfigSpace ↥({e} : Finset (Sym2 W)) := fun _ => true
  have hac := D.dualMeasure_setPattern_absolutelyContinuous
    mu hpattern ({e} : Finset (Sym2 W)) eta
  have heq : setPattern ({e} : Finset (Sym2 W)) eta = setOpen e := by
    funext omega f
    by_cases hfe : f = e
    · subst f
      simp [eta, setOpen]
    · rw [setPattern_of_not_mem eta (by simpa using hfe)]
      simp [setOpen, hfe]
  rwa [heq] at hac

/-! ## C. Dual uniqueness -/

lemma dualMeasure_numInfiniteClusters_zero_or_one
    (D : PeriodicPlanarDualPair P Pdual)
    (hconn : Pdual.graph.Connected)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (herg : P.IsErgodic mu)
    (hpattern : ∀ (I : Finset (Sym2 V)) (eta : ConfigSpace ↥I),
      mu.map (setPattern I eta) ≪ mu) :
    ∃ k : ℕ∞,
      D.dualMeasure mu {omega | Pdual.numInfiniteClusters omega = k} = 1 ∧
        (k = 0 ∨ k = 1) := by
  let : IsProbabilityMeasure (D.dualMeasure mu) := by
    unfold dualMeasure
    infer_instance
  exact D.dualEmbedding.numInfiniteClusters_zero_or_one hconn
    (D.dualMeasure mu) (D.dualMeasure_isErgodic mu herg)
      (D.dualMeasure_hasFiniteEnergy mu hpattern)
      (D.dualMeasure_setPattern_absolutelyContinuous mu hpattern)

lemma dualMeasure_hasUniqueInfiniteCluster_measure_eq_one
    (D : PeriodicPlanarDualPair P Pdual)
    (hconn : Pdual.graph.Connected)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (herg : P.IsErgodic mu)
    (hpattern : ∀ (I : Finset (Sym2 V)) (eta : ConfigSpace ↥I),
      mu.map (setPattern I eta) ≪ mu)
    (hinfinite : D.dualMeasure mu
      {omega | Pdual.HasInfiniteCluster omega} = 1) :
    D.dualMeasure mu
      {omega | Pdual.HasUniqueInfiniteCluster omega} = 1 := by
  let : IsProbabilityMeasure (D.dualMeasure mu) := by
    unfold dualMeasure
    infer_instance
  exact Pdual.hasUniqueInfiniteCluster_measure_eq_one_of_zero_or_one
    (D.dualMeasure mu)
      (D.dualMeasure_numInfiniteClusters_zero_or_one hconn mu herg hpattern)
      hinfinite

/-- On a connected dual graph with `0 < p < 1` and `q ≥ 1`, if the dual configuration percolates
with positive probability under the free primal buffered infinite-volume measure, then almost surely
the dual configuration has exactly one infinite cluster. -/
lemma freeBufferedInfiniteVolume_dual_hasUniqueInfiniteCluster_measure_eq_one
    (D : PeriodicPlanarDualPair P Pdual)
    (hconnDual : Pdual.graph.Connected)
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (hdualPerc : 0 < (D.dualMeasure
      (P.freeBufferedInfiniteVolume hp hp1
        (zero_lt_one.trans_le hq) : Measure _)).real Pdual.percolationEvent) :
    D.dualMeasure
      (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _)
        {omega | Pdual.HasUniqueInfiniteCluster omega} = 1 := by
  let mu := (P.freeBufferedInfiniteVolume hp hp1
    (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 V)))
  have herg := D.primalEmbedding.freeBufferedInfiniteVolume_isErgodic hp hp1 hq
  let : IsProbabilityMeasure (D.dualMeasure mu) := by
    unfold dualMeasure
    infer_instance
  have hdualPercMeasure : 0 < D.dualMeasure mu Pdual.percolationEvent :=
    (ENNReal.toReal_pos_iff.mp hdualPerc).1
  have hinfinite :=
    Pdual.hasInfiniteCluster_measure_eq_one_of_percolation_pos
      (D.dualMeasure mu) (D.dualMeasure_isErgodic mu herg) hdualPercMeasure
  exact D.dualMeasure_hasUniqueInfiniteCluster_measure_eq_one
    hconnDual mu herg
      (P.freeBufferedInfiniteVolume_setPattern_absolutelyContinuous hp hp1 hq)
      hinfinite

lemma freeBufferedInfiniteVolume_dual_hasUniqueInfiniteCluster_of_freeDualPercolates
    (D : PeriodicPlanarDualPair P Pdual)
    (hconnDual : Pdual.graph.Connected)
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (hdual : D.FreeDualPercolates p q) :
    D.dualMeasure
      (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _)
        {omega | Pdual.HasUniqueInfiniteCluster omega} = 1 := by
  apply D.freeBufferedInfiniteVolume_dual_hasUniqueInfiniteCluster_measure_eq_one
    hconnDual hp hp1 hq
  unfold FreeDualPercolates freeDualPercolationProbability at hdual
  rw [dite_eq_left ⟨⟨hp, hp1⟩, zero_lt_one.trans_le hq⟩] at hdual
  unfold dualMeasure Measure.real
  rw [Measure.map_apply
    (continuous_dualConfigEquiv D.edgeDual).measurable
    (percolationEvent_measurableSet Pdual)]
  exact hdual

/-- For a periodic planar dual pair (whose primal and dual graphs are connected), `0 < p < 1` and
`q ≥ 1`: if both the primal and the dual configuration percolate with positive probability under the
free buffered infinite-volume measure, then almost surely each has exactly one infinite cluster. -/
lemma freeBufferedInfiniteVolume_commonUniqueInfiniteClusterEvent_measure_eq_one
    (D : PeriodicPlanarDualPair P Pdual)
    (hconn : P.graph.Connected) (hconnDual : Pdual.graph.Connected)
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (hprimalPerc : 0 <
      (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        P.percolationEvent)
    (hdualPerc : 0 < (D.dualMeasure
      (P.freeBufferedInfiniteVolume hp hp1
        (zero_lt_one.trans_le hq) : Measure _)).real Pdual.percolationEvent) :
    (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _)
      D.commonUniqueInfiniteClusterEvent = 1 := by
  let mu := (P.freeBufferedInfiniteVolume hp hp1
    (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 V)))
  have hprimal :=
    D.primalEmbedding.freeBufferedInfiniteVolume_hasUniqueInfiniteCluster_measure_eq_one
      hconn hp hp1 hq hprimalPerc
  have hdualMap :=
    D.freeBufferedInfiniteVolume_dual_hasUniqueInfiniteCluster_measure_eq_one
      hconnDual hp hp1 hq hdualPerc
  have hdual : mu ((dualConfigEquiv D.edgeDual) ⁻¹'
      {eta | Pdual.HasUniqueInfiniteCluster eta}) = 1 := by
    rw [← hdualMap]
    simpa only [dualMeasure, mu] using (Measure.map_apply
      (continuous_dualConfigEquiv D.edgeDual).measurable
      Pdual.measurableSet_hasUniqueInfiniteCluster).symm
  exact D.commonUniqueInfiniteClusterEvent_measure_eq_one mu hprimal hdual

end PeriodicPlanarDualPair

end StatMech.FK.PeriodicPlanar
