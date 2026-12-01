/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ConsensusNMF

/-! # Numerical and boundary checks for consensus NMF -/

noncomputable section

open Domains.Biology.Omics.ConsensusNMF
open Cslib.Bioinformatics.MutationalSignatures.ARDNMF (recon)

private def counts (i : Fin 3) (_ : Unit) : ℝ := 2 * i.val

private theorem sd_counts : geneSD counts () = 2 := by
  norm_num [geneSD, counts, Fin.sum_univ_three, Real.sqrt_eq_iff_eq_sq]

-- The input [0,2,4] has sample SD 2; scaling is not centering.
example : scaledCounts counts 2 ⟨(), sd_counts ▸ by norm_num⟩ = 2 := by
  norm_num [scaledCounts, sd_counts, counts]

example : ¬ ∃ j : Unit, 0 < geneSD (fun (_ : Fin 3) (_ : Unit) => 7) j := by
  norm_num [geneSD, Fin.sum_univ_three]

private def profile (_ : Unit) (k j : Fin 2) : ℝ :=
  if k = 0 then (if j = 0 then 3 else 4) else (if j = 0 then 1 else 0)

-- Rescaling is per component; swapping the two labels moves the (3,4) row to label 1.
example : stacked (fun r k => (2 : ℝ) • profile r (Equiv.swap 0 1 k)) ((), 1) 0 = 3 / 5 := by
  rw [stacked_relabel_rescale profile (fun _ => Equiv.swap 0 1) (fun _ _ => 2) (by norm_num)]
  norm_num [stacked, NormedSpace.normalize, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    profile, Equiv.prodCongrRight, show Real.sqrt 25 = 5 by norm_num [Real.sqrt_eq_iff_eq_sq]]

-- The zero spectrum is not mapped to a unit vector.
example : stacked (fun (_ _ : Unit) (_ : Fin 2) => 0) ((), ()) = 0 := by
  simp [stacked, NormedSpace.normalize, show (fun _ : Fin 2 => (0 : ℝ)) = 0 from rfl]

-- Two identical rows and a third row five units away. The other copy is a legitimate
-- zero-distance neighbor; the point itself is not.
private def cloud (p : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j => if p = 2 then (if j = 0 then 3 else 4) else 0

private def oneNeighbor : {n : ℕ // 0 < n ∧ n < Fintype.card (Fin 3)} := ⟨1, by decide⟩

private theorem neighbors0 (d : DecidableEq (Fin 3)) :
    @Multiset.erase _ d Finset.univ.val 0 = 1 ::ₘ 2 ::ₘ 0 := by
  rw [Subsingleton.elim d (instDecidableEqFin 3)]
  clear d
  decide

private theorem neighbors2 (d : DecidableEq (Fin 3)) :
    @Multiset.erase _ d Finset.univ.val 2 = 0 ::ₘ 1 ::ₘ 0 := by
  rw [Subsingleton.elim d (instDecidableEqFin 3)]
  clear d
  decide

private theorem dist02 : dist (cloud 0) (cloud 2) = 5 := by
  norm_num [EuclideanSpace.dist_eq, cloud, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_eq_iff_eq_sq]

private theorem density0 : localDensity cloud oneNeighbor 0 = 0 := by
  have e : cloud 1 = cloud 0 := by simp [cloud]
  norm_num [localDensity, oneNeighbor, neighbors0, e, dist02, Multiset.sort_cons]

private theorem density2 : localDensity cloud oneNeighbor 2 = 5 := by
  have e : cloud 1 = cloud 0 := by simp [cloud]
  norm_num [localDensity, oneNeighbor, neighbors2, e, dist_comm (cloud 2), dist02,
    Multiset.sort_cons]

example : localDensity cloud ⟨2, by decide⟩ 0 = 5 / 2 := by
  have e : cloud 1 = cloud 0 := by simp [cloud]
  norm_num [localDensity, neighbors0, e, dist02, Multiset.sort_cons]

example : (2 : Fin 3) ∉ retained cloud oneNeighbor (Set.Iio 5) ∧
    (2 : Fin 3) ∈ retained cloud oneNeighbor (Set.Iic 5) ∧
    (0 : Fin 3) ∈ retained cloud oneNeighbor (Set.Iio 5) := by
  simp [retained, density0, density2]

-- No admissible neighbor count when there is only one row.
example : ¬ ∃ L : ℕ, 0 < L ∧ L < Fintype.card Unit := by simp

-- Duplicate observations count. The even median averages two different order statistics.
example : median (1 ::ₘ 9 ::ₘ 1 ::ₘ 0) = 1 := by
  rw [show (1 ::ₘ 9 ::ₘ 1 ::ₘ (0 : Multiset ℝ)) = 1 ::ₘ 1 ::ₘ 9 ::ₘ 0 by
    rw [Multiset.cons_swap (9 : ℝ) 1]]
  norm_num [median, Multiset.sort_cons]

example : median (2 ::ₘ 8 ::ₘ 0) = 5 := by norm_num [median, Multiset.sort_cons]

-- One nonempty cluster of two orthogonal unit programs; the gene-wise median has two
-- coordinates equal to 1/2. In particular it is neither of the original rows.
private def axes (p : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j => if p = j then 1 else 0

private def oneCluster : Clustering axes Finset.univ Unit where
  label _ := ()
  onto _ := ⟨⟨0, Finset.mem_univ _⟩, rfl⟩
  center _ := Cslib.MachineLearning.KMeans.centroid
    (fun p : {p : Fin 2 // p ∈ (Finset.univ : Finset (Fin 2))} => axes p.val) Finset.univ
  center_eq _ := by simp
  nearest _ _ := le_rfl

private theorem medianAxes (j : Fin 2) : consensus oneCluster () j = 1 / 2 := by
  classical
  let i (k : Fin 2) : {p : Fin 2 // p ∈ (Finset.univ : Finset (Fin 2))} := ⟨k, Finset.mem_univ k⟩
  have hu : (Finset.univ : Finset (Fin 2)).val.attach = i 0 ::ₘ i 1 ::ₘ 0 := by decide +kernel
  simp [consensus, oneCluster, hu, axes, i]
  have swap : (1 ::ₘ {(0 : ℝ)} : Multiset ℝ) = 0 ::ₘ {1} := Multiset.cons_swap 1 0 0
  fin_cases j <;> norm_num [median, swap, Multiset.sort_cons]

example : programs oneCluster () 0 = 1 / 2 := by
  norm_num [programs, fractions, medianAxes, Fin.sum_univ_two]

-- Three nonnegative orthogonal unit rows in one cluster have median zero in every gene.
private def axis3 (p : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => if p = j then 1 else 0

private def axisCluster : Clustering axis3 Finset.univ Unit where
  label _ := ()
  onto _ := ⟨⟨0, Finset.mem_univ _⟩, rfl⟩
  center _ := Cslib.MachineLearning.KMeans.centroid
    (fun p : {p : Fin 3 // p ∈ (Finset.univ : Finset (Fin 3))} => axis3 p.val) Finset.univ
  center_eq _ := by simp
  nearest _ _ := le_rfl

private theorem zeroMedian (j : Fin 3) : consensus axisCluster () j = 0 := by
  classical
  let i (k : Fin 3) : {p : Fin 3 // p ∈ (Finset.univ : Finset (Fin 3))} := ⟨k, Finset.mem_univ k⟩
  have hu : (Finset.univ : Finset (Fin 3)).val.attach = i 0 ::ₘ i 1 ::ₘ i 2 ::ₘ 0 := by
    decide +kernel
  have move : (1 ::ₘ 0 ::ₘ {(0 : ℝ)} : Multiset ℝ) = 0 ::ₘ 1 ::ₘ {0} := Multiset.cons_swap ..
  have swap : (1 ::ₘ {(0 : ℝ)} : Multiset ℝ) = 0 ::ₘ {1} := Multiset.cons_swap 1 0 0
  simp [consensus, axisCluster, hu, axis3, i]
  fin_cases j <;> norm_num [median, move, swap, Multiset.sort_cons]

example : (∀ p, ‖axis3 p‖ = 1) ∧ (∀ p j, 0 ≤ axis3 p j) ∧
    ¬ (∀ k, 0 < ∑ j, consensus axisCluster k j) := by
  refine ⟨fun p => ?_, fun p j => ?_, fun h => ?_⟩
  · fin_cases p <;> norm_num [axis3, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · simp [axis3, apply_ite]
  · simpa [zeroMedian] using h ()

-- Two observations and one program: (2,1) is best fit by two copies of (1,0).
-- The minimum residual is one, not zero. The second (silent) program is unconstrained.
private def design (k j : Fin 2) : ℝ := if k = 0 ∧ j = 0 then 1 else 0

example (z : ℝ) (hz : 0 ≤ z) :
    let x := fun j : Fin 2 => if j = 0 then (2 : ℝ) else 1
    let u := fun k : Fin 2 => if k = 0 then (2 : ℝ) else z
    0 ≤ u ∧ residual design x u = 1 ∧ IsMinOn (residual design x) (Set.Ici 0) u := by
  dsimp only
  refine ⟨fun k => ?_, ?_, fun v _ => ?_⟩
  · change 0 ≤ if k = 0 then 2 else z
    split <;> positivity
  · norm_num [Domains.Biology.Omics.ConsensusNMF.residual, recon, Fin.sum_univ_two, design]
  · norm_num [Domains.Biology.Omics.ConsensusNMF.residual, recon, Fin.sum_univ_two, design]
    exact sq_nonneg _

-- Two differently scaled factorizations of the same nonzero observation reconstruct exactly.
private def runPair (r : Fin 2) : Replicate (K := Unit) (fun (_ _ : Unit) => 6) 0 where
  usage _ _ := if r = 0 then 6 else 3
  spectra _ _ := if r = 0 then 1 else 2
  usage_nonneg _ _ := by split <;> norm_num
  spectra_nonneg _ _ := by split <;> norm_num
  spectra_ne_zero _ := by
    intro h
    have hh := congrFun h ()
    split at hh <;> norm_num at hh
  error_le := by by_cases hr : r = 0 <;>
    norm_num [Domains.Biology.Omics.ConsensusNMF.residual, recon, hr]

example : stacked (fun r => (runPair r).spectra) (0, ()) =
    stacked (fun r => (runPair r).spectra) (1, ()) := by
  ext j
  norm_num [stacked, runPair, NormedSpace.normalize, EuclideanSpace.norm_eq,
    show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_eq_sq]]

example : ‖stacked (fun r => (runPair r).spectra) (1, ())‖ = 1 :=
  norm_stacked _ ((runPair 1).spectra_ne_zero ())

-- Uniqueness cannot be required for a rank-deficient design: distinct nonnegative usages
-- have the same optimal zero residual on a zero spectrum, even for the zero data row.
example : ∃ u v : Unit → ℝ, u ≠ v ∧ 0 ≤ u ∧ 0 ≤ v ∧
    residual (fun (_ _ : Unit) => 0) 0 u = 0 ∧ residual (fun (_ _ : Unit) => 0) 0 v = 0 := by
  refine ⟨0, 1, zero_ne_one, le_rfl, zero_le_one, ?_, ?_⟩ <;>
    simp [Domains.Biology.Omics.ConsensusNMF.residual, recon]

-- Duplicate unit rows in one cluster and a singleton in the other have row scores 1, 1, 0.
-- This distinguishes averaging rows (2/3) from averaging cluster scores (1/2).
private def group3 (p : Fin 3) : Fin 2 := if p = 2 then 1 else 0

private theorem univ3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide

private theorem rowScore3 (p : Fin 3) : rowSilhouette (fun q => axes (group3 q)) group3 p =
    if p = 2 then 0 else 1 := by
  have hd : dist (axes 0) (axes 1) = Real.sqrt 2 := by
    norm_num [axes, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
  have hr : 0 < Real.sqrt 2 := by positivity
  have hr' := hr.ne'
  fin_cases p <;> norm_num [rowSilhouette, univ3, group3, Finset.filter_insert,
    Finset.filter_singleton, meanDistance, hd, hr, hr', max_eq_right hr.le]

example : meanSilhouette (fun q => axes (group3 q)) group3 = some (2 / 3) := by
  have hc (d : DecidableEq (Fin 2)) : (@Finset.image _ _ d group3 Finset.univ).card = 2 := by
    rw [Subsingleton.elim d (instDecidableEqFin 2)]
    decide
  norm_num [meanSilhouette, hc, Fin.sum_univ_three, rowScore3]

-- On the positive unit circle, distances from (1,0) to the next two profiles are
-- 10/13 and 6/5. The nearest *mean* other-cluster distance is (10/13 + 6/5)/2,
-- not the nearest individual distance 10/13 or the other cluster's distance 6/5.
private def circle5 (p : Fin 5) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j =>
  if p = 0 then (if j = 0 then 1 else 0)
  else if p = 1 ∨ p = 2 then (if j = 0 then 119 / 169 else 120 / 169)
  else (if j = 0 then 7 / 25 else 24 / 25)

private def label5 (p : Fin 5) : Fin 3 := if p < 2 then 0 else if p < 4 then 1 else 2

example : rowSilhouette circle5 label5 0 = 7 / 32 := by
  have hu : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  have ha : dist (circle5 0) (circle5 1) = 10 / 13 := by
    norm_num [circle5, EuclideanSpace.dist_eq, Real.dist_eq, Fin.sum_univ_two]
    congr 1 <;> norm_num [Real.sqrt_eq_iff_eq_sq]
  have hb : dist (circle5 0) (circle5 3) = 6 / 5 := by
    norm_num [circle5, EuclideanSpace.dist_eq, Real.dist_eq, Fin.sum_univ_two]
    congr 1 <;> norm_num [Real.sqrt_eq_iff_eq_sq]
  have he₂ : circle5 2 = circle5 1 := by norm_num [circle5]
  have he₄ : circle5 4 = circle5 3 := by norm_num [circle5]
  norm_num [rowSilhouette, hu, label5, Finset.filter_insert, Finset.filter_singleton,
    Finset.inf'_insert, meanDistance, he₂, he₄, ha, hb]

-- The silhouette is undefined when all rows share a label, or all are singletons.
example : meanSilhouette axes (fun _ => ()) = none ∧ meanSilhouette axes id = none := by
  norm_num [meanSilhouette, Finset.univ_fin2]

-- Residuals 3 and 4 at two genes give Frobenius norm 5, not squared error 25.
example : frobeniusError (fun (_ : Unit) (j : Fin 2) => if j = 0 then 4 else 5)
    (fun (_ _ : Unit) => 1) (fun (_ : Unit) (_ : Fin 2) => 1) = 5 := by
  norm_num [frobeniusError, Domains.Biology.Omics.ConsensusNMF.residual, recon, Fin.sum_univ_two,
    Real.sqrt_eq_iff_eq_sq]

-- At rank one, the two differently scaled replicates above have identical normalized rows.
-- The all-row consensus fits 6 exactly; having just one label makes silhouette undefined.
private def pairCluster : Clustering (stacked fun r => (runPair r).spectra) Finset.univ Unit where
  label _ := ()
  onto _ := ⟨⟨(0, ()), Finset.mem_univ _⟩, rfl⟩
  center _ := Cslib.MachineLearning.KMeans.centroid
    (fun p : {p : Fin 2 × Unit // p ∈ (Finset.univ : Finset (Fin 2 × Unit))} =>
      stacked (fun r => (runPair r).spectra) p.val) Finset.univ
  center_eq _ := by simp
  nearest _ _ := le_rfl

private theorem pairMedian : consensus pairCluster () () = 1 := by
  classical
  let i (k : Fin 2) : {p : Fin 2 × Unit // p ∈ (Finset.univ : Finset (Fin 2 × Unit))} :=
    ⟨(k, ()), Finset.mem_univ _⟩
  have hu : (Finset.univ : Finset (Fin 2 × Unit)).val.attach = i 0 ::ₘ i 1 ::ₘ 0 := by
    decide +kernel
  norm_num [consensus, pairCluster, hu, i, runPair, stacked, NormedSpace.normalize,
    EuclideanSpace.norm_eq, median, Multiset.sort_cons, show Real.sqrt 4 = 2 by
      norm_num [Real.sqrt_eq_iff_eq_sq]]

private theorem pairFit : (0 : Unit → ℝ) ≤ (fun _ => 6) ∧
    IsMinOn (residual (programs pairCluster) (fun _ => 6)) (Set.Ici 0) (fun _ => 6) := by
  refine ⟨fun _ => by norm_num, fun v _ => ?_⟩
  norm_num [Domains.Biology.Omics.ConsensusNMF.residual, programs, pairMedian, fractions, recon]
  exact sq_nonneg _

example : rankDiagnostics runPair ⟨pairCluster, fun k => by cases k; simp [pairMedian]⟩
    ⟨fun _ _ => 6, fun _ => pairFit⟩ = (none, 0) := by
  apply Prod.ext
  · change meanSilhouette _ (fun _ : Fin 2 × Unit => ()) = none
    simp [meanSilhouette, Finset.image_const]
  · change frobeniusError _ _ (programs pairCluster) = 0
    norm_num [frobeniusError, Domains.Biology.Omics.ConsensusNMF.residual,
      programs, fractions, recon, pairMedian]

-- An unexpressed row carries no usage fractions; its total cannot be promoted to one.
example : (∑ k : Fin 2, fractions (fun _ => 0) k) = 0 := by simp [fractions]

example : fractions (fun k : Fin 2 => if k = 0 then 1 else 3) 1 = 3 / 4 := by
  norm_num [fractions, Fin.sum_univ_two]

example : tpm (fun (_ : Unit) (g : Fin 2) => if g = 0 then 1 else 3) () 0 = 250000 := by
  norm_num [tpm, fractions, Fin.sum_univ_two]
