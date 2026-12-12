/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.KinshipIBD
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.List.Forall2
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Biology.PhaseFreeIBDWanted

open MathlibExt.Biology.StatisticalGenetics.Kinship
open scoped symmDiff

/-- Unphased allele-1 dosage: `0`, `1`, `2`; `none` denotes missing data. -/
abbrev Observation := Option (Fin 3)

/-- Consecutive windows, each containing exactly 64 biallelic markers. -/
abbrev Sample := ℕ → Fin 64 → Observation

/-- Allele membership for an observed diploid genotype. -/
def Carries (g : Fin 3) (a : Fin 2) : Prop := g = 1 ∨ g.val = 2 * a.val

/-- Missing observations are compatible, without asserting an observed common allele. -/
def Compatible (g h : Observation) : Prop :=
  g = none ∨ h = none ∨
    ∃ u v : Fin 3, g = some u ∧ h = some v ∧ ∃ a : Fin 2, Carries u a ∧ Carries v a

/-- IBD2 compatibility is equality of observed genotypes, with missingness masked. -/
def Compatible2 (g h : Observation) : Prop := g = none ∨ h = none ∨ g = h

noncomputable def homozygotes (g : Sample) (i : ℕ) (a : Fin 2) : Finset (Fin 64) :=
  Finset.univ.filter fun m => ∃ u : Fin 3, g i m = some u ∧ u.val = 2 * a.val

noncomputable def missing (g : Sample) (i : ℕ) : Finset (Fin 64) :=
  Finset.univ.filter fun m => g i m = none

/-- Opposite homozygotes, using only unphased observations. -/
noncomputable def mismatches (g h : Sample) (i : ℕ) : Finset (Fin 64) :=
  (homozygotes g i 0 ∩ homozygotes h i 1) ∪
    (homozygotes g i 1 ∩ homozygotes h i 0)

/-- Genotype differences with the union of missing-marker sets removed. -/
noncomputable def mismatches2 (g h : Sample) (i : ℕ) : Finset (Fin 64) :=
  (missing g i ∪ missing h i)ᶜ ∩
    ((homozygotes g i 0 ∆ homozygotes h i 0) ∪
      (homozygotes g i 1 ∆ homozygotes h i 1))

/-- Half-open window interval `[start, end)`. -/
abbrev Segment := ℕ × ℕ

/-- Genetic positions are in cM; length uses the first and last retained markers. -/
def geneticLength (position : ℕ → ℝ) (s : Segment) : ℝ :=
  position (64 * s.2 - 1) - position (64 * s.1)

/-- Running mismatch fraction through window `i`, before endpoint trimming. -/
noncomputable def mismatchFraction (w : ℕ → Finset (Fin 64)) (start i : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc start i, (w j).card : ℕ) / (64 * (i + 1 - start) : ℕ)

/-- The first clean window at or after the scan cursor. -/
def FirstClean (w : ℕ → Finset (Fin 64)) (cursor limit start : ℕ) : Prop :=
  cursor ≤ start ∧ start < limit ∧ w start = ∅ ∧
    ∀ j, cursor ≤ j → j < start → w j ≠ ∅

/-- All earlier extensions pass both tests; the next window fails or the chromosome ends. -/
def FirstStop (w : ℕ → Finset (Fin 64)) (tolerance : ℕ) (threshold : ℝ)
    (limit start stop : ℕ) : Prop :=
  start < stop ∧ stop ≤ limit ∧
    (∀ j, start < j → j < stop →
      (w j).card ≤ tolerance ∧ mismatchFraction w start j ≤ threshold) ∧
    (stop = limit ∨ tolerance < (w stop).card ∨
      threshold < mismatchFraction w start stop)

/-- The endpoint is the last clean window before termination. -/
def LastClean (w : ℕ → Finset (Fin 64)) (start stop last : ℕ) : Prop :=
  start ≤ last ∧ last < stop ∧ w last = ∅ ∧
    ∀ j, last < j → j < stop → w j ≠ ∅

/-- Minimums are applied to the trimmed candidate, with strict inequalities. -/
def Keep (position : ℕ → ℝ) (minCM : ℝ) (minMarkers : ℕ) (s : Segment) : Prop :=
  minCM < geneticLength position s ∧ minMarkers < 64 * (s.2 - s.1)

/-- Chronological scan specification, including discarded candidates and restart after failure.
The fuel counts candidate attempts, rather than retained segments. -/
noncomputable def Scan (w : ℕ → Finset (Fin 64)) (tolerance : ℕ) (threshold : ℝ)
    (position : ℕ → ℝ) (minCM : ℝ) (minMarkers limit : ℕ) :
    ℕ → ℕ → List Segment → Prop
  | 0, cursor, segments =>
      segments = [] ∧ ∀ j, cursor ≤ j → j < limit → w j ≠ ∅
  | fuel + 1, cursor, segments =>
      (segments = [] ∧ ∀ j, cursor ≤ j → j < limit → w j ≠ ∅) ∨
      ∃ start stop last rest,
        FirstClean w cursor limit start ∧
        FirstStop w tolerance threshold limit start stop ∧
        LastClean w start stop last ∧
        Scan w tolerance threshold position minCM minMarkers limit fuel (stop + 1) rest ∧
        ((Keep position minCM minMarkers (start, last + 1) ∧
            segments = (start, last + 1) :: rest) ∨
          (¬ Keep position minCM minMarkers (start, last + 1) ∧ segments = rest))

noncomputable def coveredMarkers (segments : List Segment) : Finset ℕ :=
  segments.toFinset.biUnion fun s => Finset.Ico (64 * s.1) (64 * s.2)

noncomputable def coveredCM (position : ℕ → ℝ) (segments : List Segment) : ℝ :=
  (segments.map (geneticLength position)).sum

/-- KING's interval for degree `d ≥ 1`, inclusive below and exclusive above. -/
noncomputable def KINGDegree (kinship : ℝ) (d : ℕ) : Prop :=
  1 ≤ d ∧ kinship ∈ Set.Ico
    ((2 : ℝ) ^ (-(d : ℝ) - 3 / 2)) ((2 : ℝ) ^ (-(d : ℝ) - 1 / 2))

noncomputable def KINGDuplicates (kinship : ℝ) : Prop :=
  (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ kinship

/-- The source's rounded correction for undetected short segments. -/
def shortSegmentCorrection : ℝ := 0.00138

structure Parameters where
  threshold : ℝ
  minMarkers : ℕ
  minMarkers2 : ℕ
  minCM : ℝ := 7
  minCM2 : ℝ := 2

structure ChromosomeReport where
  w : ℕ → Finset (Fin 64)
  w2 : ℕ → Finset (Fin 64)
  ibd : List Segment
  ibd2 : List Segment
  ibd1Markers : Finset ℕ

structure Report (chromosomes : ℕ) where
  chromosome : Fin chromosomes → ChromosomeReport
  k1 : ℝ
  k2 : ℝ
  kinship : ℝ
  correctedKinship : ℝ
  degree : ℕ → Prop
  duplicates : Prop

/-- Sitewise soundness uses the existing pedigree origins and unphased model genotypes.
Sharing founder origins is sufficient for compatibility; compatibility is only putative IBD. -/
def GeneDropSound : Prop :=
  ∀ (n : ℕ) (P : Pedigree n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (x : Pedigree.GeneDropSpace n) (i j : Fin n) (u v : Fin 3),
    (u.val : ℝ) = (P.ibdModel p hp0 hp1).genotype i x →
    (v.val : ℝ) = (P.ibdModel p hp0 hp1).genotype j x →
    ((∃ a b : Fin 2, P.origin x.1 (i, a) = P.origin x.1 (j, b)) →
      Compatible (some u) (some v)) ∧
    ((∃ σ : Equiv.Perm (Fin 2), ∀ a, P.origin x.1 (i, a) = P.origin x.1 (j, σ a)) →
      u = v)

/-- Each chromosome is scanned independently; IBD2 is called within its retained IBD regions. -/
def ChromosomeSpecification (n : ℕ) (g h : Sample) (position : ℕ → ℝ)
    (params : Parameters) (r : ChromosomeReport) : Prop :=
  r.w = mismatches g h ∧
  r.w2 = mismatches2 g h ∧
  (∀ i m, i < n → (m ∈ r.w i ↔ ¬ Compatible (g i m) (h i m))) ∧
  (∀ i m, i < n → (m ∈ r.w2 i ↔ ¬ Compatible2 (g i m) (h i m))) ∧
  Scan r.w 1 params.threshold position params.minCM params.minMarkers n n 0 r.ibd ∧
  (∃ children : List (List Segment),
    List.Forall₂ (fun s pieces =>
      Scan r.w2 2 params.threshold position params.minCM2 params.minMarkers2
        s.2 n s.1 pieces) r.ibd children ∧ r.ibd2 = children.flatten) ∧
  r.ibd1Markers = coveredMarkers r.ibd \ coveredMarkers r.ibd2

/-- Total genetic length of the genotyped genome, summed over its chromosomes. -/
noncomputable def genomeCM (chromosomes : ℕ) (windows : Fin chromosomes → ℕ)
    (position : Fin chromosomes → ℕ → ℝ) : ℝ :=
  ∑ c, geneticLength (position c) (0, windows c)

/-- Genome-wide coverage, kinship estimation and corrected KING classification. -/
def Specification (chromosomes : ℕ) (windows : Fin chromosomes → ℕ)
    (g h : Fin chromosomes → Sample) (position : Fin chromosomes → ℕ → ℝ)
    (params : Parameters) (r : Report chromosomes) : Prop :=
  (∀ c, ChromosomeSpecification (windows c) (g c) (h c) (position c)
    params (r.chromosome c)) ∧
  GeneDropSound ∧
  r.k2 = (∑ c, coveredCM (position c) (r.chromosome c).ibd2) /
    genomeCM chromosomes windows position ∧
  r.k1 = (∑ c, (coveredCM (position c) (r.chromosome c).ibd -
    coveredCM (position c) (r.chromosome c).ibd2)) / genomeCM chromosomes windows position ∧
  r.kinship = r.k1 / 4 + r.k2 / 2 ∧
  r.correctedKinship = r.kinship + shortSegmentCorrection ∧
  (∀ d, r.degree d ↔ KINGDegree r.correctedKinship d) ∧
  (r.duplicates ↔ KINGDuplicates r.correctedKinship)

/-- Phase-free detection and relationship classification by IBIS: from two unphased diploid
samples on finitely many chromosomes at consecutive 64-marker biallelic windows, return the
opposite-homozygote IBD mismatch
sets and the missing-masked symmetric-difference IBD2 mismatch sets, with their sitewise
compatibility characterization and gene-dropping soundness. Scan sequentially from a clean
window, stopping at the first running-fraction exceedance, excessive per-window mismatches, or
chromosome end independently on each chromosome; trim to the last clean window, then apply
strict genetic-length and marker
minimums. IBD tolerates one mismatch per window (default 7 cM); IBD2 tolerates two (default 2 cM)
within IBD regions. Calling IBD2 only inside retained IBD segments is this formalization's choice,
not the source's rule: Seidman et al. (2020) track IBD2 segments side by side with IBD. The
remainder is IBD1. Genome-wide cM coverage gives `k1 / 4 + k2 / 2`;
add `0.00138`
and apply KING's degree intervals and duplicate/monozygotic-twin bound.

Each chromosome has a nonempty sequence of full windows and a nondecreasing genetic map;
the genotyped genome has positive total cM length.
All 64 sites per window enter the mismatch-fraction denominator, including missing sites.
Lengths use the first and last retained marker. The threshold and the marker minimums are user
parameters; the threshold and both minimum genetic lengths are nonnegative. The decimal
correction is rounded from one quarter of the sixth-degree interval width, not an exact equality.
`Pedigree.ibdModel_kinship` identifies the existing pedigree-model kinship target; no equality
between detected coverage and true pedigree kinship is asserted.

Sources: D. N. Seidman et al., "Rapid, phase-free detection of long identity-by-descent segments
enables effective relationship classification", American Journal of Human Genetics 106 (2020),
453–466, Material and methods, Equations 1–2 and "Relatedness Classification",
https://doi.org/10.1016/j.ajhg.2020.02.012; A. Manichaikul et al., "Robust relationship inference
in genome-wide association studies", Bioinformatics 26 (2010), 2867–2873,
https://doi.org/10.1093/bioinformatics/btq559. -/
public def_wanted phaseFreeIBIS (chromosomes : ℕ) (windows : Fin chromosomes → ℕ)
    (g h : Fin chromosomes → Sample) (position : Fin chromosomes → ℕ → ℝ)
    (params : Parameters) (hchromosomes : 0 < chromosomes)
    (hwindows : ∀ c, 0 < windows c) (hposition : ∀ c, Monotone (position c))
    (hlength : 0 < genomeCM chromosomes windows position) (hthreshold : 0 ≤ params.threshold)
    (hminCM : 0 ≤ params.minCM) (hminCM2 : 0 ≤ params.minCM2) :
    {r : Report chromosomes // Specification chromosomes windows g h position params r}

end WantedExt.Biology.PhaseFreeIBDWanted
