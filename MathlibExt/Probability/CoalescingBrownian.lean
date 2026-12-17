/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Block occupation lengths for coalescing Brownian paths

Labels are zero-based. A path with label `i` is translated by `(i + 1) / n`, so zero-start
inputs begin on this grid. The Brownian drivers start at zero and are continuous almost surely.
The line coordinate is real; the circle coordinate is measured in turns modulo one, with
variance `t` in the real lift, not in radians. For continuous paths, the contact set with
finitely many lower labels is closed. If nonempty it has a first time, at which the new path
can join an older one without breaking continuity. On continuous paths from the ordered grid,
coalescing paths cannot cross: blocks are consecutive (cyclically on the circle). This is why
summing consecutive-run durations gives the full size-class length almost surely. The
definition sums runs, not arbitrary subsets, on exceptional inputs too. Length is elapsed time.

Source: Y. Shuai, “The site frequency spectrum for coalescing Brownian motion”,
*Stochastic Processes and their Applications* 180 (2025), 104521. The path and run definitions
follow §§1.2–1.3 of [arXiv:2308.07533v1](https://arxiv.org/abs/2308.07533v1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory.CoalescingBrownian

/-- The line, or the circle of circumference one in turn coordinates. -/
inductive Geometry | line | circle deriving DecidableEq

/-- The position space, with the periodic identification only in the circular case. -/
abbrev Geometry.Space : Geometry → Type
  | .line => ℝ
  | .circle => AddCircle (1 : ℝ)

/-- Project a lifted coordinate, without changing the clock. -/
def Geometry.project : (g : Geometry) → ℝ → g.Space
  | .line, x => x
  | .circle, x => (x : AddCircle (1 : ℝ))

/-- Independent standard real Brownian drivers. Independence is of the paths, not merely
of positions at each individual time. No independence between different sample sizes is used. -/
structure Drivers (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  /-- Centered real paths in the original time units. -/
  noise : Fin n → ℝ≥0 → Ω → ℝ
  /-- Standard Brownian law and almost-sure continuity. -/
  brownian : ∀ i, IsBrownianReal (noise i) P
  /-- Mutual independence of the driving processes. -/
  independent : iIndepFun (fun i ω t => noise i t ω) P

/-- Independent copies on a finite product give drivers for every row size. The input
is a single standard Brownian motion with measurable coordinates, not any assumption
about collisions or block lengths. -/
noncomputable def Drivers.ofProduct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (n : ℕ) : Drivers n (Measure.pi fun _ : Fin n => P) where
  noise i t ω := B t (ω i)
  brownian i := by
    have h := measurePreserving_eval (fun _ : Fin n => P) i
    exact { hasLaw := fun I => (hB.hasLaw I).comp h.hasLaw,
            cont := h.quasiMeasurePreserving.ae hB.cont }
  independent := iIndepFun_pi (μ := fun _ : Fin n => P) (X := fun _ ω t => B t ω)
    (fun _ => (Measurable.of_eval hm).aemeasurable)

/-- Insert label `i` among the already coalesced lower labels. If their contact times
have a minimum, follow its least matching lower label from that time onward. If there is
no contact, or the infimum is not attained, keep the input path. -/
noncomputable def attachPath {n : ℕ} {E : Type*} (x : Fin n → ℝ≥0 → E) (i : Fin n) :
    Fin n → ℝ≥0 → E := by
  classical
  let τ := sInf {t | ∃ j < i, x i t = x j t}
  let hits := Finset.univ.filter fun j => j < i ∧ x i τ = x j τ
  exact Function.update x i fun t =>
    if h : hits.Nonempty then if τ ≤ t then x (hits.min' h) t else x i t else x i t

/-- After its first meeting a label follows the least lower label at that meeting, even
at times when their original drivers would have separated. -/
theorem attachPath_after {n : ℕ} {E : Type*} (x : Fin n → ℝ≥0 → E) {i j : Fin n} {s t : ℝ≥0}
    (hs : IsLeast {u | ∃ k < i, x i u = x k u} s)
    (hj : IsLeast {k | k < i ∧ x i s = x k s} j) (hst : s ≤ t) :
    attachPath x i i t = x j t := by
  classical
  let H := Finset.univ.filter fun k => k < i ∧ x i s = x k s
  have hmem : j ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩
  have hne : H.Nonempty := ⟨j, hmem⟩
  have hmin : H.min' hne = j := le_antisymm (H.min'_le _ hmem)
    (hj.2 (Finset.mem_filter.mp (H.min'_mem hne)).2)
  simp only [attachPath, Function.update_self, hs.csInf_eq]
  change (if h : H.Nonempty then if s ≤ t then x (H.min' h) t else x i t else x i t) = x j t
  rw [dite_eq_left hne, ite_eq_left hst, hmin]

/-- If the new path never meets a lower label it keeps its original driver. -/
theorem attachPath_of_no_contact {n : ℕ} {E : Type*} (x : Fin n → ℝ≥0 → E) (i : Fin n)
    (h : ∀ t, ¬ ∃ k < i, x i t = x k t) : attachPath x i = x := by
  classical
  have hempty (s : ℝ≥0) : (Finset.univ.filter fun k => k < i ∧ x i s = x k s) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact h s ⟨k, (Finset.mem_filter.mp hk).2⟩
  simp [attachPath, hempty]

/-- Coalesce in increasing label priority. Earlier paths are not modified by later labels. -/
noncomputable def coalesce {n : ℕ} {E : Type*} (x : Fin n → ℝ≥0 → E) : Fin n → ℝ≥0 → E :=
  (List.finRange n).foldl attachPath x

/-- Translate input path `i` by `(i+1)/n`, then project before testing for collisions.
The grid gives the initial positions when all displacements start at zero, as they do almost
surely for Brownian drivers. On the circle, lifts meet when they differ by an integer. -/
noncomputable def gridPaths {n : ℕ} (g : Geometry) (b : Fin n → ℝ≥0 → ℝ) :
    Fin n → ℝ≥0 → g.Space :=
  coalesce fun i t => g.project (((i.val : ℝ) + 1) / n + b i t)

/-- Actual coalescing paths driven by a Brownian row at the specified outcome. -/
noncomputable def Drivers.paths {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (D : Drivers n P) (g : Geometry) (ω : Ω) : Fin n → ℝ≥0 → g.Space :=
  gridPaths g fun i t => D.noise i t ω

/-- The consecutive run of `m` labels beginning at `i`. An overhanging linear run is
empty, not truncated to a smaller block. Circular runs wrap around the last label. -/
def run (g : Geometry) (n i m : ℕ) : Finset (Fin n) :=
  match g with
  | .line => Finset.univ.filter fun j => i + m ≤ n ∧ i ≤ j.val ∧ j.val < i + m
  | .circle => Finset.univ.filter fun j => i < n ∧ (j.val + n - i) % n < m

/-- A whole block of the equality partition of positions, not just a subset of a block. -/
def IsBlock {E : Type*} {n : ℕ} (x : Fin n → E) (A : Finset (Fin n)) : Prop :=
  ∃ i ∈ A, ∀ j, x j = x i ↔ j ∈ A

/-- Elapsed nonnegative time for which precisely `A` is one block. The measure is ordinary
Lebesgue length on the real time axis, restricted to nonnegative times. -/
noncomputable def occupation {E : Type*} {n : ℕ} (x : Fin n → ℝ≥0 → E) (A : Finset (Fin n)) :
    ℝ≥0∞ := volume {t : ℝ | 0 ≤ t ∧ IsBlock (fun j => x j t.toNNReal) A}

/-- Time occupied by the specified run in the coalesced paths. Only proper, nonempty
runs enter the spectrum. Outside `1 ≤ m < n` the function is extended by zero. -/
noncomputable def Drivers.branchLength {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (D : Drivers n P) (g : Geometry) (i m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if 0 < m ∧ m < n then occupation (D.paths g ω) (run g n i m) else 0

/-- The sum, over the starting labels `i < n`, of `D.branchLength g i m ω`: the time for which the
run of `m` labels starting at `i` (cyclic on the circle) is exactly one block, and zero unless
`0 < m < n`. A nonconsecutive block on an exceptional input does not enter the sum. -/
noncomputable def Drivers.totalLength {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (D : Drivers n P) (g : Geometry) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, D.branchLength g i m ω

/-- The empty set is never a block, hence has zero occupation time even on infinite paths. -/
theorem occupation_empty {E : Type*} {n : ℕ} (x : Fin n → ℝ≥0 → E) : occupation x ∅ = 0 := by
  simp [occupation, IsBlock]

/-- A linear run extending past the last label has no branch. -/
theorem Drivers.branchLength_overhang {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n i m : ℕ} (D : Drivers n P) (h : n < i + m) (ω : Ω) : D.branchLength .line i m ω = 0 := by
  simp [Drivers.branchLength, run, not_le_of_gt h, occupation_empty]

/-- The upper-tail event for `n` times a nonnegative, possibly infinite, length at a finite
real threshold `ε > 0`. Equality is included; an infinite length is in the event for `n > 0`.
The comparison takes place in the extended nonnegative reals, without converting the length. -/
def scaledLengthTail {Ω : Type*} (n : ℕ) (ε : ℝ) (L : Ω → ℝ≥0∞) : Set Ω :=
  {ω | ENNReal.ofReal ε ≤ (n : ℝ≥0∞) * L ω}

/-- For a.e. measurable linear interior run lengths, each of extended mean `1/n²`, the
extended mean of their sum is `(n−m−1)/n²`. The zero-based starts satisfy `1 ≤ i < n−m`;
the numerator uses truncated natural subtraction, so an empty interior contributes zero. -/
theorem Drivers.interior_mean_of_branch_means {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (D : Drivers n P)
    (hMeas : ∀ i ∈ Finset.Ico 1 (n - m), AEMeasurable (D.branchLength .line i m) P)
    (hMean : ∀ i ∈ Finset.Ico 1 (n - m),
      ∫⁻ ω, D.branchLength .line i m ω ∂P = 1 / (n : ℝ≥0∞) ^ 2) :
    (∫⁻ ω, ∑ i ∈ Finset.Ico 1 (n - m), D.branchLength .line i m ω ∂P) =
      ((n - m - 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) ^ 2 := by
  rw [lintegral_finsetSum' _ hMeas, Finset.sum_congr rfl hMean, Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- A single infinite-mean edge suffices for the infinite mean of the whole class; no
independence or integrability of the summands is needed. -/
theorem Drivers.total_mean_of_edge_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (D : Drivers n P) (hn : 0 < n)
    (hEdge : ∫⁻ ω, D.branchLength .line 0 m ω ∂P = ⊤) :
    ∫⁻ ω, D.totalLength .line m ω ∂P = ⊤ := by
  apply top_unique
  rw [← hEdge]
  exact lintegral_mono fun ω => Finset.single_le_sum
    (f := fun i => D.branchLength .line i m ω) (fun _ _ => zero_le) (Finset.mem_range.mpr hn)

/-- On any fixed realization with finite class length, independently Poisson-mark each
run at rate `θ` per unit time. Summing the run counts gives the Poisson law with parameter
`θ L`, not a Poisson law with a length averaged over realizations. -/
theorem Drivers.map_sum_marks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (D : Drivers n P) (g : Geometry) (m : ℕ) (θ : ℝ≥0) (ω : Ω)
    (hfin : D.totalLength g m ω ≠ ⊤) :
    (piPoissonKernel (Fin n) (fun i => θ * (D.branchLength g i.val m ω).toNNReal)).map
      (fun k => ∑ i, k i) = poissonMeasure (θ * (D.totalLength g m ω).toNNReal) := by
  rw [piPoissonKernel_apply, map_sum_pi_poissonMeasure, ← Finset.mul_sum]
  congr 2
  rw [Drivers.totalLength, ENNReal.toNNReal_sum (ENNReal.sum_ne_top.mp hfin)]
  exact Fin.sum_univ_eq_sum_range (fun i => (D.branchLength g i m ω).toNNReal) n

/-- After averaging the independent run counts over the Brownian paths, the mass at `k`
is a mixture of Poisson masses. Finiteness here is almost sure, **not** integrability. -/
theorem Drivers.mark_mixture_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (D : Drivers n P) (g : Geometry) (m : ℕ) (θ : ℝ≥0) (k : ℕ)
    (hMeas : ∀ i ∈ Finset.range n, AEMeasurable (D.branchLength g i m) P)
    (hfin : ∀ᵐ ω ∂P, D.totalLength g m ω ≠ ⊤) :
    (P.bind fun ω =>
      (piPoissonKernel (Fin n) (fun i => θ * (D.branchLength g i.val m ω).toNNReal)).map
        (fun z => ∑ i, z i)) {k} = ∫⁻ ω, ENNReal.ofReal
          (Real.exp (-(θ * (D.totalLength g m ω).toReal)) *
            (θ * (D.totalLength g m ω).toReal) ^ k / k.factorial) ∂P := by
  have hl : AEMeasurable (D.totalLength g m) P := Finset.aemeasurable_fun_sum _ hMeas
  have h : AEMeasurable (fun ω => poissonMeasure (θ * (D.totalLength g m ω).toNNReal)) P :=
    measurable_poissonMeasure.comp_aemeasurable (aemeasurable_const.mul hl.ennreal_toNNReal)
  rw [Measure.bind_congr_right (hfin.mono fun ω hω => D.map_sum_marks g m θ ω hω),
    Measure.bind_apply (measurableSet_singleton k) h]
  simp only [poissonMeasure_singleton, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal]

/-- Fix a rate `θ ≥ 0`. If `n Lₙ,ₘ.toReal → 1` in probability, then `n` times the mean
under `Poisson(θ Lₙ,ₘ.toNNReal)` converges **to `θ`** in probability. For finite lengths this
is the conditional mean under independent Poisson marking. It is not the realized count or
its unconditional mean. Both conversions assign zero to an infinite length. -/
theorem scaled_mark_mean_of_weakLaw {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (D : ∀ n, Drivers n (P n)) (g : Geometry) (m : ℕ)
    (θ : ℝ≥0) (h : ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n =>
      P n {ω | ε ≤ |(n : ℝ) * ((D n).totalLength g m ω).toReal - 1|}) Filter.atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n => P n {ω | ε ≤ |(n : ℝ) *
      (∫ k : ℕ, (k : ℝ) ∂poissonMeasure (θ * ((D n).totalLength g m ω).toNNReal)) - θ|})
        Filter.atTop (nhds 0) := by
  intro ε hε
  simp only [integral_natCast_poissonMeasure, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal]
  rcases eq_or_lt_of_le θ.coe_nonneg with hzero | hpos
  · simp [← hzero, not_le_of_gt hε]
  · have hset (n : ℕ) : {ω | ε ≤ |(n : ℝ) * (θ * ((D n).totalLength g m ω).toReal) - θ|} =
        {ω | ε / θ ≤ |(n : ℝ) * ((D n).totalLength g m ω).toReal - 1|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, div_le_iff₀ hpos]
      rw [show (n : ℝ) * (θ * ((D n).totalLength g m ω).toReal) - θ =
        ((n : ℝ) * ((D n).totalLength g m ω).toReal - 1) * θ by ring,
        abs_mul, abs_of_pos hpos]
    simp_rw [hset]
    exact h (ε / θ) (div_pos hε hpos)

end ProbabilityTheory.CoalescingBrownian
