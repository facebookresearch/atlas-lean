/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Regulatory.GEMMStep
public import MathlibExt.Probability.Statistics.FiniteMixtureEM
import Mathlib.Tactic.Linarith

/-!
# From read responsibilities to the GEM positional-prior M-step

For positive read likelihoods, the E-step assigns one unit of mass per read. The positional
prior offsets the sparseness penalty by a scaled motif count. On the resulting effective
counts, `positionalPriorMStep` identifies the unique maximum on the simplex positive on the
surviving events, including boundary points. It uses the strict Gibbs inequality in
`Cslib.Bioinformatics.Regulatory.GEM.mStep_add_spec`; it is not a maximization of the
untruncated log objective, which can grow without bound.

Source: Y. Guo, S. Mahony and D. K. Gifford, “High resolution genome wide binding event
finding and motif discovery reveals transcription factor spatial binding constraints”,
PLoS Computational Biology 8 (2012), e1002638, Methods, “Positional prior generation”
and “Binding event prediction with a positional prior”.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.GEMPositionalPriorMStep

open Finset Real MathlibExt.Probability.FiniteDist
open ProbabilityTheory.FiniteMixtureEM (responsibility responsibility_apply responsibility_nonneg
  sum_responsibility)
open Cslib.Bioinformatics.Regulatory

variable {R E : Type*} [Fintype E]

/-- The read likelihood `∑ m, p m * L n m` in the mixture of Guo–Mahony–Gifford (2012). -/
noncomputable def readLikelihood (p : E → ℝ) (L : R → E → ℝ) (n : R) : ℝ :=
  ∑ m, p m * L n m

/-- The E-step responsibility of event `m` for read `n` (Guo–Mahony–Gifford, 2012).
A read of zero likelihood has a zero row by the division convention. -/
noncomputable def readResponsibility (p : E → ℝ) (L : R → E → ℝ) : R → E → ℝ :=
  responsibility (fun n m => p m * L n m)

/-- The responsibility is the event-weighted spatial likelihood divided by the read likelihood
(Guo–Mahony–Gifford, 2012, binding event prediction). -/
theorem readResponsibility_eq (p : E → ℝ) (L : R → E → ℝ) (n : R) (m : E) :
    readResponsibility p L n m = p m * L n m / readLikelihood p L n :=
  responsibility_apply _ _ _

/-- The responsibilities of any read with strictly positive mixture likelihood sum to one
(Guo–Mahony–Gifford, 2012, E-step). -/
theorem sum_readResponsibility {p : E → ℝ} {L : R → E → ℝ} {n : R}
    (hn : 0 < readLikelihood p L n) : ∑ m, readResponsibility p L n m = 1 :=
  sum_responsibility _ hn.ne'

/-- Under a simplex mixture and nonnegative spatial likelihoods, the responsibilities of a read
of positive likelihood form a probability vector (Guo–Mahony–Gifford, 2012, E-step). -/
theorem isDist_readResponsibility {p : E → ℝ} {L : R → E → ℝ} (hp : IsDist p)
    (hL : ∀ n m, 0 ≤ L n m) {n : R} (hn : 0 < readLikelihood p L n) :
    IsDist (readResponsibility p L n) :=
  ⟨responsibility_nonneg (fun i m => mul_nonneg (hp.1 m) (hL i m)) n,
    sum_readResponsibility hn⟩

/-- The effective count of an event sums its responsibilities over the observed reads
(Guo–Mahony–Gifford, 2012, binding event prediction). -/
noncomputable def effectiveCount [Fintype R] (p : E → ℝ) (L : R → E → ℝ) (m : E) : ℝ :=
  ∑ n, readResponsibility p L n m

/-- When every read has positive likelihood, the effective counts sum to the number of reads
(Guo–Mahony–Gifford, 2012, E-step). -/
theorem sum_effectiveCount [Fintype R] {p : E → ℝ} {L : R → E → ℝ}
    (h : ∀ n, 0 < readLikelihood p L n) : ∑ m, effectiveCount p L m = Fintype.card R := by
  unfold effectiveCount
  rw [sum_comm]
  simp [fun n => sum_readResponsibility (h n)]

/-- The number of bound sequences with at least one enriched k-mer hit whose inferred binding
position is `m` (Guo–Mahony–Gifford, 2012, positional prior generation). -/
def motifSupportCount {S H : Type*} [DecidableEq E] (bound : Finset S)
    (enrichedHits : S → Finset H) (position : S → H → E) (m : E) : ℕ :=
  (bound.filter fun i => m ∈ (enrichedHits i).image (position i)).card

/-- Positional pseudo-count `s μ Cₘ / max C`, where `C` counts motif-supporting bound sequences.
If every count is zero, the pseudo-count is zero (Guo–Mahony–Gifford, 2012, prior generation). -/
noncomputable def positionalPseudoCount (s μ : ℝ) (C : E → ℕ) (m : E) : ℝ :=
  s * μ * ((C m : ℝ) / (univ.sup C : ℕ))

/-- For `s > 0` and `0 ≤ μ < 1`, each count-scaled positional pseudo-count lies in `[0,s)`
(Guo–Mahony–Gifford, 2012, prior generation). -/
theorem positionalPseudoCount_mem {s μ : ℝ} (hs : 0 < s) (hμ : μ ∈ Set.Ico 0 1)
    (C : E → ℕ) (m : E) : positionalPseudoCount s μ C m ∈ Set.Ico 0 s := by
  have hle : C m ≤ univ.sup C := Finset.le_sup (mem_univ m)
  have hratio : (C m : ℝ) / (univ.sup C : ℕ) ≤ 1 := by
    by_cases h : univ.sup C = 0
    · simp [h]
    · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).2
      simpa using (Nat.cast_le.mpr hle : (C m : ℝ) ≤ (univ.sup C : ℕ))
  refine ⟨mul_nonneg (mul_nonneg hs.le hμ.1) (div_nonneg (by positivity) (by positivity)), ?_⟩
  calc positionalPseudoCount s μ C m ≤ s * μ * 1 :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg hs.le hμ.1)
    _ < s := by simpa using mul_lt_mul_of_pos_left hμ.2 hs

/-- The unnormalized negative Dirichlet prior kernel `∏ m, pₘ ^ (-s + αₘ)`, evaluated on the
positive simplex in the GEM model (Guo–Mahony–Gifford, 2012, binding event prediction). -/
noncomputable def priorKernel (s : ℝ) (α p : E → ℝ) : ℝ := ∏ m, p m ^ (-s + α m)

/-- On positive coordinates, adding the log prior kernel to the expected count log-likelihood
produces the untruncated coefficients `Nₘ - s + αₘ` (Guo–Mahony–Gifford, 2012, M-step). -/
theorem log_priorKernel_add (s : ℝ) (α N p : E → ℝ) (hp : ∀ m, 0 < p m) :
    log (priorKernel s α p) + ∑ m, N m * log (p m) =
      ∑ m, (N m - s + α m) * log (p m) := by
  rw [priorKernel, Real.log_prod (fun m _ => (Real.rpow_pos_of_pos (hp m) _).ne'),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [Real.log_rpow (hp m)]
  ring

omit [Fintype E] in
/-- The GPS surviving weight at the motif-adjusted count is `max 0 (Nₘ - s + αₘ)`
(Guo–Mahony–Gifford, 2012, binding event prediction). -/
theorem adjustedWeight_eq (s : ℝ) (α N : E → ℝ) (m : E) :
    GPS.survivorWeight s (N + α) m = max 0 (N m - s + α m) := by
  rw [GPS.survivorWeight, Pi.add_apply, max_comm]
  congr 1
  ring

/-- The truncated GPS objective at motif-adjusted counts sums `wₘ log xₘ` over the positive
weights alone (Guo–Mahony–Gifford, 2012, binding event prediction). -/
theorem truncatedQ_eq_sum_survivors (s : ℝ) (α N x : E → ℝ) :
    GPS.truncatedQ s (N + α) x =
      ∑ m ∈ univ.filter (fun j => 0 < GPS.survivorWeight s (N + α) j),
        GPS.survivorWeight s (N + α) m * log (x m) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro m _ hm
  have h := GPS.survivorWeight_nonneg s (N + α) m
  have hn : ¬ 0 < GPS.survivorWeight s (N + α) m := fun hp =>
    hm (mem_filter.mpr ⟨mem_univ m, hp⟩)
  rw [le_antisymm (le_of_not_gt hn) h, zero_mul]

/-- For read-derived effective counts `N` and `0 ≤ αₘ < s`, suppose some `Nₘ > s - αₘ`.
The normalized truncated weights `q` form a simplex vector, positive on the positive weights,
zero exactly at or below the threshold (in particular at zero read count). Among simplex
vectors positive on those weights, `q` attains the largest truncated objective, and equality
holds only at `q`. This is the strict Gibbs characterization of the update of Guo–Mahony–Gifford
(2012), Methods, “Binding event prediction with a positional prior”. -/
theorem positionalPriorMStep [Fintype R] (p : E → ℝ) (L : R → E → ℝ) (s : ℝ) (α : E → ℝ)
    (hα : ∀ m, α m ∈ Set.Ico 0 s) (hsurv : ∃ m, s - α m < effectiveCount p L m) :
    let N := effectiveCount p L
    let w := GPS.survivorWeight s (N + α)
    let q := GPS.mStep s (N + α)
    let Q := fun x : E → ℝ => ∑ m ∈ univ.filter (fun j => 0 < w j), w m * log (x m)
    (∀ m, q m = w m / ∑ j, w j) ∧ IsDist q ∧ (∀ m, 0 < w m → 0 < q m) ∧
      (∀ m, q m = 0 ↔ N m ≤ s - α m) ∧ (∀ m, N m = 0 → q m = 0) ∧
      ∀ x : E → ℝ, IsDist x → (∀ m, 0 < w m → 0 < x m) →
        Q x ≤ Q q ∧ (Q x = Q q ↔ x = q) := by
  let N := effectiveCount p L
  let w := GPS.survivorWeight s (N + α)
  let q := GPS.mStep s (N + α)
  obtain ⟨hdist, hstrict, hzero⟩ := GEM.mStep_add_spec hsurv
  have hw (m : E) : 0 < w m ↔ s - α m < N m := by
    dsimp only [w]
    simp only [adjustedWeight_eq, lt_max_iff, lt_self_iff_false, false_or]
    constructor <;> intro h <;> linarith
  refine ⟨fun _ => rfl, hdist, fun m hm => ?_, hzero, fun m hm => ?_, fun x hx hpos => ?_⟩
  · apply lt_of_le_of_ne (hdist.1 m)
    exact fun he => (not_le.mpr ((hw m).1 hm)) ((hzero m).1 he.symm)
  · apply (hzero m).2
    change N m ≤ s - α m
    rw [show N m = 0 from hm]
    exact sub_nonneg.mpr (hα m).2.le
  · change (_ ≤ _ ∧ (_ = _ ↔ x = q))
    simp only [← truncatedQ_eq_sum_survivors]
    by_cases he : x = q
    · subst x
      exact ⟨le_rfl, iff_of_true rfl rfl⟩
    · have hlt := hstrict x hx.1 hx.2 (fun m h => hpos m ((hw m).2 h)) he
      exact ⟨hlt.le, iff_of_false hlt.ne he⟩

/-- If some `Nₘ < s - αₘ` and there is another event, the untruncated log objective is
unbounded above on the positive simplex even with coordinate `m` constrained to `(0, ε)`.
This distinguishes it from the truncated update of Guo–Mahony–Gifford (2012). -/
theorem untruncated_unbounded [Nontrivial E] (s : ℝ) (α N : E → ℝ) (m : E)
    (hm : N m < s - α m) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E → ℝ, IsDist x ∧ (∀ j, 0 < x j) ∧ x m < ε ∧
      B < ∑ j, (N j - s + α j) * log (x j) := by
  classical
  let b := fun j => N j - s + α j
  have hneg : 0 < -b m := by dsimp [b]; linarith
  let K := |∑ j, b j| * log (Fintype.card E)
  obtain ⟨t, ht⟩ := exists_gt (max (max 0 (-log ε)) ((B + K) / -b m))
  have ht₁ := (le_max_left _ _).trans_lt ht
  have ht₀ : 0 < t := (le_max_left _ _).trans_lt ht₁
  have htε : -log ε < t := (le_max_right _ _).trans_lt ht₁
  have htB : B + K < t * -b m :=
    (div_lt_iff₀ hneg).mp ((le_max_right _ _).trans_lt ht)
  -- Shrink the raw weight at m; every other event retains raw weight one.
  let v (j : E) : ℝ := if j = m then exp (-t) else 1
  let Z := ∑ j, v j
  have hv (j : E) : 0 < v j := by dsimp [v]; split <;> positivity
  obtain ⟨k, hk⟩ := exists_ne m
  have hZ : 1 ≤ Z := by
    simpa [v, hk] using (single_le_sum (fun j _ => (hv j).le) (mem_univ k))
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hZcard : Z ≤ Fintype.card E := by
    calc Z ≤ ∑ _j : E, (1 : ℝ) := sum_le_sum fun j _ => by
          dsimp [v]
          split
          · exact exp_le_one_iff.mpr (by linarith)
          · exact le_rfl
      _ = _ := by simp
  refine ⟨fun j => v j / Z,
    ⟨fun j => (div_pos (hv j) hZpos).le, ?_⟩, fun j => div_pos (hv j) hZpos, ?_, ?_⟩
  · rw [← sum_div, div_self hZpos.ne']
  · apply (div_le_self (hv m).le hZ).trans_lt
    change (if m = m then exp (-t) else 1) < ε
    simpa [Real.exp_log hε] using Real.exp_lt_exp.mpr (show -t < log ε by linarith)
  · have hsum : ∑ j, b j * log (v j / Z) = b m * (-t) - (∑ j, b j) * log Z := by
      simp only [log_div (hv _).ne' hZpos.ne', mul_sub, sum_sub_distrib, ← sum_mul]
      congr 1
      calc ∑ j, b j * log (v j) = b m * log (v m) := by
              apply sum_eq_single m
              · intro j _ hj
                simp [v, hj]
              · simp
        _ = _ := by simp [v]
    have hpen : (∑ j, b j) * log Z ≤ K :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg hZ)).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log hZpos hZcard) (abs_nonneg _))
    change B < ∑ j, b j * log (v j / Z)
    rw [hsum]
    linarith

end Domains.Biology.Bioinformatics.GEMPositionalPriorMStep
