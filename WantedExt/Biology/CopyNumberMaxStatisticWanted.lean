/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.MultipleTesting.MonteCarloPermutationPValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Max-statistic permutation p-values for copy-number aberration units -/

@[expose] public section

namespace WantedExt.Biology.CopyNumberMaxStatisticWanted

open MeasureTheory
open MathlibExt.Probability.Statistics.MultipleTesting

/-- Tumour-by-ordered-probe log copy-number ratios, with indices starting at zero. -/
abbrev CopyNumberMatrix (N M : ℕ) := Fin N → Fin M → ℝ

/-- Amplifications use upper tails; deletions use lower tails. -/
inductive Tail
  | amplification
  | deletion
  deriving DecidableEq

/-- Orient the statistic so that larger values are more aberrant. -/
def oriented (d : Tail) (x : ℝ) : ℝ :=
  match d with
  | .amplification => x
  | .deletion => -x

/-- Keep entries meeting the oriented threshold and replace the others by zero.
For deletions, an oriented threshold `θ` means a raw cutoff of `-θ`. -/
noncomputable def thresholded {N M : ℕ} (d : Tail) (θ : ℝ)
    (A : CopyNumberMatrix N M) : CopyNumberMatrix N M :=
  fun n m => if θ ≤ oriented d (A n m) then A n m else 0

/-- Across-tumour mean of a probe. -/
noncomputable def columnMean {N M : ℕ} (X : CopyNumberMatrix N M) (m : Fin M) : ℝ :=
  (∑ n, X n m) / N

/-- Sum of squared deviations of a probe across tumours. -/
noncomputable def columnEnergy {N M : ℕ} (X : CopyNumberMatrix N M) (m : Fin M) : ℝ :=
  ∑ n, (X n m - columnMean X m) ^ 2

/-- Across-tumour Pearson correlation. The theorem requires positive energies wherever
adjacent aberrant probes are compared; real division is totalized elsewhere. -/
noncomputable def pearson {N M : ℕ} (X : CopyNumberMatrix N M) (a b : Fin M) : ℝ :=
  (∑ n, (X n a - columnMean X a) * (X n b - columnMean X b)) /
    Real.sqrt (columnEnergy X a * columnEnergy X b)

/-- A CNA probe meets the oriented aberration threshold in at least one tumour. -/
def IsCNAProbe {N M : ℕ} (d : Tail) (θ : ℝ) (A : CopyNumberMatrix N M)
    (m : Fin M) : Prop :=
  ∃ n : Fin N, θ ≤ oriented d (A n m)

/-- Adjacent CNA probes remain joined when their across-tumour Pearson correlation
meets `θρ`. -/
def Joined {N M : ℕ} (d : Tail) (θ θρ : ℝ) (A : CopyNumberMatrix N M)
    (j : ℕ) : Prop :=
  ∃ a b : Fin M, a.val = j ∧ b.val = j + 1 ∧
    IsCNAProbe d θ A a ∧ IsCNAProbe d θ A b ∧
    θρ ≤ pearson (thresholded d θ A) a b

/-- A CNA unit is a maximal nonempty genome-wide run of CNA probes, cut at each
adjacent correlation below `θρ`. Its interval is shared by all tumours. -/
def IsCNAUnit {N M : ℕ} (d : Tail) (θ θρ : ℝ) (A : CopyNumberMatrix N M)
    (k L : ℕ) : Prop :=
  0 < L ∧ k + L ≤ M ∧
    (∀ m : Fin M, k ≤ m.val → m.val < k + L → IsCNAProbe d θ A m) ∧
    (∀ j : ℕ, k ≤ j → j + 1 < k + L → Joined d θ θρ A j) ∧
    (k = 0 ∨ ¬ Joined d θ θρ A (k - 1)) ∧
    ¬ Joined d θ θρ A (k + L - 1)

/-- Mean log ratio over all tumours and the consecutive probes `k, …, k + L - 1`.
The statistical interpretation requires `N,L > 0` and `k + L ≤ M`. -/
noncomputable def unitScore {N M : ℕ} (X : CopyNumberMatrix N M) (k L : ℕ) : ℝ :=
  (∑ n, ∑ m ∈ (Finset.univ.filter fun m : Fin M => k ≤ m.val ∧ m.val < k + L),
    X n m) / ((L : ℝ) * N)

/-- Minimum raw score over all consecutive length-`L` windows when `L ≤ M`. -/
noncomputable def minimumWindowScore {N M : ℕ} (L : ℕ)
    (X : CopyNumberMatrix N M) : ℝ := by
  classical
  let W : Finset (Fin (M - L + 1)) := Finset.univ
  have hW : W.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact W.inf' hW (fun k => unitScore X k.val L)

/-- Maximum oriented score over all consecutive length-`L` windows, including uncalled
windows. For deletions this is the negative of the minimum raw window score.
The theorem assumes `L ≤ M`, giving exactly `M - L + 1` valid starts. -/
noncomputable def extremeScore {N M : ℕ} (d : Tail) (L : ℕ)
    (X : CopyNumberMatrix N M) : ℝ := by
  classical
  let W : Finset (Fin (M - L + 1)) := Finset.univ
  have hW : W.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact match d with
    | .amplification => W.sup' hW (fun k => unitScore X k.val L)
    | .deletion => -minimumWindowScore L X

/-- The adjusted unit p-value uses inclusive comparisons and the plus-one correction.
Coordinate `0` is observed and coordinates `t.succ` are the `T` positional permutations. -/
noncomputable def adjustedPValue {N M T : ℕ} (d : Tail) (L : ℕ)
    (X : Fin (T + 1) → CopyNumberMatrix N M) (k : ℕ) : ℝ :=
  (1 + ((Finset.univ.filter fun t : Fin T =>
    oriented d (unitScore (X 0) k L) ≤ extremeScore d L (X t.succ)).card : ℝ)) /
    (T + 1)

/-- Each sample's probe permutation moves its row segment over every already-called
genome-wide CNA unit as an intact, ordered consecutive block within that sample. -/
def RelocatesUnits {N M : ℕ} (d : Tail) (θ θρ : ℝ) (A X Y : CopyNumberMatrix N M)
    (π : Fin N → Equiv.Perm (Fin M)) : Prop :=
  (∀ n m, Y n (π n m) = X n m) ∧
    ∀ n k L, IsCNAUnit d θ θρ A k L →
      ∃ k' : ℕ, k' + L ≤ M ∧
        ∀ m : Fin M, k ≤ m.val → m.val < k + L →
          (π n m).val + k = k' + m.val

/-- Under the global null of no recurrent aberration, jointly exchangeable observed and
permuted thresholded matrices yield valid max-statistic adjusted p-values and family-wise
error at most `u` over all observed genome-wide CNA units of a fixed length `L`.
Validity also holds for any data-dependent choice of a valid length-`L` window.

`A` contains the raw log ratios; `hobserved` applies the threshold. A CNA probe is aberrant
in at least one tumour. Units are called once across all tumours using `IsCNAUnit`, and
`hrelocation` preserves each sample's row segment over every unit as an intact block within
that sample. Positive `N,L`, `L ≤ M`, measurability and positive Pearson energies at adjacent
CNA probes specify the statistical domains of the scores, maxima and correlations.
The null assumption `hexchangeable` is invariance of the full joint matrix law under every
permutation of its `T + 1` coordinates. The imported
`isValidPValue_monteCarloPermutationPValue` supplies the related finite-group Monte Carlo
validity result; joint exchangeability is retained here without an independence restriction.

For `d = Tail.deletion`, the comparison is equivalently the minimum permuted raw window
score being at most the observed raw unit score. The same validity and FWER conclusions
therefore apply to left tails. Each tail and length is a separate global-null family.
Inclusive comparisons and the plus-one correction allow ties, repeated or identity
permutations, and `T = 0`.

Source: X. Yuan et al., "Genome-wide identification of significant aberrations in cancer
genome", BMC Genomics 13 (2012), 342, Definitions 1–2, equations (1)–(4) and Algorithm 1,
https://doi.org/10.1186/1471-2164-13-342. -/
public theorem_wanted isValidPValue_maxStatistic {Ω : Type*} [MeasurableSpace Ω]
    (N M L T : ℕ) (hN : 0 < N) (hL : 0 < L) (hLM : L ≤ M)
    (d : Tail) (θ θρ : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → CopyNumberMatrix N M)
    (X : Ω → Fin (T + 1) → CopyNumberMatrix N M)
    (hA : Measurable A) (hX : Measurable X)
    (hobserved : ∀ ω, X ω 0 = thresholded d θ (A ω))
    (hPearson : ∀ ω (a b : Fin M), b.val = a.val + 1 →
      IsCNAProbe d θ (A ω) a → IsCNAProbe d θ (A ω) b →
      0 < columnEnergy (X ω 0) a ∧ 0 < columnEnergy (X ω 0) b)
    (π : Ω → Fin T → Fin N → Equiv.Perm (Fin M))
    (hrelocation : ∀ ω t, RelocatesUnits d θ θρ (A ω) (X ω 0) (X ω t.succ) (π ω t))
    (hexchangeable : ∀ e : Equiv.Perm (Fin (T + 1)),
      Measure.map (fun ω i => X ω (e i)) μ = Measure.map X μ) :
    (∀ k : Ω → ℕ, (∀ ω, k ω + L ≤ M) →
      IsValidPValue μ (fun ω => adjustedPValue d L (X ω) (k ω))) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      μ {ω | ∃ k : ℕ, IsCNAUnit d θ θρ (A ω) k L ∧
        adjustedPValue d L (X ω) k ≤ u} ≤ ENNReal.ofReal u) ∧
    (d = Tail.deletion → ∀ ω k,
      adjustedPValue d L (X ω) k =
        (1 + ((Finset.univ.filter fun t : Fin T =>
          minimumWindowScore L (X ω t.succ) ≤ unitScore (X ω 0) k L).card : ℝ)) /
          (T + 1))

end WantedExt.Biology.CopyNumberMaxStatisticWanted
