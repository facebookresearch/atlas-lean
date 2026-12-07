/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.JukesCantor
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Data.Nat.Choose.Basic

/-! # Mode of the k-mismatch extension length distribution -/

@[expose] public section

namespace WantedExt.Biology.KMismatchExtensionWanted

open MeasureTheory ProbabilityTheory

/-- Number of mismatches in a prefix of length `m` of a comparison stream. -/
def mismatchCount (matchAt : ℕ → Bool) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun t => matchAt t = false).card

/-- Length of the exact prefix, ending immediately before its first mismatch. -/
noncomputable def exactMatchLength (matchAt : ℕ → Bool) : ℕ :=
  sInf {m | matchAt m = false}

/-- After skipping the mismatch ending the exact prefix, the extension ends immediately
before the next `(k + 1)`-st mismatch and thus contains exactly `k` mismatches. -/
noncomputable def extensionLength (matchAt : ℕ → Bool) (k : ℕ) : ℕ :=
  sInf {m | mismatchCount (fun t => matchAt (exactMatchLength matchAt + 1 + t)) (m + 1) = k + 1}

/-- Mass at total length `m` of an extension allowing `k` mismatches, for match probability `r`.
The shifted length `m - k` counts matches before the `(k + 1)`-st mismatch. -/
noncomputable def extensionMass (r : ℝ) (k m : ℕ) : ℝ :=
  (m.choose k : ℝ) * r ^ (m - k) * (1 - r) ^ (k + 1)

/-- A mode on the support of the extension length distribution. -/
def IsExtensionMode (r : ℝ) (k m : ℕ) : Prop :=
  k ≤ m ∧ IsMaxOn (extensionMass r k) (Set.Ici k) m

/-- Upper endpoint estimate obtained from a putative homologous peak at length `m`. -/
noncomputable def estimateMatchProbability (k m : ℕ) : ℝ :=
  ((m : ℝ) + 1 - k) / ((m : ℝ) + 1)

/-- Jukes–Cantor estimate from the proportion of differing sites. It is meaningful when
the estimated matching probability lies in `(1 / 4, 1]`. -/
noncomputable def estimateSubstitutions (k m : ℕ) : ℝ :=
  MathlibExt.Biology.Phylogenetics.JukesCantor.jcDistance (1 - estimateMatchProbability k m)

/-- The gap-free extension following a longest exact match, with ties resolved against the
homologous position, has a mixture of two negative binomial length laws. Both component laws
are unimodal; their recurrences give exact integer mode bounds and the homologous peak
estimate of the matching probability.

The equal-length, no-indel model is represented at a fixed starting position `i` by `L`
candidate alignment streams. `matchAt j t` compares positions `i + t` and `j + t`. Independent
Boolean comparisons implement the page's idealized pairwise match model. The fixed selection
rule examines only the exact-prefix lengths, so tie-breaking cannot inspect future extensions.
Infinite streams and almost-surely unbounded mismatch counts implement the instruction to ignore
sequence-end effects; no bounded finite DNA string is asserted to have an unbounded extension law.
The nondegenerate domains `0 < p < 1` and `0 < q < 1` make the increase thresholds exact.
Components here are normalized laws, before multiplication by the selection probabilities.
The mode interval specifies precisely the page's peaks "near `k / (1 - r) - 1`", including
adjacent tied modes. The estimator bound applies when a positive empirical peak identifies
a homologous mode; smoothing and identification of a second peak remain empirical steps.
For `k = 0`, the mode is zero and the upper endpoint estimate need not be accurate.
When `p > 1 / 4`, the mode-based estimated proportion of differing sites is in the
Jukes–Cantor domain `[0, 3 / 4)`.

Source: B. Morgenstern, S. Schöbel, and C.-A. Leimeister, "Phylogeny reconstruction based on
the length distribution of k-mismatch common substrings", Algorithms for Molecular Biology
12 (2017), Theorem 2 and Equations 16–19, https://doi.org/10.1186/s13015-017-0118-8. -/
public theorem_wanted extension_distribution_and_modes
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : ℕ) (i : Fin L) (p q : ℝ) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (matchAt : Fin L → ℕ → Ω → Bool) (jStar : Ω → Fin L)
    (select : (Fin L → ℕ) → Fin L)
    (hMeasurable : ∀ j t, Measurable (matchAt j t))
    (hIndependent : iIndepFun (fun a : Fin L × ℕ => matchAt a.1 a.2) μ)
    (hMatchProbability : ∀ j t,
      μ.real {ω | matchAt j t ω = true} = if j = i then p else q)
    (hNoEnds : ∀ᵐ ω ∂μ, ∀ j : Fin L, ∀ k : ℕ,
      ∃ m : ℕ, k < mismatchCount (fun t => matchAt j t ω) m)
    (hSelectionMeasurable : Measurable jStar)
    (hPrefixSelection : ∀ᵐ ω ∂μ,
      jStar ω = select (fun j => exactMatchLength (fun t => matchAt j t ω)))
    (hLongest : ∀ᵐ ω ∂μ, ∀ j : Fin L,
      exactMatchLength (fun t => matchAt j t ω) ≤
        exactMatchLength (fun t => matchAt (jStar ω) t ω))
    (hTies : ∀ᵐ ω ∂μ,
      (∃ j : Fin L, j ≠ i ∧ exactMatchLength (fun t => matchAt j t ω) =
        exactMatchLength (fun t => matchAt (jStar ω) t ω)) → jStar ω ≠ i) :
    (∀ k m : ℕ, k ≤ m →
      μ.real {ω | extensionLength (fun t => matchAt (jStar ω) t ω) k = m} =
        μ.real {ω | jStar ω = i} * extensionMass p k m +
          μ.real {ω | jStar ω ≠ i} * extensionMass q k m) ∧
    (μ.real {ω | jStar ω = i} =
      ∑' m : ℕ, (1 - q ^ m) ^ (L - 1) * p ^ m * (1 - p)) ∧
    (∀ r ∈ ({p, q} : Set ℝ), ∀ k : ℕ,
      HasSum (extensionMass r k) 1 ∧
      (∃ M : ℕ, k ≤ M ∧
        MonotoneOn (extensionMass r k) (Set.Icc k M) ∧
        AntitoneOn (extensionMass r k) (Set.Ici M)) ∧
      (∀ m : ℕ, k ≤ m →
        extensionMass r k (m + 1) =
          (((m : ℝ) + 1) * r / ((m : ℝ) + 1 - k)) * extensionMass r k m) ∧
      (∀ m : ℕ, k ≤ m →
        (extensionMass r k m ≤ extensionMass r k (m + 1) ↔
          ((m : ℝ) + 1 - k) / ((m : ℝ) + 1) ≤ r)) ∧
      (∀ m : ℕ, IsExtensionMode r k m ↔
        k ≤ m ∧ (k : ℝ) / (1 - r) - 1 ≤ (m : ℝ) ∧
          (m : ℝ) ≤ (k : ℝ) / (1 - r))) ∧
    (∀ k mMax : ℕ, IsExtensionMode p k mMax →
      ((mMax : ℝ) - k) / (mMax : ℝ) ≤ p ∧
        p ≤ ((mMax : ℝ) + 1 - k) / ((mMax : ℝ) + 1)) ∧
    (∀ k mE : ℕ, 0 < mE → IsExtensionMode p k mE →
      0 ≤ estimateMatchProbability k mE - p ∧
        estimateMatchProbability k mE - p ≤
          (k : ℝ) / ((mE : ℝ) * ((mE : ℝ) + 1))) ∧
    (∀ k mE : ℕ, IsExtensionMode p k mE → 1 / 4 < p →
      1 - estimateMatchProbability k mE ∈ Set.Ico 0 (3 / 4))

end WantedExt.Biology.KMismatchExtensionWanted
