/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Finset.Max

/-!
# Relative k-mer compositional diversity of a sequence

The k-mer entropy of a sequence, its maximum over sequences of a given length,
and the relative compositional diversity (their ratio), after Derr et al.
-/

@[expose] public section

namespace WantedExt.Biology.KmerCompositionalDiversityWanted

open InformationTheory

/-- The `k`-mer window of `s` starting at position `i`: the map `j ↦ s (i + j)`
on `Fin k`. There are `L - k + 1` overlapping windows. -/
def kmerWindow {a L k : ℕ} (hk : k ≤ L) (s : Fin L → Fin a)
    (i : Fin (L - k + 1)) : Fin k → Fin a :=
  fun j => s ⟨i.val + j.val, Nat.lt_of_lt_of_le
    (Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ i.isLt) j.isLt) (Nat.sub_add_cancel hk).le⟩

/-- The empirical `k`-mer distribution of `s`: the image of the uniform law on
window positions under `kmerWindow`, so the mass of `w` is the fraction of the
`L - k + 1` windows equal to `w`. -/
noncomputable def kmerPMF {a L k : ℕ} (hk : k ≤ L)
    (s : Fin L → Fin a) : PMF (Fin k → Fin a) := by
  haveI : Nonempty (Fin (L - k + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  exact PMF.map (kmerWindow hk s) (PMF.uniformFintype (Fin (L - k + 1)))

/-- The `k`-mer entropy `H_k(s)`: the Shannon entropy in bits of the empirical
`k`-mer distribution of `s`. -/
noncomputable def kmerEntropy {a L k : ℕ} (hk : k ≤ L)
    (s : Fin L → Fin a) : ℝ :=
  shannonEntropy (kmerPMF hk s)

/-- The largest `k`-mer entropy `H_k^max(L)` over sequences of length `L` on an
alphabet of size `a`. The alphabet has at least two letters, so a sequence exists. -/
noncomputable def maxKmerEntropy (a L k : ℕ) (hk : k ≤ L) (ha : 2 ≤ a) : ℝ := by
  classical
  haveI : Nonempty (Fin L → Fin a) := ⟨fun _ => ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two ha⟩⟩
  exact (Finset.univ.image (fun s : Fin L → Fin a => kmerEntropy hk s)).max'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- The relative compositional diversity `C_k(s) = H_k(s) / H_k^max(L)`.
For $k = L$ or $k = 0$ the maximum $H_k^{\max}(L)$ is $0$, and the quotient is then taken as $0$. -/
noncomputable def relativeDiversity (a L k : ℕ) (hk : k ≤ L) (ha : 2 ≤ a)
    (s : Fin L → Fin a) : ℝ :=
  kmerEntropy hk s / maxKmerEntropy a L k hk ha

/-- The base composition of `s`: the image of the uniform law on positions under
`s` itself, so the mass of a letter is its fraction among the `L` positions. -/
noncomputable def baseCompPMF {a L : ℕ} (hL : 0 < L)
    (s : Fin L → Fin a) : PMF (Fin a) := by
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  exact PMF.map s (PMF.uniformFintype (Fin L))

/-- The pool entropy `D`: the Shannon entropy in bits of the distribution of
unique sequences in a pool of molecules. -/
noncomputable def poolEntropy {N : ℕ} (p : PMF (Fin N)) : ℝ :=
  shannonEntropy p

/-- Relative `k`-mer compositional diversity of a sequence, and pool entropy.

Let `s` range over sequences of length `L` on an alphabet of size `a`, with
`1 ≤ k < L`. Then the maximum `H_k^max(L)` is positive; every sequence has
relative diversity in `[0, 1]`, zero exactly when all its `k`-mer windows are
identical; and `H_1` is the Shannon entropy of the base composition. The
maximum is at most `log₂ min (a ^ k) (L - k + 1)`, with equality to
`log₂ (L - k + 1)` when `L - k + 1 ≤ a ^ k`, attained by a sequence with
pairwise distinct windows. For a pool of `N` unique sequences, the pool entropy
is zero exactly when all molecules are identical, is at most `log₂ N`, and
equals `log₂ N` when the `N` sequences are equally abundant.

The alphabet is `Fin a` with `2 ≤ a` (binary and nucleic-acid models); windows
are functions `Fin k → Fin a`, and `C_1` is identified with base composition
through evaluation at `0 : Fin 1`.

Source: J. Derr, M. L. Manapat, S. Rajamani, K. Leu, R. Xulvi-Brunet,
I. Joseph, M. A. Nowak and I. A. Chen, "Prebiotically plausible mechanisms
increase compositional diversity of nucleic acid sequences", Nucleic Acids
Research 40 (2012), 4711–4722, "Definitions and model",
https://doi.org/10.1093/nar/gks065. -/
public theorem_wanted kmer_compositional_diversity (a L k : ℕ)
    (ha : 2 ≤ a) (hk1 : 1 ≤ k) (hkL : k < L) :
    (0 < maxKmerEntropy a L k hkL.le ha) ∧
    (∀ s : Fin L → Fin a,
      0 ≤ relativeDiversity a L k hkL.le ha s ∧
      relativeDiversity a L k hkL.le ha s ≤ 1 ∧
      (relativeDiversity a L k hkL.le ha s = 0 ↔
        ∀ i j : Fin (L - k + 1), kmerWindow hkL.le s i = kmerWindow hkL.le s j)) ∧
    (∀ s : Fin L → Fin a,
      kmerEntropy (k := 1) (Nat.le_trans hk1 hkL.le : 1 ≤ L) s =
        shannonEntropy (baseCompPMF (Nat.zero_lt_of_lt hkL : 0 < L) s)) ∧
    (maxKmerEntropy a L k hkL.le ha ≤
      Real.logb 2 ((min (a ^ k) (L - k + 1) : ℕ) : ℝ)) ∧
    (L - k + 1 ≤ a ^ k →
      maxKmerEntropy a L k hkL.le ha = Real.logb 2 ((L - k + 1 : ℕ) : ℝ) ∧
      ∃ s : Fin L → Fin a, Function.Injective (kmerWindow hkL.le s) ∧
        kmerEntropy hkL.le s = maxKmerEntropy a L k hkL.le ha) ∧
    ∀ (N : ℕ) (p : PMF (Fin N)),
      (poolEntropy p = 0 ↔ ∃ i : Fin N, p = PMF.pure i) ∧
      poolEntropy p ≤ Real.logb 2 N ∧
      ∀ [Nonempty (Fin N)],
        p = PMF.uniformFintype (Fin N) → poolEntropy p = Real.logb 2 N

end WantedExt.Biology.KmerCompositionalDiversityWanted
