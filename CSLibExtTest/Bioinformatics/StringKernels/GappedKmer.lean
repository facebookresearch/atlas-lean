/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.StringKernels.GappedKmer
public meta import CSLibExt.Bioinformatics.StringKernels.GappedKmer

/-!
# Gapped `k`-mer kernel tests

Executed fixtures over the DNA alphabet `Fin 4` (`A, C, G, T` as `0, 1, 2, 3`): the number of
gapped `2`-mers of word length `3`; a window; one feature value; for `ACGTA` and `ACCTAG` with
`l = 3` and `k = 2`, the inner products of the feature vectors, the mismatch profile, the profile
formula and the timed double sum; for `k = l = 2`, the inner product against the `2`-spectrum; a
sequence shorter than `l`. Closed checks: `lmer_apply` and the theorem instantiated. Each run
throws on a disagreement.
-/

namespace Cslib.Bioinformatics.StringKernels.Tests

open Finset Cslib.Algorithms.Lean
open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)

/-- A DNA string as a word over `Fin 4`. -/
def dna (s : String) : List (Fin 4) :=
  s.toList.map fun c => if c = 'A' then 0 else if c = 'C' then 1 else if c = 'G' then 2 else 3

/-- `ACGTA`, with the `3`-mers `ACG, CGT, GTA`. -/
def s₁ : List (Fin 4) := dna "ACGTA"

/-- `ACCTAG`, with the `3`-mers `ACC, CCT, CTA, TAG`. -/
def s₂ : List (Fin 4) := dna "ACCTAG"

/-- The inner product `⟨f(S), f(T)⟩` of feature vectors. -/
def inner (l k : ℕ) (S T : List (Fin 4)) : ℕ :=
  ∑ g : GappedKmer (Fin 4) l k, gkmFeature l k S g * gkmFeature l k T g

/-- The mismatch profile `N_m(S, T)`. -/
def profile (l : ℕ) (S T : List (Fin 4)) (m : ℕ) : ℕ :=
  #{x : Fin (kmers l S).length × Fin (kmers l T).length |
    hammingDist (lmer l S x.1) (lmer l T x.2) = m}

/-- The timed double sum of `gkmKernel_mismatch_profile`, item 7. -/
def timed (l k : ℕ) (S T : List (Fin 4)) : TimeM ℕ ℕ :=
  (List.finRange (kmers l S).length).foldlM (fun acc i =>
    (List.finRange (kmers l T).length).foldlM (fun acc j => do
      TimeM.tick 1
      let m := hammingDist (lmer l S i) (lmer l T j)
      pure (if l - k < m then acc else acc + (l - m).choose k)) acc) 0

/-- The gapped `2`-mer `A_G`: positions `{0, 2}`, letters `A` and `G`. -/
def aGapG : GappedKmer (Fin 4) 3 2 :=
  ⟨{0, 2}, by decide, fun p => if p.1 = 0 then 0 else 2⟩

-- `C(3, 2) 4² = 48` gapped `2`-mers of word length `3`.
#guard Fintype.card (GappedKmer (Fin 4) 3 2) = 48

-- The second window of `ACGTA` is `CGT`, read off `ACGTA` by `lmer_apply`.
#guard lmer 3 s₁ ⟨1, by decide⟩ = ![1, 2, 3]

example : lmer 3 s₁ ⟨1, by decide⟩ 2 = 3 := by
  rw [lmer_apply]
  rfl

-- `A_G` matches the window `ACG` of `ACGT`, not `CGT`.
#guard gkmFeature 3 2 (dna "ACGT") aGapG = 1

-- The inner products, against a brute-force count over the 48 gapped `2`-mers.
#guard inner 3 2 s₁ s₂ = 3 ∧ inner 3 2 s₁ s₁ = 9 ∧ inner 3 2 s₂ s₂ = 12

-- The mismatch profile `N_0, …, N_3` and the profile formula `N_0 C(3, 2) + N_1 C(2, 2)`.
#guard (List.range 4).map (profile 3 s₁ s₂) = [0, 3, 3, 6]
#guard inner 3 2 s₁ s₂ = ∑ m ∈ range 2, profile 3 s₁ s₂ m * (3 - m).choose 2

-- The timed double sum returns the inner product with `3 · 4 = 12` operations.
#guard (timed 3 2 s₁ s₂).ret = 3 ∧ (timed 3 2 s₁ s₂).time = 12

-- `k = l = 2`: the gapped inner product is the `2`-spectrum inner product.
#guard inner 2 2 s₁ s₂ = 2 ∧ inner 2 2 s₁ s₂ =
  ∑ s : Fin 2 → Fin 4, (kmers 2 s₁).count (List.ofFn s) * (kmers 2 s₂).count (List.ofFn s)

-- A sequence shorter than `l` has no window and a zero feature vector.
#guard (kmers 3 (dna "AC")).length = 0 ∧ ∀ g, gkmFeature 3 2 (dna "AC") g = 0

-- The theorem, instantiated.
example : Fintype.card (GappedKmer (Fin 4) 3 2) = 48 := by
  rw [(gkmKernel_mismatch_profile 3 2).1]
  rfl

example : gkmKernel 3 2 s₁ s₁ = 1 := by
  obtain ⟨-, -, h, -⟩ := gkmKernel_mismatch_profile (α := Fin 4) 3 2
  exact (h (by decide) s₁).2 (by decide)

example : gkmKernel 3 2 s₁ s₂ ∈ Set.Icc (0 : ℝ) 1 :=
  (gkmKernel_mismatch_profile 3 2).2.1 s₁ s₂

example : gkmKernel 3 2 (dna "AC") (dna "AC") ≠ 1 := by
  obtain ⟨-, -, h, -⟩ := gkmKernel_mismatch_profile (α := Fin 4) 3 2
  rw [ne_eq, h (by decide) (dna "AC")]
  decide

example : timed 3 2 s₁ s₂ = ⟨inner 3 2 s₁ s₂, (kmers 3 s₁).length * (kmers 3 s₂).length⟩ := by
  obtain ⟨-, -, -, -, -, -, ⟨h, -⟩, -⟩ := gkmKernel_mismatch_profile (α := Fin 4) 3 2
  exact h s₁ s₂

example : MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel.IsPosDefKernel
    (gkmKernel (α := Fin 4) 3 2) :=
  (gkmKernel_mismatch_profile 3 2).2.2.2.2.2.1

end Cslib.Bioinformatics.StringKernels.Tests
