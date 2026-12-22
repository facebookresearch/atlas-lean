/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationStructure.HammingExchangeability.Spectral

/-! # Blockwise permutation and a negligibility condition -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

namespace Domains.Biology.PopulationStructure.HammingExchangeability

/-- Feature blocks with common row indices and block-dependent feature counts.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §4 and §4.1](https://arxiv.org/abs/2109.15261v3). -/
structure Blocks (N : ℕ) where
  /-- Number of independently resampled blocks. -/
  size : ℕ
  /-- Width of each block. -/
  width : Fin size → ℕ
  /-- The binary array in each block. -/
  entries : (b : Fin size) → Array N (width b)

/-- Total feature count, the scale used for the block statistic (not the number of blocks).

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equations (4) and §4.1](https://arxiv.org/abs/2109.15261v3). -/
def Blocks.total {N : ℕ} (B : Blocks N) : ℕ := ∑ b, B.width b

/-- Resampled block statistic. One permutation per block acts on all features of that
block simultaneously, preserving its row configurations. Different blocks are resampled
independently, but there is no assumption of independence within a block.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §4, ES&IGF and equation (4)](https://arxiv.org/abs/2109.15261v3). -/
noncomputable def blockStatistic {N : ℕ} (B : Blocks N) (σ : Permutations N B.size) : ℝ :=
  pairMean (fun i j =>
    (∑ b, (distance (B.entries b) (σ b i) (σ b j) - center (B.entries b))) ^ 2) / B.total

/-- The exact ES&IGF law given the observed blocks, averaging over separate uniform
row permutations at each block.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §4 and §4.1](https://arxiv.org/abs/2109.15261v3). -/
noncomputable def blockLaw {N : ℕ} (B : Blocks N) : Measure ℝ :=
  ((Fintype.card (Permutations N B.size) : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ σ : Permutations N B.size, Measure.dirac (blockStatistic B σ)

/-- Covariance entries of the normalized block distance vector. Use uniform ordered
embeddings of two, three or four distinct rows to compute the raw products, before
subtracting the square of the block's mean distance.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §4.1, block resampling](https://arxiv.org/abs/2109.15261v3).

The expressions are the conditional diagonal, incident and disjoint products, averaged
by total feature count. They do not assume independence of features within each block. -/
noncomputable def blockCovariance {N : ℕ} (B : Blocks N) : PairCovariance :=
  let d := fun b => distance (B.entries b)
  let μ := fun b => center (B.entries b)
  ⟨(∑ b, (pairMean (fun i j => d b i j ^ 2) - μ b ^ 2)) / B.total,
    (∑ b, (uStatistic (fun f : Fin 3 → Fin N => d b (f 0) (f 1) * d b (f 0) (f 2)) id -
      μ b ^ 2)) / B.total,
    (∑ b, (uStatistic (fun f : Fin 4 → Fin N => d b (f 0) (f 1) * d b (f 2) (f 3)) id -
      μ b ^ 2)) / B.total⟩

/-- Squared Euclidean norm of the centered pair vector from one block, without dividing
by the number of pairs or by feature count.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §4.1, center and scale of block distances](https://arxiv.org/abs/2109.15261v3).

This is the norm used for the Lindeberg condition on independent block summands. -/
noncomputable def blockNormSq {N : ℕ} (B : Blocks N) (b : Fin B.size)
    (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ e : Edge N,
    (distance (B.entries b) (σ e.1.1) (σ e.1.2) - center (B.entries b)) ^ 2

/-- The finite Lindeberg sum for the normalized sum of independently resampled blocks.
The threshold is `ε² P` in squared-norm units. A growing block can carry a nonvanishing
fraction of the normalized covariance even when all other blocks are independent.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §4.1, block-permutation regime](https://arxiv.org/abs/2109.15261v3).

This is an explicit extra negligibility condition for a derived block CLT, not a claim
that independence of blocks alone gives that CLT. -/
noncomputable def blockLindeberg {N : ℕ} (B : Blocks N) (ε : ℝ) : ℝ :=
  (∑ b, (∑ σ : Equiv.Perm (Fin N),
    if ε ^ 2 * B.total < blockNormSq B b σ then blockNormSq B b σ else 0) /
      Fintype.card (Equiv.Perm (Fin N))) / B.total

end Domains.Biology.PopulationStructure.HammingExchangeability
