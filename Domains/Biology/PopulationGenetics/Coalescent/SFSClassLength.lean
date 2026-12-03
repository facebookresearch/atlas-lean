/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.VariableSFS
public import Domains.Biology.PopulationGenetics.Coalescent.BlockCounting

/-!
# Expected class lengths in the first-coalescence basis

Times are in coalescent units. Branch length is unnormalized, with unit multiplier per branch
per unit time (`θ = 2`). Held times in a sample of size `n` are not the first waiting times in
samples of sizes `m = 2,…,n`. Tavaré's block-count eigenvectors relate the two bases.

Source: Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency spectrum
and the perils of demographic inference*, Genetics 210 (2018), 665–682,
doi:10.1534/genetics.118.300733, Appendix, “Formula for Aₙ”. The appendix attributes the
recurrence for `Aₙ` to Polanski and Kimmel (2003), equations 13–15. Here the coefficients
are expressed by the spectral decomposition of the block-count generator, not by that recurrence.
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Finset VariableSFS KingmanBlockCounting MeasureTheory

/-- Positive size for `t ≥ 0`, locally integrable reciprocal size on `[0,t]`, and integrable
pair survival `exp(-cumRate η t)` on `(0,∞)`. These are conditions on the coalescent clock;
measurability of `η` itself is not a field. -/
structure Admissible (η : ℝ → ℝ) : Prop where
  /-- Size is strictly positive at each nonnegative calendar time. -/
  pos : ∀ t, 0 ≤ t → 0 < η t
  /-- The reciprocal size is integrable on every finite interval from zero to `t ≥ 0`. -/
  localRate : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => (η s)⁻¹) volume 0 t
  /-- Two-lineage survival has finite integral over the positive calendar half-line. -/
  pairSurvival : IntegrableOn (fun t => Real.exp (-cumRate η t)) (Set.Ioi 0)

/-- The raw integral `∫_{t>0} Pₙₖ(Rη(t)) dt`, with `Rη = cumRate η`, is defined for
every `η`; a nonintegrable integrand gives zero. In the time-changed Kingman model, a positive
size with locally integrable reciprocal gives a nonnegative increasing clock. For that clock,
`2 ≤ k ≤ n`, and integrable occupation probability, this is the finite expected time with
`k` lineages. Integrability alone does not turn an arbitrary clock into such a model. -/
def epochMean (η : ℝ → ℝ) (n k : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), tavareProb n k (cumRate η t)

/-- The raw sum over `k = 2,…,n` of `sfsKernel n b k * epochMean η n k`, with `θ = 2`.
Under the time-changed Kingman model with a positive size, locally integrable reciprocal and
integrable occupation probabilities, this is the expected length subtending `b` leaves for
`1 ≤ b < n`. Each nonintegrable term uses zero; the raw sum for arbitrary `η` is not thereby
an expected length. -/
def classLength (η : ℝ → ℝ) (n b : ℕ) : ℝ := variableSFS 2 n (epochMean η n) b

/-- The state with `i + 2` lineages corresponding to first-wait coordinate `i`. -/
def lineageIndex {n : ℕ} (i : Fin (n - 1)) : Fin (n + 1) :=
  ⟨i.val + 2, by have := i.isLt; omega⟩

/-- The coefficient of first waiting time `cₘ` in class `b` is the sum over states `k = 2,…,n`
of `sfsKernel n b k * (R[n,m] * L[m,k])`, using the right and left block-count eigenvectors.
The spectral interpretation is for `1 ≤ b < n` and `2 ≤ m ≤ n`. States zero and one contribute
zero to the sum; the coefficients need not all be positive. -/
def classWeight (n b : ℕ) (m : Fin (n + 1)) : ℝ :=
  ∑ k : Fin (n + 1), if 2 ≤ k.val then sfsKernel n b k *
    (blockCountingRightEigen n (Fin.last n) m * blockCountingLeftEigen n m k) else 0

/-- Ignoring states zero and one in the full state sum is exactly summation over the
`n − 1` shifted indices. Both sums vanish for `n < 2`. -/
theorem sum_masked_eq_shifted (n : ℕ) (f : Fin (n + 1) → ℝ) :
    (∑ k, if 2 ≤ k.val then f k else 0) = ∑ j : Fin (n - 1), f (lineageIndex j) := by
  symm
  apply sum_of_injOn lineageIndex
  · intro a _ b _ hab
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val hab))
  · simp
  · intro m _ hmiss
    have hlt : ¬ 2 ≤ m.val := by
      intro hm
      apply hmiss
      exact ⟨⟨m.val - 2, by have := m.isLt; omega⟩, mem_univ _, Fin.ext (Nat.sub_add_cancel hm)⟩
    simp [hlt]
  · intro j _
    simp [lineageIndex]

/-- Equivalently the coefficient sums over `j : Fin (n−1)`, whose state is `j+2`.
The coefficient at `m` is unchanged by this reindexing and product reassociation. -/
theorem classWeight_eq_shifted (n b : ℕ) (m : Fin (n + 1)) : classWeight n b m =
    ∑ j : Fin (n - 1), sfsKernel n b (j.val + 2) * blockCountingRightEigen n (Fin.last n) m *
      blockCountingLeftEigen n m (lineageIndex j) := by
  rw [classWeight, sum_masked_eq_shifted]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
