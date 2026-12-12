/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Bernoulli factory duality for frequency-dependent Wright–Fisher diffusions

A *Bernoulli factory* for `f : [0,1] → [0,1]` turns independent `p`-coins into one `f(p)`-coin.
In the Keane–O'Brien construction the factory draws `L ∼ Geo(1/4)`, tosses `η(f, L)` coins and
returns `1` exactly when `f_L(j/η(f,L)) ≥ 1/2`, where `j` is the number of heads; this
represents

`f(p) = ∑_{k ≥ 1} (3/4)^{k-1} (1/4) ∑_{j=0}^{η(f,k)} C(η(f,k), j) p^j (1-p)^{η(f,k)-j}
          1{f_k(j/η(f,k)) ≥ 1/2}`.

A Wright–Fisher population of `N` haploids in which each offspring copies a uniform parent
with probability `1 - σ/N` and otherwise runs the factory on `η(f, L)` parents sampled with
replacement has, in the diffusion limit, the frequency process

`dY = σ(f(Y) - Y) dt + √(Y(1-Y)) dW`,

whose moment dual is a branching–coalescing process carried by vectors of Bernstein
coefficients.

## Main definitions

* `Factory`: the Keane–O'Brien data `f`, `η`, `f_k`, and `Factory.IsRepresentation`, the
  identity above.
* `generator`: the generator `σ(f(y) - y) h'(y) + ½ y(1-y) h''(y)` of the limit diffusion, and
  `IsDiffusion`, the martingale problem for it.
* `ancestralGenerator`: the generator of the limiting ancestral process of item 2.
* `Coeffs`, `branchJump`, `coalesceJump`, `dualGenerator`, `IsDualProcess`: the Bernstein
  coefficient vectors, the two jumps of the dual process, and the martingale problem for it.
* `bernsteinVec`, `pairing`: the Bernstein vector `B_n(y)` and the pairing `⟨·, ·⟩`.

## Main results

* `sum_bernsteinVec`: the Bernstein vector sums to `1`.
* `pairing_bernsteinVec_const`: pairing with a constant vector returns that constant.
* `coalesceJump_dim`, `branchJump_dim`: the dimensions of the two jumps.

The limit theorem, the ancestral generator and the duality are stated in
`WantedExt.Biology.PopulationGenetics.BernoulliFactoryDualityWanted`.

## References

* The page's source for the duality and the diffusion limit; the Keane–O'Brien construction
  of the factory is M. S. Keane and G. L. O'Brien, "A Bernoulli factory", *ACM Transactions
  on Modeling and Computer Simulation* 4 (1994), 213–219,
  <https://doi.org/10.1145/175007.175019>.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

@[expose] public section

namespace Domains.Biology.PopulationGenetics.BernoulliFactoryDuality

/-- **Data of a Keane–O'Brien Bernoulli factory**: the target `f`, the number `η k` of coins
tossed on the `k`-th geometric level, and the level functions `f_k` whose threshold at `1/2`
decides the output.

Source: M. S. Keane and G. L. O'Brien, *ACM Trans. Model. Comput. Simul.* 4 (1994), 213–219;
the page's source, the construction recalled in its Setting. -/
structure Factory where
  /-- The target function of the factory. -/
  f : ℝ → ℝ
  /-- The number of coins tossed at level `k`. -/
  η : ℕ → ℕ
  /-- The level functions whose threshold at `1/2` decides the output. -/
  fk : ℕ → ℝ → ℝ

namespace Factory

variable (F : Factory)

/-- **The level-`k` acceptance indicator**: `1` when `f_k(j/η k) ≥ 1/2`, else `0`. -/
noncomputable def accept (k j : ℕ) : ℝ :=
  if (1 : ℝ) / 2 ≤ F.fk k (j / F.η k) then 1 else 0

/-- **The Keane–O'Brien representation** of the target by the factory.

Source: the page's Setting; M. S. Keane and G. L. O'Brien, *ACM Trans. Model. Comput. Simul.*
4 (1994), 213–219. -/
def IsRepresentation : Prop :=
  ∀ p ∈ Icc (0 : ℝ) 1,
    F.f p = ∑' k : ℕ, (3 / 4 : ℝ) ^ k * (1 / 4) *
      ∑ j ∈ Finset.range (F.η (k + 1) + 1),
        (F.η (k + 1)).choose j * p ^ j * (1 - p) ^ (F.η (k + 1) - j) * F.accept (k + 1) j

/-- **The factory is admissible**: the target takes values in `[0,1]`, is continuous and
Lipschitz, each level tosses at least one coin, and the representation holds.

Source: the page's Setting and item 1 (continuity, the polynomial bound away from `0` and `1`
behind the construction, and the Lipschitz hypothesis of the limit theorem). -/
structure IsAdmissible : Prop where
  /-- The target maps the unit interval to itself. -/
  mapsTo : ∀ p ∈ Icc (0 : ℝ) 1, F.f p ∈ Icc (0 : ℝ) 1
  /-- The target is Lipschitz. -/
  lipschitz : ∃ L : ℝ≥0, LipschitzWith L F.f
  /-- Each level tosses at least one coin. -/
  η_pos : ∀ k, 1 ≤ k → 0 < F.η k
  /-- The factory represents its target. -/
  representation : F.IsRepresentation

end Factory

/-- **The generator of the limit diffusion**, `σ(f(y) - y) h'(y) + ½ y(1-y) h''(y)`.

Source: the page's item 1. -/
noncomputable def generator (σ : ℝ) (F : Factory) (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  σ * (F.f y - y) * deriv h y + y * (1 - y) / 2 * deriv (deriv h) y

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The limit diffusion as a solution of the martingale problem** for `generator`: a
continuous adapted process in `[0,1]` for which `h(Y_t) - h(Y_0) - ∫_0^t (Gh)(Y_s) ds` is a
martingale for every compactly supported `C²` test function.

Source: the page's item 1 (the diffusion `dY = σ(f(Y) - Y) dt + √(Y(1-Y)) dW`), written as
the martingale problem, as `Domains.Biology.PopulationGenetics.Diffusion` does elsewhere. -/
def IsDiffusion (σ : ℝ) (F : Factory) (ℱ : Filtration ℝ≥0 mΩ) (prob : Measure Ω)
    (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t ω, Y t ω ∈ Icc (0 : ℝ) 1) ∧ (∀ ω, Continuous fun t => Y t ω) ∧
    Adapted ℱ Y ∧
    ∀ h : ℝ → ℝ, ContDiff ℝ 2 h → HasCompactSupport h →
      Martingale (fun t ω => h (Y t ω) - h (Y 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), generator σ F h (Y (Real.toNNReal s) ω)) ℱ prob

/-- **The generator of the limiting ancestral process**: a sample of `n` lineages coalesces at
rate `C(n,2)` and branches at level `k` at rate `σ n (3/4)^{k-1}(1/4)`, adding `η(f,k) - 1`
lineages.

Source: the page's item 2. -/
noncomputable def ancestralGenerator (σ : ℝ) (F : Factory) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n.choose 2 : ℝ) * (h (n - 1) - h n) +
    σ * n * ∑' k : ℕ, (3 / 4 : ℝ) ^ k * (1 / 4) * (h (n + F.η (k + 1) - 1) - h n)

/-- **A vector of Bernstein coefficients**: its dimension `m` (the vector has `m + 1`
entries) and its entries, taken to vanish outside `{0, …, m}`.

Source: the page's item 3. -/
structure Coeffs where
  /-- The degree `m`: the vector has `m + 1` entries. -/
  dim : ℕ
  /-- The entries, vanishing outside `{0, …, dim}`. -/
  coeff : ℕ → ℝ

/-- **The Bernstein vector** `B_n(y) = (C(n,i) y^i (1-y)^{n-i})_{i=0}^n`.

Source: the page's item 3. -/
noncomputable def bernsteinVec (n : ℕ) (y : ℝ) (i : ℕ) : ℝ :=
  (n.choose i : ℝ) * y ^ i * (1 - y) ^ (n - i)

/-- **The pairing** `⟨u, v⟩ = ∑_{i=0}^{n} u_i v_i` of two coefficient families in degree `n`.

Source: the page's item 3. -/
noncomputable def pairing (n : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), u i * v i

/-- **The hypergeometric weight** of the branching jump: the probability that `j` of the `η`
new ancestors carry the allele when `i` of the `m + η - 1` lineages do.

Source: the page's item 3, which records that the source's display (7) prints a different
expression; the weight here is the hypergeometric probability the source's proof uses. -/
noncomputable def hyperWeight (m η i j : ℕ) : ℝ :=
  ((i.choose j : ℝ) * ((m + η - 1 - i).choose (η - j) : ℝ)) / ((m + η - 1).choose η : ℝ)

/-- **The branching jump** of the dual process at level `k`.

Source: the page's item 3. -/
noncomputable def branchJump (F : Factory) (k : ℕ) (v : Coeffs) : Coeffs where
  dim := v.dim + F.η k - 1
  coeff := fun i =>
    ∑ j ∈ Finset.range (min i (F.η k) + 1),
      hyperWeight v.dim (F.η k) i j *
        (F.accept k j * v.coeff (i + 1 - j) + (1 - F.accept k j) * v.coeff (i - j))

/-- **The coalescence jump** of the dual process.

Source: the page's item 3. -/
noncomputable def coalesceJump (v : Coeffs) : Coeffs where
  dim := v.dim - 1
  coeff := fun i =>
    (i : ℝ) / (v.dim - 1) * v.coeff (i + 1) + ((v.dim - 1 - i : ℕ) : ℝ) / (v.dim - 1) * v.coeff i

/-- **The generator of the dual process**: branching at level `k` at rate
`m σ (3/4)^{k-1}(1/4)` and coalescence at rate `C(m,2)`.

Source: the page's item 3. -/
noncomputable def dualGenerator (σ : ℝ) (F : Factory) (h : Coeffs → ℝ) (v : Coeffs) : ℝ :=
  (v.dim : ℝ) * σ * (∑' k : ℕ, (3 / 4 : ℝ) ^ k * (1 / 4) * (h (branchJump F (k + 1) v) - h v)) +
    (v.dim.choose 2 : ℝ) * (h (coalesceJump v) - h v)

/-- **The dual process as a solution of the martingale problem** for `dualGenerator`.

Source: the page's item 3. -/
def IsDualProcess (σ : ℝ) (F : Factory) (ℱ : Filtration ℝ≥0 mΩ) (prob : Measure Ω)
    (V : ℝ≥0 → Ω → Coeffs) : Prop :=
  Adapted ℱ (fun t ω => ((V t ω).dim : ℝ)) ∧
    ∀ h : Coeffs → ℝ, (∃ C : ℝ, ∀ v, |h v| ≤ C) →
      Martingale (fun t ω => h (V t ω) - h (V 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), dualGenerator σ F h (V (Real.toNNReal s) ω)) ℱ prob

/-- **The Bernstein vector sums to `1`.**

Source: the page's item 3 (the Bernstein polynomials of degree `n` are a partition of
unity). -/
theorem sum_bernsteinVec (n : ℕ) (y : ℝ) :
    ∑ i ∈ Finset.range (n + 1), bernsteinVec n y i = 1 := by
  classical
  simp only [bernsteinVec]
  have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * y ^ i * (1 - y) ^ (n - i) =
      (y + (1 - y)) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  simp

/-- **Pairing a Bernstein vector with a constant vector** returns that constant.

Source: the page's item 3. -/
theorem pairing_bernsteinVec_const (n : ℕ) (y c : ℝ) :
    pairing n (bernsteinVec n y) (fun _ => c) = c := by
  simp only [pairing, ← Finset.sum_mul, sum_bernsteinVec n y, one_mul]

/-- **The dimension after a coalescence** is one less. -/
theorem coalesceJump_dim (v : Coeffs) : (coalesceJump v).dim = v.dim - 1 := rfl

/-- **The dimension after a branching** at level `k` grows by `η(f,k) - 1`. -/
theorem branchJump_dim (F : Factory) (k : ℕ) (v : Coeffs) :
    (branchJump F k v).dim = v.dim + F.η k - 1 := rfl

end Domains.Biology.PopulationGenetics.BernoulliFactoryDuality
