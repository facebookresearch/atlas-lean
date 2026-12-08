/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace WantedExt.Biology.CoralCalcificationWanted

open Matrix

/-- Ultrametric distance between the centers of balls `i` and `j` in the partition of
`ℤ_p` into `p ^ m` balls: the `p`-adic absolute value `|i - j|_p` of the difference of
the representatives in `G_m`. -/
noncomputable def ballDist (p m : ℕ) (i j : Fin (p ^ m)) : ℝ :=
  padicNorm p ((i.val : ℤ) - (j.val : ℤ))

/-- Prefactor `(p ^ α - 1) / (1 - p ^ (-α - 1))` of the discretized diffusion matrix,
in the sign convention of the matrix of `-D̄ ^ α`, whose off-diagonal entries are positive
for prime `p` and `α > 0`. -/
noncomputable def diffPrefactor (p : ℕ) (α : ℝ) : ℝ :=
  ((p : ℝ) ^ α - 1) / (1 - (p : ℝ) ^ (-α - 1))

/-- Diffusive coupling between distinct balls `i ≠ j`: the prefactor times
`p ^ (-m) / |i - j|_p ^ (α + 1)`. -/
noncomputable def couplCoeff (p m : ℕ) (α : ℝ) (i j : Fin (p ^ m)) : ℝ :=
  diffPrefactor p α * (((p : ℝ) ^ m)⁻¹ / ballDist p m i j ^ (α + 1))

/-- Discretized diffusion matrix `L ^ α` on the `p ^ m` balls: off-diagonal entries are
the couplings, and each diagonal entry is the negated sum of its row's off-diagonal
entries, so rows sum to zero. -/
noncomputable def diffMatrix (p m : ℕ) (α : ℝ) : Matrix (Fin (p ^ m)) (Fin (p ^ m)) ℝ :=
  fun i j =>
    if i = j then -∑ k ∈ Finset.univ \ {i}, couplCoeff p m α i k
    else couplCoeff p m α i j

/-- Carbonate reaction term `f(u, v) = -u * (u - v + σ - β)`, evaluated ball by ball. -/
def reactF (σ β u v : ℝ) : ℝ := -u * (u - v + σ - β)

/-- Calcium reaction term `g(u, v) = -η * v * (v - u + β) ^ 2`, evaluated ball by ball. -/
def reactG (η β u v : ℝ) : ℝ := -η * v * (v - u + β) ^ 2

/-- Calcium-carbonate reaction term `h(u, v) = η * v * (v - u + β) ^ 2`, evaluated
ball by ball. -/
def reactH (η β u v : ℝ) : ℝ := η * v * (v - u + β) ^ 2

/-- Time-dependent carbonate, calcium and calcium-carbonate concentrations on the
`p ^ m` balls: the state `(u, v, w)` of the discretized model. -/
abbrev Traj (p m : ℕ) :=
  (ℝ → Fin (p ^ m) → ℝ) × (ℝ → Fin (p ^ m) → ℝ) × (ℝ → Fin (p ^ m) → ℝ)

/-- The discretized coral-calcification system holds on `s`: `u̇ = L ^ α u + F`,
`v̇ = d * L ^ α v + G` and `ẇ = H` with the reaction terms evaluated ball by ball,
and every component is `C ^ 1`. -/
def IsSolution (p m : ℕ) (α d η β σ : ℝ) (u v w : ℝ → Fin (p ^ m) → ℝ) (s : Set ℝ) :
    Prop :=
  (∀ t ∈ s, ∀ i, HasDerivAt (fun t => u t i)
    ((diffMatrix p m α *ᵥ u t) i + reactF σ β (u t i) (v t i)) t) ∧
  (∀ t ∈ s, ∀ i, HasDerivAt (fun t => v t i)
    (d * (diffMatrix p m α *ᵥ v t) i + reactG η β (u t i) (v t i)) t) ∧
  (∀ t ∈ s, ∀ i, HasDerivAt (fun t => w t i) (reactH η β (u t i) (v t i)) t) ∧
  (∀ i, ContDiffOn ℝ 1 (fun t => u t i) s) ∧
  (∀ i, ContDiffOn ℝ 1 (fun t => v t i) s) ∧
  ∀ i, ContDiffOn ℝ 1 (fun t => w t i) s

/-- **Local well-posedness of the discretized `p`-adic coral-calcification model.**
For prime `p`, `α > 0`, positive `d`, `η`, `σ` and `β < 0`, the matrix `L ^ α` of
`-D̄ ^ α` on the `p ^ m` balls has positive off-diagonal entries and zero row sums,
and the system `u̇ = L ^ α u + F`, `v̇ = d * L ^ α v + G`, `ẇ = H` admits, for any
initial data at any time `t₀`, a local `C ^ 1` solution on some `(t₀ - δ, t₀ + δ)`
with `δ > 0`, unique on that interval: any two solutions on `(t₀ - δ, t₀ + δ)`
with the same initial data agree at every time in `(t₀ - δ, t₀ + δ)`. Here
`L ^ α` is the matrix of the negated restricted operator `-D̄ ^ α`. The source's
appendix writes the discretized system (41)–(42) without the factor `d` and, in
matrix form, with the opposite sign.

Sources: Angela Fuquen-Tibatá, Yuriria Cortés-Poza, J. Rogelio Pérez-Buendía,
"A p-adic reaction-diffusion model of branching coral growth and calcification
dynamics", Journal of Mathematical Biology 92 (2026), 27,
https://doi.org/10.1007/s00285-025-02340-8; arXiv:2512.00755, Section 2
(Vladimirov operator), Section 3 (biochemical `p`-adic model and
nondimensionalization), Section 4 (discretization), appendix proposition on local
well-posedness, https://doi.org/10.48550/arXiv.2512.00755. -/
public theorem_wanted existsUnique_solution (p m : ℕ) (α d η β σ : ℝ)
    (hp : p.Prime) (hα : 0 < α) (hd : 0 < d) (hη : 0 < η) (hσ : 0 < σ) (hβ : β < 0)
    (t₀ : ℝ) (u₀ v₀ w₀ : Fin (p ^ m) → ℝ) :
    (∀ i j, i ≠ j → 0 < diffMatrix p m α i j) ∧
    (∀ i, ∑ j, diffMatrix p m α i j = 0) ∧
    ∃ δ > 0, ∃ z : Traj p m,
      (IsSolution p m α d η β σ z.1 z.2.1 z.2.2 (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        z.1 t₀ = u₀ ∧ z.2.1 t₀ = v₀ ∧ z.2.2 t₀ = w₀) ∧
      ∀ z' : Traj p m,
        IsSolution p m α d η β σ z'.1 z'.2.1 z'.2.2 (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        z'.1 t₀ = u₀ → z'.2.1 t₀ = v₀ → z'.2.2 t₀ = w₀ →
        Set.EqOn z'.1 z.1 (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn z'.2.1 z.2.1 (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn z'.2.2 z.2.2 (Set.Ioo (t₀ - δ) (t₀ + δ))

end WantedExt.Biology.CoralCalcificationWanted
