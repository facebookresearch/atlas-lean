/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Configuration.ConfigSpace
public import PhyslibExt.CondensedMatter.IsingModel.Gibbs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Transfer-matrix solution of the Ising chain -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace WantedExt.Analysis.IsingChainTransferMatrixWanted

/-- Numerical value of a single spin: `1` for `true`, `-1` for `false`. -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1

/-- The `N`-cycle graph on `ZMod N`: `x` is adjacent to `y` when one is the successor of the
other. The guard `x ≠ y` keeps this a simple graph for every `N`; for `3 ≤ N` the edges are
exactly the `N` nearest-neighbour bonds of the periodic chain. -/
def cycleGraph (N : ℕ) : SimpleGraph (ZMod N) where
  Adj x y := (y = x + 1 ∨ x = y + 1) ∧ x ≠ y
  symm := ⟨fun {_x _y} h =>
    ⟨h.1.elim (fun hy => Or.inr hy) (fun hx => Or.inl hx), Ne.symm h.2⟩⟩
  loopless := ⟨fun {_x} h => h.2 rfl⟩

instance (N : ℕ) : DecidableRel (cycleGraph N).Adj := fun x y =>
  inferInstanceAs (Decidable ((y = x + 1 ∨ x = y + 1) ∧ x ≠ y))

/-- Energy `H_N(σ) = -J ∑_i σ_i σ_{i+1} - h ∑_i σ_i` of a periodic Ising chain of `N` spins,
with indices in `ZMod N` so `σ_{N+1} = σ_1`. For `N = 1` the bond term is `-J`, and for
`N = 2` the bond `σ_1 σ_2` is counted twice. -/
def chainEnergy (N : ℕ) [NeZero N] (J h : ℝ) (σ : StatMech.ConfigSpace (ZMod N)) : ℝ :=
  -J * ∑ i : ZMod N, StatMech.Ising.spin σ i * StatMech.Ising.spin σ (i + 1) -
    h * ∑ i : ZMod N, StatMech.Ising.spin σ i

/-- Partition function `Z_N = ∑_σ e^{-β H_N(σ)}` of the periodic Ising chain. -/
noncomputable def chainZ (N : ℕ) [NeZero N] (J β h : ℝ) : ℝ :=
  ∑ σ : StatMech.ConfigSpace (ZMod N), Real.exp (-β * chainEnergy N J h σ)

/-- The symmetric `2 × 2` transfer matrix with
`T_{s s'} = exp (β J s s' + ½ β h (s + s'))`, indexed by single spins. -/
noncomputable def transferMatrix (β J h : ℝ) : Matrix Bool Bool ℝ := fun b b' =>
  Real.exp (β * J * spinVal b * spinVal b' + β * h * (spinVal b + spinVal b') / 2)

/-- The larger transfer-matrix eigenvalue
`λ₊ = e^{βJ} cosh(βh) + √(e^{2βJ} sinh²(βh) + e^{-2βJ})`. -/
noncomputable def lambdaPlus (β J h : ℝ) : ℝ :=
  Real.exp (β * J) * Real.cosh (β * h) +
    Real.sqrt (Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J))

/-- The smaller transfer-matrix eigenvalue
`λ₋ = e^{βJ} cosh(βh) - √(e^{2βJ} sinh²(βh) + e^{-2βJ})`. -/
noncomputable def lambdaMinus (β J h : ℝ) : ℝ :=
  Real.exp (β * J) * Real.cosh (β * h) -
    Real.sqrt (Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J))

/-- Free energy per spin `f(β, h) = -β⁻¹ ln λ₊`, as a function of the pair `(β, h)`. -/
noncomputable def freeEnergy (J : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(p.1⁻¹ * Real.log (lambdaPlus p.1 J p.2))

/-- Magnetization per spin `m(β, h) = sinh(βh) / √(sinh²(βh) + e^{-4βJ})`. -/
noncomputable def magnetization (J β h : ℝ) : ℝ :=
  Real.sinh (β * h) / Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J))

/-- Gibbs average `⟨g⟩ = Z_N⁻¹ ∑_σ g(σ) e^{-β H_N(σ)}` of an observable on the chain. -/
noncomputable def gibbsAvg (N : ℕ) [NeZero N] (J β h : ℝ)
    (g : StatMech.ConfigSpace (ZMod N) → ℝ) : ℝ :=
  (∑ σ, g σ * Real.exp (-β * chainEnergy N J h σ)) / chainZ N J β h

/-- The reduced coupling `t = tanh(βJ)` governing zero-field correlations. -/
noncomputable def reducedCoupling (J β : ℝ) : ℝ := Real.tanh (β * J)

/-- The correlation length `-1 / ln |t|`, with `t = tanh(βJ)`. -/
noncomputable def corrLength (J β : ℝ) : ℝ := -1 / Real.log |Real.tanh (β * J)|

/-- **Transfer-matrix solution of the periodic Ising chain.** For `N ≥ 1` spins on the
periodic chain (sites `ZMod N`, with `σ_{N+1} = σ_1`), coupling `J`, field `h` and inverse
temperature `β > 0`, let `H_N(σ) = -J ∑_i σ_i σ_{i+1} - h ∑_i σ_i` be `chainEnergy` (so the
bond term is `-J` for `N = 1` and counts `σ_1 σ_2` twice for `N = 2`) with partition function
`Z_N = chainZ`. Let `T = transferMatrix` be the symmetric `2 × 2` transfer matrix with
`T_{s s'} = exp (β J s s' + ½ β h (s + s'))`, and `λ± = lambdaPlus/lambdaMinus` its eigenvalues.

* `Z_N = tr T^N = λ₊^N + λ₋^N`, and `λ₊ > |λ₋| ≥ 0`.
* The free energy per spin `f(β, h) = -lim_{N → ∞} (βN)⁻¹ ln Z_N` exists and equals
  `-β⁻¹ ln λ₊` (`freeEnergy`); it is real-analytic on `(0, ∞) × ℝ`, so the chain has no phase
  transition.
* The magnetization per spin `m = -∂f/∂h` is `magnetization`, i.e.
  `sinh(βh) / √(sinh²(βh) + e^{-4βJ})`, continuous in `h` with `m(β, 0) = 0` for every
  `β > 0` and either sign of `J`: there is no spontaneous magnetization.
* At `h = 0`, with `t = tanh(βJ)`, the spin correlations are
  `⟨σ_i σ_{i+r}⟩_N = (t^r + t^{N-r}) / (1 + t^N)` for `0 ≤ r ≤ N`, tending to `t^r` as
  `N → ∞`; for `J ≠ 0` the correlation length `-1 / ln |t|` (`corrLength`) is positive, hence
  finite, at every `β > 0`.
* For `3 ≤ N` at unit coupling, `chainEnergy` and `chainZ` agree with
  `StatMech.Ising.hamiltonian` and `StatMech.Ising.isingZ` on the `N`-cycle graph `cycleGraph`.

Sources: M. E. Peskin, "Solution of the 1-Dimensional Ising Model", Physics 212 (Statistical
Mechanics) lecture notes, Stanford University, Eqs. (10)–(12), (20)–(26) and (32)–(38);
K. K. Likharev, _Essential Graduate Physics: Statistical Mechanics_, Sec. 4.5; E. Ising,
_Beitrag zur Theorie des Ferromagnetismus_, Zeitschrift für Physik 31 (1925), 253–258;
H. A. Kramers and G. H. Wannier, _Physical Review_ 60 (1941), 252–262; L. Susskind, The
Theoretical Minimum, Statistical Mechanics, lecture 9. -/
public theorem_wanted ising_chain_transfer_matrix_solution :
    (∀ (N : ℕ) [NeZero N], 1 ≤ N → ∀ (J h β : ℝ), 0 < β →
      chainZ N J β h = Matrix.trace (transferMatrix β J h ^ N) ∧
      Matrix.trace (transferMatrix β J h ^ N) =
        lambdaPlus β J h ^ N + lambdaMinus β J h ^ N ∧
      (∀ b b' : Bool, transferMatrix β J h b b' = transferMatrix β J h b' b) ∧
      |lambdaMinus β J h| < lambdaPlus β J h ∧
      0 ≤ |lambdaMinus β J h| ∧
      (∀ (i : ZMod N) (r : ℕ), r ≤ N →
        gibbsAvg N J β 0 (fun σ => StatMech.Ising.spin σ i *
          StatMech.Ising.spin σ (i + (r : ZMod N))) =
          (reducedCoupling J β ^ r + reducedCoupling J β ^ (N - r)) /
            (1 + reducedCoupling J β ^ N)) ∧
      (3 ≤ N →
        (∀ σ : StatMech.ConfigSpace (ZMod N), chainEnergy N 1 h σ =
          StatMech.Ising.hamiltonian (cycleGraph N) h σ) ∧
        chainZ N 1 β h = StatMech.Ising.isingZ (cycleGraph N) β h)) ∧
    (∀ (J h β : ℝ), 0 < β →
      Tendsto (fun n : ℕ => -((β * (n + 1))⁻¹ * Real.log (chainZ (n + 1) J β h)))
        atTop (𝓝 (freeEnergy J (β, h))) ∧
      AnalyticOn ℝ (freeEnergy J) (Set.prod (Set.Ioi 0) Set.univ) ∧
      HasDerivAt (fun h' => freeEnergy J (β, h')) (-(magnetization J β h)) h ∧
      Continuous (magnetization J β) ∧
      magnetization J β 0 = 0 ∧
      (∀ r : ℕ, Tendsto (fun n : ℕ => gibbsAvg (n + 1) J β 0
        (fun σ => StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ (0 + (r : ZMod (n + 1)))))
        atTop (𝓝 (reducedCoupling J β ^ r))) ∧
      (J ≠ 0 → 0 < corrLength J β))

end WantedExt.Analysis.IsingChainTransferMatrixWanted
