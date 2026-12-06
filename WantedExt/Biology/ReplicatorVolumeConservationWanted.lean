/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Trace

/-!
# Volume conservation of replicator dynamics characterizes zero-sum games
-/

@[expose] public section

namespace WantedExt.Biology.ReplicatorVolumeConservationWanted

/-- A graphical polymatrix game with self-loops: players `i : V` with `m i + 1` actions each
(actions are `Fin (m i + 1)`, with `0` the reference action), and a bimatrix game
`payoffs i j` for every ordered pair of players. The diagonal block `payoffs i i` is player
`i`'s self-loop game. A game on a directed graph is the special case with `payoffs i j = 0`
off-edge. -/
structure PolymatrixGame (V : Type*) (m : V → ℕ) where
  /-- Payoff matrices `A^{i,j}`: rows are `i`'s actions, columns are `j`'s actions. -/
  payoffs : ∀ i j, Matrix (Fin (m i + 1)) (Fin (m j + 1)) ℝ

/-- Payoff of action `a` for player `i`: `u_{i,a}(x) = ∑ j, (A^{i,j} x_j)_a`. -/
noncomputable def actionPayoff {V : Type*} [Fintype V] {m : V → ℕ}
    (G : PolymatrixGame V m) (x : ∀ i, Fin (m i + 1) → ℝ) (i : V) (a : Fin (m i + 1)) : ℝ :=
  ∑ j, ∑ b, G.payoffs i j a b * x j b

/-- Mean payoff `u_i(x) = ∑ a, x_i(a) u_{i,a}(x)` of player `i`. -/
noncomputable def meanPayoff {V : Type*} [Fintype V] {m : V → ℕ}
    (G : PolymatrixGame V m) (x : ∀ i, Fin (m i + 1) → ℝ) (i : V) : ℝ :=
  ∑ a, x i a * actionPayoff G x i a

/-- Cumulative-payoff space `∏ i, ℝ^{m i}`: one coordinate per non-reference action. -/
abbrev CumulativePayoff (V : Type*) (m : V → ℕ) := (Σ i, Fin (m i)) → ℝ

/-- Normalizing factor `S(y_i) = 1 + ∑_k e^{y_{i,k}}` of the inverse map. -/
noncomputable def normFactor {V : Type*} {m : V → ℕ}
    (y : CumulativePayoff V m) (i : V) : ℝ :=
  1 + ∑ k, Real.exp (y ⟨i, k⟩)

/-- The inverse diffeomorphism `f⁻¹` (source Eq. 12): `x_{i,0} = 1 / S(y_i)` and
`x_{i,k+1} = e^{y_{i,k}} / S(y_i)`. -/
noncomputable def fromCumulative {V : Type*} {m : V → ℕ}
    (y : CumulativePayoff V m) (i : V) (a : Fin (m i + 1)) : ℝ :=
  if h : a.val = 0 then 1 / normFactor y i
  else Real.exp (y ⟨i, (⟨a.val - 1, by have h1 := a.isLt; omega⟩ : Fin (m i))⟩) /
    normFactor y i

/-- The vector field on cumulative-payoff space
`v_{i,k}(y) = u_{i,k+1} - u_{i,0}` evaluated at `f⁻¹(y)`, the payoff difference between action
`k + 1` and the reference action `0`. -/
noncomputable def cumulativeVectorField {V : Type*} [Fintype V] {m : V → ℕ}
    (G : PolymatrixGame V m) : CumulativePayoff V m → CumulativePayoff V m :=
  fun y ⟨i, k⟩ => actionPayoff G (fromCumulative y) i k.succ -
    actionPayoff G (fromCumulative y) i 0

/-- Divergence of a vector field: the trace of its Fréchet derivative. -/
noncomputable def vectorDivergence {V : Type*} [Fintype V] {m : V → ℕ}
    (v : CumulativePayoff V m → CumulativePayoff V m) (y : CumulativePayoff V m) : ℝ :=
  LinearMap.trace ℝ (CumulativePayoff V m) ↑(fderiv ℝ v y)

/-- Volume conservation at `y`: the divergence of `cumulativeVectorField G` vanishes there.
By Liouville's formula (source Eq. 4) this is the infinitesimal form of volume preservation
by its flow. -/
def VolumeConservativeAt {V : Type*} [Fintype V] {m : V → ℕ}
    (G : PolymatrixGame V m) (y : CumulativePayoff V m) : Prop :=
  vectorDivergence (cumulativeVectorField G) y = 0

/-- Volume conservation everywhere: the divergence of `cumulativeVectorField G` vanishes at
every point. -/
def IsVolumeConservative {V : Type*} [Fintype V] {m : V → ℕ} (G : PolymatrixGame V m) : Prop :=
  ∀ y, VolumeConservativeAt G y

/-- A square matrix game is equivalent to a zero-sum game when it is antisymmetric up to
constant columns: `A = B + 𝟙 (c_1, …, c_n)` with `B` antisymmetric. -/
def EquivalentToZeroSum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ B : Matrix (Fin d) (Fin d) ℝ, ∃ c : Fin d → ℝ,
    (∀ a b, B a b = -B b a) ∧ ∀ a b, A a b = B a b + c b

/-- **Volume conservation of replicator dynamics characterizes zero-sum games
(Boone–Piliouras 2019, Theorem 4).** A polymatrix game with self-loops is volume
conservative in cumulative-payoff space if and only if each of its diagonal games is
equivalent to a zero-sum game. In particular, volume conservation on a nonempty open set
forces volume conservation everywhere.

Volume conservation (at a point) is the vanishing of the divergence of the conjugate
vector field `v(y)_{i,k} = u_{i,k+1}(f⁻¹(y)) - u_{i,0}(f⁻¹(y))`, the infinitesimal form of
preservation of Lebesgue volume by the conjugate flow `ψ` (Liouville's formula). Actions
are `Fin (m i + 1)` with reference action `0` (the source's action `1`); every player has
a self-loop block `G.payoffs i i`, and off-edge blocks may be zero.

For a one-population game (Theorem 3 of the source) the conclusion reads
`A a b = B a b + A b b` with `B` antisymmetric: antisymmetry gives `B b b = 0`, so the
column constant satisfies `c b = A b b`.

Source: V. Boone, G. Piliouras, "From Darwin to Poincaré and von Neumann: recurrence and
cycles in evolutionary and algorithmic game theory", in Web and Internet Economics (WINE
2019), LNCS 11920, Springer, 2019, pp. 85–99, https://doi.org/10.1007/978-3-030-35389-6_7;
numbering as in arXiv:1910.01334, Section 3 (Theorems 2, 3, 4) and Appendix A (divergence
formula, Lemma 7), https://doi.org/10.48550/arXiv.1910.01334. -/
public theorem_wanted isVolumeConservative_iff_diagonal_equivZeroSum
    {V : Type*} [Fintype V] {m : V → ℕ} (G : PolymatrixGame V m) :
    (IsVolumeConservative G ↔ ∀ i, EquivalentToZeroSum (G.payoffs i i)) ∧
      ((∃ U : Set (CumulativePayoff V m), IsOpen U ∧ U.Nonempty ∧
        ∀ y ∈ U, VolumeConservativeAt G y) → IsVolumeConservative G)

end WantedExt.Biology.ReplicatorVolumeConservationWanted
