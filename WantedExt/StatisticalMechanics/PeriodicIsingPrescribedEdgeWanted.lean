/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Periodic Ising lattices with a prescribed edge -/

open Filter Topology

namespace WantedExt.StatisticalMechanics

/-- Sites of the half-plane lattice: pairs `(x, y)` with `x ∈ ℤ` and `y ∈ ℕ`. The row
`y = 0` is the edge. -/
abbrev HalfPlaneSite : Type := ℤ × ℕ

/-- A spin configuration assigns every half-plane site a spin in `{0, 1}`. -/
abbrev SpinConfig : Type := HalfPlaneSite → Fin 2

/-- A configuration agrees with the prescribed edge `e` when its edge row equals `e`. -/
def AgreesOnEdge (s : SpinConfig) (e : ℤ → Fin 2) : Prop :=
  ∀ x : ℤ, s (x, 0) = e x

/-- An edge configuration is eventually periodic when it repeats with some positive period
outside a finite central word, with possibly different periods to the left and to the right. -/
def IsEventuallyPeriodic (e : ℤ → Fin 2) : Prop :=
  ∃ N L R : ℕ, 0 < L ∧ 0 < R ∧
    (∀ x : ℤ, (N : ℤ) ≤ x → e (x + (L : ℤ)) = e x) ∧
    (∀ x : ℤ, x ≤ (-(N : ℤ)) → e (x - (R : ℤ)) = e x)

/-- A finite Ising block on a `K × K` square: integer couplings and integer fields. -/
structure IsingBlock (K : ℕ) where
  coupling : (Fin K × Fin K) → (Fin K × Fin K) → ℤ
  field : (Fin K × Fin K) → ℤ

/-- Two block sites are adjacent when their `ℓ₁` distance is `1`. -/
def blockAdjacent {K : ℕ} (x y : Fin K × Fin K) : Prop :=
  ((x.1.val : ℤ) - (y.1.val : ℤ)).natAbs + ((x.2.val : ℤ) - (y.2.val : ℤ)).natAbs = 1

/-- Couplings are finite-range: `c x y = 0` unless `x` and `y` are adjacent. -/
def IsFiniteRange {K : ℕ} (B : IsingBlock K) : Prop :=
  ∀ x y : Fin K × Fin K, ¬ blockAdjacent x y → B.coupling x y = 0

/-- The block Hamiltonian `H_K`: pairwise coupling energy plus field energy. -/
def blockEnergy {K : ℕ} (B : IsingBlock K) (t : Fin K × Fin K → Fin 2) : ℤ :=
  (∑ x : Fin K × Fin K, ∑ y : Fin K × Fin K,
    B.coupling x y * ((t x).val : ℤ) * ((t y).val : ℤ)) +
  ∑ x : Fin K × Fin K, B.field x * ((t x).val : ℤ)

/-- The lattice site of block offset `p` in the copy indexed by `C = (i, j)`: copies sit on
squares of side `K` starting at multiples of `K - 1`, so adjacent copies share a row or column. -/
def copySite {K : ℕ} (C : ℤ × ℕ) (p : Fin K × Fin K) : HalfPlaneSite :=
  (((K : ℤ) - 1) * C.1 + (p.1.val : ℤ), (K - 1) * C.2 + p.2.val)

/-- The restriction of a configuration to one copy of the block. -/
def restrictToCopy {K : ℕ} (s : SpinConfig) (C : ℤ × ℕ) : (Fin K × Fin K → Fin 2) :=
  fun p => s (copySite C p)

/-- Two configurations differ finitely when they disagree at finitely many sites. -/
def DifferFinitely (s s' : SpinConfig) : Prop :=
  {x : HalfPlaneSite | s' x ≠ s x}.Finite

/-- The energy change in one copy when passing from `s` to `s'`. -/
def energyDiff {K : ℕ} (B : IsingBlock K) (s s' : SpinConfig) (C : ℤ × ℕ) : ℤ :=
  blockEnergy B (restrictToCopy s' C) - blockEnergy B (restrictToCopy s C)

/-- A ground state agrees with the edge and no finite change lowers its energy: for every
edge-agreeing `s'` differing from `s` at finitely many sites, the sum of the energy changes over
the affected copies is nonnegative. The sum is a `finsum`, which equals that finite sum since
unaffected copies contribute `0`. -/
noncomputable def IsGroundState {K : ℕ} (B : IsingBlock K) (e : ℤ → Fin 2)
    (s : SpinConfig) : Prop :=
  AgreesOnEdge s e ∧ ∀ s' : SpinConfig, AgreesOnEdge s' e → DifferFinitely s s' →
    0 ≤ ∑ᶠ C : ℤ × ℕ, energyDiff B s s' C

/-- A simultaneous block minimizer agrees with the edge and minimizes `H_K` on every copy. -/
def IsSimultaneousBlockMinimizer {K : ℕ} (B : IsingBlock K) (e : ℤ → Fin 2)
    (s : SpinConfig) : Prop :=
  AgreesOnEdge s e ∧ ∀ C : ℤ × ℕ, ∀ t : Fin K × Fin K → Fin 2,
    blockEnergy B (restrictToCopy s C) ≤ blockEnergy B t

/-- The box `[-n, n] × [0, n]` of half-plane sites. -/
def boxSites (n : ℕ) : Finset HalfPlaneSite :=
  Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.range (n + 1)

/-- The density of `1`-spins in the box `[-n, n] × [0, n]`. -/
noncomputable def oneDensity (s : SpinConfig) (n : ℕ) : ℝ :=
  (((boxSites n).filter (fun x => s x = 1)).card : ℝ) /
    ((((2 * n + 1) * (n + 1) : ℕ)) : ℝ)

/-- The all-zero configuration. -/
def allZero : SpinConfig := fun _ => 0

/-- The configuration equal to `1` everywhere above the edge and `0` on it. -/
def allOneAbove : SpinConfig := fun x => if x.2 = 0 then 0 else 1

/-- Every simultaneous block minimizer of a periodic Ising lattice is a ground state. Moreover,
for the zero block Hamiltonian with the all-zero edge, the all-zero configuration and the
configuration equal to `1` above the edge are both ground states (indeed simultaneous block
minimizers) with magnetizations `0` and `1`: two ground states of one lattice have different
densities, so "`P(s) = p` at ground state `s`" has no fixed answer. Finally, for `K = 2`, the
block with zero couplings and field `1` at `(0, 0)`, `-2` at `(1, 0)` and `0` elsewhere, with the
all-one edge, has the all-one configuration as a ground state while no simultaneous block
minimizer exists: a lattice may have ground states but no simultaneous block minimizer. The
finite sum over affected copies is read as a `finsum`, and eventual periodicity of the edge as
periodicity outside a finite central word. The page's finite-lattice contrast is not stated here.

Sources: M. Gu, C. Weedbrook, Á. Perales and M. A. Nielsen, "More really is different",
arXiv:0809.0151v1, sections "Reductionism and the Periodic Ising Lattice", "The Approach", "The
Cellular Automata Encoding" and "Undecidable Macroscopic Observables", Appendix A; M. Gu and
Á. Perales, "Encoding universal computation in the ground states of Ising lattices",
arXiv:1204.1084v2, Sections I and V; A. Perales-Eceiza et al., "Undecidability in physics: a
review", arXiv:2410.16532v2, Section 5.1.1. -/
public theorem_wanted periodic_ising_zero_block_densities (K : ℕ) (hK : 2 ≤ K) :
    (∀ B : IsingBlock K, ∀ e : ℤ → Fin 2, ∀ s : SpinConfig,
      IsSimultaneousBlockMinimizer B e s → IsGroundState B e s) ∧
    let B : IsingBlock K := ⟨fun _ _ => 0, fun _ => 0⟩
    let e : ℤ → Fin 2 := fun _ => 0
    IsFiniteRange B ∧ IsEventuallyPeriodic e ∧
    IsGroundState B e allZero ∧ IsGroundState B e allOneAbove ∧
    IsSimultaneousBlockMinimizer B e allZero ∧ IsSimultaneousBlockMinimizer B e allOneAbove ∧
    Tendsto (oneDensity allZero) atTop (𝓝 0) ∧ Tendsto (oneDensity allOneAbove) atTop (𝓝 1) ∧
    let B₂ : IsingBlock 2 :=
      ⟨fun _ _ => 0, fun p =>
        if p.1.val = 0 ∧ p.2.val = 0 then 1
        else if p.1.val = 1 ∧ p.2.val = 0 then -2 else 0⟩
    let e₁ : ℤ → Fin 2 := fun _ => 1
    IsFiniteRange B₂ ∧ IsEventuallyPeriodic e₁ ∧
    IsGroundState B₂ e₁ (fun _ => 1) ∧ ¬ ∃ s, IsSimultaneousBlockMinimizer B₂ e₁ s

end WantedExt.StatisticalMechanics
