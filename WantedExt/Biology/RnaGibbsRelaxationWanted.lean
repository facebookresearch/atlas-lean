/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.DirichletForm.SpectralGap
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace WantedExt.Biology.RnaGibbsRelaxationWanted

open Finset Matrix Filter
open MathlibExt.Probability.MarkovMixing

/-- The four letters of a two-Motzkin path, including its two horizontal colours. -/
abbrev Letter := Fin 4

def U : Letter := 0
def H : Letter := 1
def I : Letter := 2
def D : Letter := 3

abbrev Word (m : ℕ) := Fin m → Letter

/-- Number of occurrences of a letter in the first `k` positions. -/
def prefixCount {m : ℕ} (w : Word m) (a : Letter) (k : ℕ) : ℕ :=
  (univ.filter fun i => i.val < k ∧ w i = a).card

/-- Balanced up/down counts and nonnegative height at every prefix. -/
def IsPath {m : ℕ} (w : Word m) : Prop :=
  prefixCount w U m = prefixCount w D m ∧
    ∀ k ≤ m, prefixCount w D k ≤ prefixCount w U k

abbrev Path (m : ℕ) := {w : Word m // IsPath w}

noncomputable instance (m : ℕ) : Fintype (Path m) := Fintype.ofFinite _
noncomputable instance (m : ℕ) : DecidableEq (Path m) := Classical.decEq _

instance (m : ℕ) : Inhabited (Path m) :=
  ⟨⟨fun _ => H, by simp [IsPath, prefixCount, U, H, D]⟩⟩

/-- The energy `α (|U| + |H| + 1) + β |I|` of a path, where `|a|` is the number of occurrences of
the letter `a`. -/
noncomputable def energy (α β : ℝ) {m : ℕ} (x : Path m) : ℝ :=
  α * ((prefixCount x.val U m : ℝ) + prefixCount x.val H m + 1) +
    β * prefixCount x.val I m

noncomputable def partitionFunction (α β : ℝ) (m : ℕ) : ℝ :=
  ∑ x : Path m, Real.exp (-energy α β x)

theorem partitionFunction_pos (α β : ℝ) (m : ℕ) :
    0 < partitionFunction α β m := by
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The Gibbs law on the paths of length `m`: `exp (-energy α β x) / Z`, where `Z` is the sum of
`exp (-energy α β y)` over all paths `y` of length `m`. -/
noncomputable def gibbs (α β : ℝ) (m : ℕ) (x : Path m) : ℝ :=
  Real.exp (-energy α β x) / partitionFunction α β m

theorem gibbs_pos (α β : ℝ) (m : ℕ) (x : Path m) : 0 < gibbs α β m x :=
  div_pos (Real.exp_pos _) (partitionFunction_pos α β m)

theorem gibbs_sum (α β : ℝ) (m : ℕ) : ∑ x, gibbs α β m x = 1 := by
  have h : ∑ x, gibbs α β m x = (∑ x, Real.exp (-energy α β x)) / partitionFunction α β m :=
    (Finset.sum_div Finset.univ (fun x => Real.exp (-energy α β x))
      (partitionFunction α β m)).symm
  rw [h]
  exact div_self (partitionFunction_pos α β m).ne'

def letterAt {m : ℕ} (w : Word m) (i : ℕ) : Letter :=
  if h : i < m then w ⟨i, h⟩ else H

def replacePair {m : ℕ} (w : Word m) (i : ℕ) (a b : Letter) : Word m :=
  fun k => if k.val = i then a else if k.val = i + 1 then b else w k

def swap {m : ℕ} (w : Word m) (i j : ℕ) : Word m :=
  fun k => if k.val = i then letterAt w j else if k.val = j then letterAt w i else w k

def vertical (a : Letter) : Prop := a = U ∨ a = D
def horizontal (a : Letter) : Prop := a = H ∨ a = I

noncomputable def wordMass {m : ℕ} (w : Word m) (y : Path m) : ℝ := by
  classical
  exact if w = y.val then 1 else 0

/-- Uniform averaging over positions; an empty selection contributes no off-diagonal mass. -/
noncomputable def average (n : ℕ) (f : Fin n → ℝ) : ℝ :=
  (∑ i, f i) / n

/-- Adjacent `UD`/`HH` heat-bath proposals with respective weights `1`, `exp (-α)`. -/
noncomputable def pairProposal (α : ℝ) {m : ℕ} (x y : Path m) : ℝ := by
  classical
  exact average (m - 1) fun i =>
    let a := letterAt x.val i.val
    let b := letterAt x.val (i.val + 1)
    if (a = U ∧ b = D) ∨ (a = H ∧ b = H) then
      (wordMass (replacePair x.val i.val U D) y +
        Real.exp (-α) * wordMass (replacePair x.val i.val H H) y) /
          (1 + Real.exp (-α))
    else wordMass x.val y

/-- Single-position `H`/`I` heat-bath proposals with weights `exp (-α)`, `exp (-β)`. -/
noncomputable def colourProposal (α β : ℝ) {m : ℕ} (x y : Path m) : ℝ := by
  classical
  exact average m fun i =>
    if horizontal (x.val i) then
      (Real.exp (-α) * wordMass (Function.update x.val i H) y +
        Real.exp (-β) * wordMass (Function.update x.val i I) y) /
          (Real.exp (-α) + Real.exp (-β))
    else wordMass x.val y

/-- Proposal mass from `x` to `y` of the swap move: positions `i` and `j` are chosen independently
and uniformly among the `m` positions; if `x i` and `x j` are both `U` or `D`, the word with these
two letters swapped is proposed, and otherwise `x`; a proposed word that is not a path gives no
mass. -/
noncomputable def verticalProposal {m : ℕ} (x y : Path m) : ℝ := by
  classical
  exact average m fun i => average m fun j =>
    if vertical (x.val i) ∧ vertical (x.val j) then
      wordMass (swap x.val i.val j.val) y
    else wordMass x.val y

/-- Adjacent mixed vertical/horizontal transpositions, in either order. -/
noncomputable def mixedProposal {m : ℕ} (x y : Path m) : ℝ := by
  classical
  exact average (m - 1) fun i =>
    let a := letterAt x.val i.val
    let b := letterAt x.val (i.val + 1)
    if (vertical a ∧ horizontal b) ∨ (horizontal a ∧ vertical b) then
      wordMass (swap x.val i.val (i.val + 1)) y
    else wordMass x.val y

/-- One quarter per move type and one half for accepting a valid proposal. -/
noncomputable def acceptedMass (α β : ℝ) {m : ℕ} (x y : Path m) : ℝ :=
  (pairProposal α x y + colourProposal α β x y +
    verticalProposal x y + mixedProposal x y) / 8

/-- The transition matrix: `acceptedMass α β x y` from `x` to each `y ≠ x`, and the remaining mass
`1 - ∑_{z ≠ x} acceptedMass α β x z` on `x` itself, so that invalid proposals, ineligible positions
and rejected moves all stay at `x`. -/
noncomputable def transition (α β : ℝ) (m : ℕ) : Matrix (Path m) (Path m) ℝ :=
  fun x y => if x = y then
    1 - ∑ z ∈ univ.erase x, acceptedMass α β x z
  else acceptedMass α β x y

/-- The spectral gap of `transition α β m` for `π = gibbs α β m`: the infimum of `E(f, f) / Var(f)`
over the `f` with `Var(f) ≠ 0`, where `E(f, f) = ½ ∑ π(x) P(x, y) (f x - f y)²` and
`Var(f) = ½ ∑ (f x - f y)² π(x) π(y)`, and `0` if there is no such `f`. -/
noncomputable def gap (α β : ℝ) (m : ℕ) : ℝ :=
  MathlibExt.Probability.DirichletForm.spectralGap (gibbs α β m)
    (fun x => (gibbs_pos α β m x).le) (gibbs_sum α β m) (transition α β m)

noncomputable def relaxationTime (α β : ℝ) (m : ℕ) : ℝ := (gap α β m)⁻¹

noncomputable def piMin (α β : ℝ) (m : ℕ) : ℝ :=
  (univ : Finset (Path m)).inf' Finset.univ_nonempty (gibbs α β m)

/-- Uniform total-variation mixing at accuracy `ε`, from this time onwards. -/
def MixedAfter (α β : ℝ) (m t : ℕ) (ε : ℝ) : Prop :=
  ∀ s ≥ t, ∀ x : Path m,
    tvDist (fun y => (transition α β m ^ s) x y) (gibbs α β m) ≤ ε

/-- The least `t` with `MixedAfter α β m t ε`, and `0` if there is none. -/
noncomputable def mixingTime (α β : ℝ) (m : ℕ) (ε : ℝ) : ℕ :=
  sInf {t | MixedAfter α β m t ε}

/-- **Polynomial relaxation and mixing for the RNA two-Motzkin Gibbs sampler.**
For every fixed `α, β`, the relaxation time is `O(m^7)`, the state space has size at most
`4^m`, and each Gibbs mass is at least `exp (-2 (|α| + |β|) m) / |Ω|`. The chain is stochastic,
lazy, irreducible, reversible, and stationary for the Gibbs law. For `0 < ε < 1`, its actual
total-variation mixing time satisfies the spectral-gap logarithmic bound and the resulting
polynomial bound, uniformly in `m` and with constants depending only on `α, β`.

Discrete time requires a ceiling in the mixing bound. The nontrivial spectral and mixing
claims use `m ≥ 1`; length zero has a single state and the imported gap convention is zero.
Positions are selected uniformly from all positions (adjacent starts for pair moves), with
independent position choices for the vertical swap; ineligible selections hold.

Sources: A. Kirkpatrick and K. Patton, "Markov Chain-based Sampling for Exploring RNA Secondary
Structure under the Nearest Neighbor Thermodynamic Model" (2020), Sections 2–3 and Theorem 4.5,
https://doi.org/10.48550/arXiv.2004.01089; published with P. Tetali and C. Mitchell in
Mathematical and Computational Applications 25 (2020) 67, https://doi.org/10.3390/mca25040067. -/
public theorem_wanted relaxationTime_isBigO (α β : ℝ) :
    (∀ m : ℕ, Fintype.card (Path m) ≤ 4 ^ m ∧
      ∀ x : Path m, Real.exp (-(2 * (|α| + |β|)) * m) /
        Fintype.card (Path m) ≤ gibbs α β m x) ∧
    (∀ m : ℕ, (∀ x y, 0 ≤ transition α β m x y) ∧
      (∀ x, ∑ y, transition α β m x y = 1) ∧
      (∀ x, (1 / 2 : ℝ) ≤ transition α β m x x) ∧
      (∀ x y : Path m, ∃ t : ℕ, 0 < (transition α β m ^ t) x y) ∧
      ProbabilityTheory.IsDetailedBalance (gibbs α β m) (transition α β m) ∧
      (∀ y, ∑ x, gibbs α β m x * transition α β m x y = gibbs α β m y)) ∧
    Asymptotics.IsBigO atTop (relaxationTime α β) (fun m : ℕ => (m : ℝ) ^ 7) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      0 < gap α β m ∧ relaxationTime α β m ≤ C * (m : ℝ) ^ 7 ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∃ t : ℕ, MixedAfter α β m t ε) ∧
        mixingTime α β m ε ≤
          ⌈relaxationTime α β m * Real.log (1 / (piMin α β m * ε))⌉₊ ∧
        mixingTime α β m ε ≤
          ⌈C * (m : ℝ) ^ 7 *
            ((2 * (|α| + |β|) + Real.log 4) * m + Real.log (1 / ε))⌉₊

end WantedExt.Biology.RnaGibbsRelaxationWanted
