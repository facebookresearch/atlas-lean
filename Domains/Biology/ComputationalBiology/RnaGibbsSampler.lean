/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DirichletForm.SpectralGap
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat

/-!
# The RNA two-Motzkin Gibbs sampler

The heat-bath Markov chain of Kirkpatrick and Patton on two-Motzkin paths of length `m`, words over
the letters `U`, `H`, `I` and `D` whose up and down steps balance and never go below zero. The
Gibbs law weights a path `x` by `exp (-energy α β x)`, where the energy is
`α (|U| + |H| + 1) + β |I|`. One step picks one of four move types with probability `1/4` and
accepts a valid proposal with probability `1/2`: adjacent `UD`/`HH` exchanges and single-position
`H`/`I` recolourings by heat bath, swaps of two up/down letters at independently chosen positions,
and adjacent transpositions of an up/down letter with a horizontal one.

## Main results

* `card_path_le`, `le_gibbs`: there are at most `4 ^ m` paths, and every Gibbs mass is at least
  `exp (-2 (|α| + |β|) m)` divided by their number.
* `transition_nonneg`, `sum_transition`, `half_le_transition_self`: the transition matrix is
  stochastic and lazy.
* `isDetailedBalance_transition`, `gibbs_stationary`: it is reversible, hence stationary, for the
  Gibbs law.
* `exists_transition_pow_pos`: it is irreducible.
* `elementary_properties`: these properties, as stated in the first two parts of the wanted
  statement `relaxationTime_isBigO`.

## References

* A. Kirkpatrick and K. Patton, "Markov Chain-based Sampling for Exploring RNA Secondary Structure
  under the Nearest Neighbor Thermodynamic Model" (2020), Sections 2–3,
  <https://doi.org/10.48550/arXiv.2004.01089>; published with P. Tetali and C. Mitchell in
  Mathematical and Computational Applications 25 (2020) 67,
  <https://doi.org/10.3390/mca25040067>.
-/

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

/-! ### Counting and the Gibbs lower bound -/

/-- **There are at most `4 ^ m` two-Motzkin paths of length `m`**: each is a word of length `m`
over the four letters `U`, `H`, `I` and `D`.

Source: derived here, for the two-Motzkin paths of A. Kirkpatrick and K. Patton, "Markov
Chain-based Sampling for Exploring RNA Secondary Structure under the Nearest Neighbor
Thermodynamic Model" (2020), Section 2.1, https://doi.org/10.48550/arXiv.2004.01089. -/
theorem card_path_le (m : ℕ) : Fintype.card (Path m) ≤ 4 ^ m := by
  classical
  calc Fintype.card (Path m) ≤ Fintype.card (Word m) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = 4 ^ m := by simp [Word, Letter]

private theorem prefixCount_le {m : ℕ} (w : Word m) (a : Letter) (k : ℕ) :
    prefixCount w a k ≤ m := by
  unfold prefixCount
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem energy_sub_le (α β : ℝ) {m : ℕ} (x y : Path m) :
    energy α β x - energy α β y ≤ 2 * (|α| + |β|) * m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e1 : (prefixCount x.val U m : ℝ) ≤ m := by exact_mod_cast prefixCount_le x.val U m
  have e2 : (prefixCount x.val H m : ℝ) ≤ m := by exact_mod_cast prefixCount_le x.val H m
  have e3 : (prefixCount x.val I m : ℝ) ≤ m := by exact_mod_cast prefixCount_le x.val I m
  have e4 : (prefixCount y.val U m : ℝ) ≤ m := by exact_mod_cast prefixCount_le y.val U m
  have e5 : (prefixCount y.val H m : ℝ) ≤ m := by exact_mod_cast prefixCount_le y.val H m
  have e6 : (prefixCount y.val I m : ℝ) ≤ m := by exact_mod_cast prefixCount_le y.val I m
  have h1 : (0 : ℝ) ≤ prefixCount x.val U m := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ prefixCount x.val H m := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ prefixCount x.val I m := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ prefixCount y.val U m := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ prefixCount y.val H m := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ prefixCount y.val I m := Nat.cast_nonneg _
  set a₁ : ℝ := (prefixCount x.val U m : ℝ)
  set a₂ : ℝ := (prefixCount x.val H m : ℝ)
  set a₃ : ℝ := (prefixCount x.val I m : ℝ)
  set c₁ : ℝ := (prefixCount y.val U m : ℝ)
  set c₂ : ℝ := (prefixCount y.val H m : ℝ)
  set c₃ : ℝ := (prefixCount y.val I m : ℝ)
  have hd : energy α β x - energy α β y = α * ((a₁ + a₂) - (c₁ + c₂)) + β * (a₃ - c₃) := by
    simp only [energy, a₁, a₂, a₃, c₁, c₂, c₃]; ring
  rw [hd]
  have hA : α * ((a₁ + a₂) - (c₁ + c₂)) ≤ |α| * (2 * m) := by
    calc α * ((a₁ + a₂) - (c₁ + c₂)) ≤ |α * ((a₁ + a₂) - (c₁ + c₂))| := le_abs_self _
      _ = |α| * |(a₁ + a₂) - (c₁ + c₂)| := abs_mul _ _
      _ ≤ |α| * (2 * m) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
        rw [abs_le]; constructor <;> linarith
  have hB : β * (a₃ - c₃) ≤ |β| * m := by
    calc β * (a₃ - c₃) ≤ |β * (a₃ - c₃)| := le_abs_self _
      _ = |β| * |a₃ - c₃| := abs_mul _ _
      _ ≤ |β| * m := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
        rw [abs_le]; constructor <;> linarith
  have := abs_nonneg β
  nlinarith [abs_nonneg α, abs_nonneg β]

/-- **Lower bound on the Gibbs masses.** Every path `x` of length `m` has Gibbs mass at least
`exp (-2 (|α| + |β|) m) / |Ω|`, where `|Ω|` is the number of paths of length `m`: the energies of
two paths differ by at most `2 (|α| + |β|) m`.

Source: derived here, for the energy (4) of A. Kirkpatrick and K. Patton, "Markov Chain-based
Sampling for Exploring RNA Secondary Structure under the Nearest Neighbor Thermodynamic Model"
(2020), Section 2.2, https://doi.org/10.48550/arXiv.2004.01089. -/
theorem le_gibbs (α β : ℝ) (m : ℕ) (x : Path m) :
    Real.exp (-(2 * (|α| + |β|)) * m) / Fintype.card (Path m) ≤ gibbs α β m x := by
  have hc : (0 : ℝ) < Fintype.card (Path m) := by exact_mod_cast Fintype.card_pos
  have hZ := partitionFunction_pos α β m
  rw [gibbs, div_le_div_iff₀ hc hZ, partitionFunction]
  calc Real.exp (-(2 * (|α| + |β|)) * m) * ∑ y : Path m, Real.exp (-energy α β y)
      = ∑ y : Path m, Real.exp (-(2 * (|α| + |β|)) * m) * Real.exp (-energy α β y) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _y : Path m, Real.exp (-energy α β x) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := energy_sub_le α β x y
        linarith
    _ = Real.exp (-energy α β x) * Fintype.card (Path m) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-! ### The transition matrix is stochastic and lazy -/

private theorem wordMass_nonneg {m : ℕ} (w : Word m) (y : Path m) : 0 ≤ wordMass w y := by
  unfold wordMass; split_ifs <;> norm_num

private theorem wordMass_eq_zero {m : ℕ} {w : Word m} {y : Path m} (h : w ≠ y.val) :
    wordMass w y = 0 := by
  unfold wordMass; simp [h]

private theorem wordMass_self {m : ℕ} (y : Path m) : wordMass y.val y = 1 := by
  unfold wordMass; simp

private theorem sum_wordMass_le {m : ℕ} (w : Word m) : ∑ y : Path m, wordMass w y ≤ 1 := by
  by_cases h : ∃ y₀ : Path m, y₀.val = w
  · obtain ⟨y₀, rfl⟩ := h
    rw [Finset.sum_eq_single y₀ (fun b _ hb => wordMass_eq_zero fun he => hb (Subtype.ext he.symm))
      (fun h => absurd (Finset.mem_univ _) h), wordMass_self]
  · have h0 : ∀ y : Path m, wordMass w y = 0 := fun y =>
      wordMass_eq_zero fun he => h ⟨y, he.symm⟩
    simp [h0]

private theorem average_nonneg {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ average n f :=
  div_nonneg (Finset.sum_nonneg fun i _ => hf i) (Nat.cast_nonneg n)

private theorem average_le_one {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, f i ≤ 1) : average n f ≤ 1 := by
  unfold average
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hn']
    calc ∑ i, f i ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hf i
      _ = n := by simp

private theorem sum_average {m n : ℕ} (g : Fin n → Path m → ℝ) :
    ∑ y : Path m, average n (fun i => g i y) = average n fun i => ∑ y, g i y := by
  unfold average
  rw [← Finset.sum_div, Finset.sum_comm]

private theorem heatBath_sum_le {m : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (w₁ w₂ : Word m) :
    ∑ y : Path m, (p * wordMass w₁ y + q * wordMass w₂ y) / (p + q) ≤ 1 := by
  rw [← Finset.sum_div, div_le_one (by linarith), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have h1 := sum_wordMass_le w₁
  have h2 := sum_wordMass_le w₂
  nlinarith

private theorem heatBath_nonneg {m : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (w₁ w₂ : Word m)
    (y : Path m) : 0 ≤ (p * wordMass w₁ y + q * wordMass w₂ y) / (p + q) :=
  div_nonneg (add_nonneg (mul_nonneg hp.le (wordMass_nonneg _ _))
    (mul_nonneg hq.le (wordMass_nonneg _ _))) (by linarith)

private theorem pairProposal_nonneg (α : ℝ) {m : ℕ} (x y : Path m) : 0 ≤ pairProposal α x y := by
  unfold pairProposal
  refine average_nonneg fun i => ?_
  dsimp only
  split_ifs
  · simpa using heatBath_nonneg one_pos (Real.exp_pos (-α)) (replacePair x.val i.val U D)
      (replacePair x.val i.val H H) y
  · exact wordMass_nonneg _ _

private theorem sum_pairProposal_le (α : ℝ) {m : ℕ} (x : Path m) :
    ∑ y, pairProposal α x y ≤ 1 := by
  unfold pairProposal
  rw [sum_average]
  refine average_le_one fun i => ?_
  dsimp only
  split_ifs
  · simpa using heatBath_sum_le one_pos (Real.exp_pos (-α)) (replacePair x.val i.val U D)
      (replacePair x.val i.val H H)
  · exact sum_wordMass_le _

private theorem colourProposal_nonneg (α β : ℝ) {m : ℕ} (x y : Path m) :
    0 ≤ colourProposal α β x y := by
  unfold colourProposal
  refine average_nonneg fun i => ?_
  split_ifs
  · exact heatBath_nonneg (Real.exp_pos (-α)) (Real.exp_pos (-β)) _ _ y
  · exact wordMass_nonneg _ _

private theorem sum_colourProposal_le (α β : ℝ) {m : ℕ} (x : Path m) :
    ∑ y, colourProposal α β x y ≤ 1 := by
  unfold colourProposal
  rw [sum_average]
  refine average_le_one fun i => ?_
  split_ifs
  · exact heatBath_sum_le (Real.exp_pos (-α)) (Real.exp_pos (-β)) _ _
  · exact sum_wordMass_le _

private theorem verticalProposal_nonneg {m : ℕ} (x y : Path m) : 0 ≤ verticalProposal x y := by
  unfold verticalProposal
  refine average_nonneg fun i => average_nonneg fun j => ?_
  split_ifs <;> exact wordMass_nonneg _ _

private theorem sum_verticalProposal_le {m : ℕ} (x : Path m) : ∑ y, verticalProposal x y ≤ 1 := by
  unfold verticalProposal
  rw [sum_average]
  refine average_le_one fun i => ?_
  rw [sum_average]
  refine average_le_one fun j => ?_
  split_ifs <;> exact sum_wordMass_le _

private theorem mixedProposal_nonneg {m : ℕ} (x y : Path m) : 0 ≤ mixedProposal x y := by
  unfold mixedProposal
  refine average_nonneg fun i => ?_
  dsimp only
  split_ifs <;> exact wordMass_nonneg _ _

private theorem sum_mixedProposal_le {m : ℕ} (x : Path m) : ∑ y, mixedProposal x y ≤ 1 := by
  unfold mixedProposal
  rw [sum_average]
  refine average_le_one fun i => ?_
  dsimp only
  split_ifs <;> exact sum_wordMass_le _

private theorem acceptedMass_nonneg (α β : ℝ) {m : ℕ} (x y : Path m) :
    0 ≤ acceptedMass α β x y := by
  unfold acceptedMass
  have := pairProposal_nonneg α x y
  have := colourProposal_nonneg α β x y
  have := verticalProposal_nonneg x y
  have := mixedProposal_nonneg x y
  positivity

private theorem sum_acceptedMass_le (α β : ℝ) {m : ℕ} (x : Path m) :
    ∑ y, acceptedMass α β x y ≤ 1 / 2 := by
  unfold acceptedMass
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have := sum_pairProposal_le α x
  have := sum_colourProposal_le α β x
  have := sum_verticalProposal_le x
  have := sum_mixedProposal_le x
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  linarith

/-- **The chain is lazy**: it stays put with probability at least `1/2`: each of the four move
types moves with probability at most `1/2`.

Source: derived here, for the chain of A. Kirkpatrick and K. Patton, "Markov Chain-based Sampling
for Exploring RNA Secondary Structure under the Nearest Neighbor Thermodynamic Model" (2020),
Section 3, https://doi.org/10.48550/arXiv.2004.01089. -/
theorem half_le_transition_self (α β : ℝ) (m : ℕ) (x : Path m) :
    (1 / 2 : ℝ) ≤ transition α β m x x := by
  have h1 : ∑ z ∈ univ.erase x, acceptedMass α β x z ≤ ∑ z, acceptedMass α β x z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun z _ _ => acceptedMass_nonneg α β x z
  have h2 := sum_acceptedMass_le α β x
  have h3 : transition α β m x x = 1 - ∑ z ∈ univ.erase x, acceptedMass α β x z := by
    simp [transition]
  linarith

/-- **The transition matrix is nonnegative.**

Source: derived here, for the chain of A. Kirkpatrick and K. Patton, "Markov Chain-based Sampling
for Exploring RNA Secondary Structure under the Nearest Neighbor Thermodynamic Model" (2020),
Section 3, https://doi.org/10.48550/arXiv.2004.01089. -/
theorem transition_nonneg (α β : ℝ) (m : ℕ) (x y : Path m) : 0 ≤ transition α β m x y := by
  by_cases h : x = y
  · subst h; linarith [half_le_transition_self α β m x]
  · have h3 : transition α β m x y = acceptedMass α β x y := by simp [transition, h]
    rw [h3]; exact acceptedMass_nonneg α β x y

/-- **The transition matrix is stochastic**: its rows sum to `1`.

Source: derived here, for the chain of A. Kirkpatrick and K. Patton, "Markov Chain-based Sampling
for Exploring RNA Secondary Structure under the Nearest Neighbor Thermodynamic Model" (2020),
Section 3, https://doi.org/10.48550/arXiv.2004.01089. -/
theorem sum_transition (α β : ℝ) (m : ℕ) (x : Path m) : ∑ y, transition α β m x y = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have : ∑ y ∈ univ.erase x, transition α β m x y = ∑ y ∈ univ.erase x, acceptedMass α β x y :=
    Finset.sum_congr rfl fun y hy => by
      simp [transition, (Finset.ne_of_mem_erase hy).symm]
  rw [this]
  have h3 : transition α β m x x = 1 - ∑ z ∈ univ.erase x, acceptedMass α β x z := by
    simp [transition]
  rw [h3]
  ring

/-! ### Energies of modified words -/

/-- The energy contribution of one letter: `α` for `U` and `H`, `β` for `I`, `0` for `D`. -/
private noncomputable def letterWeight (α β : ℝ) (a : Letter) : ℝ :=
  if a = U then α else if a = H then α else if a = I then β else 0

private theorem prefixCount_eq_sum {m : ℕ} (w : Word m) (a : Letter) :
    (prefixCount w a m : ℝ) = ∑ k, if w k = a then (1 : ℝ) else 0 := by
  classical
  unfold prefixCount
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by simp [k.isLt]

/-- The energy as a sum of letter weights, `α + ∑ₖ φ(xₖ)`. -/
private noncomputable def wordEnergy (α β : ℝ) {m : ℕ} (w : Word m) : ℝ :=
  α + ∑ k, letterWeight α β (w k)

private theorem energy_eq_wordEnergy (α β : ℝ) {m : ℕ} (x : Path m) :
    energy α β x = wordEnergy α β x.val := by
  have : ∀ k, letterWeight α β (x.val k) = α * (if x.val k = U then 1 else 0) +
      α * (if x.val k = H then 1 else 0) + β * (if x.val k = I then 1 else 0) := by
    intro k
    unfold letterWeight
    generalize x.val k = a
    fin_cases a <;> simp [U, H, I]
  rw [energy, prefixCount_eq_sum, prefixCount_eq_sum, prefixCount_eq_sum, wordEnergy,
    Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private theorem swap_eq_comp {m : ℕ} (w : Word m) (i j : Fin m) :
    swap w i.val j.val = w ∘ Equiv.swap i j := by
  funext k
  simp only [swap, Function.comp_apply, Equiv.swap_apply_def, letterAt, i.isLt, j.isLt,
    dite_true, Fin.ext_iff]
  split_ifs <;> simp_all

private theorem wordEnergy_swap (α β : ℝ) {m : ℕ} (w : Word m) (i j : Fin m) :
    wordEnergy α β (swap w i.val j.val) = wordEnergy α β w := by
  rw [swap_eq_comp, wordEnergy, wordEnergy]
  congr 1
  exact Equiv.sum_comp (Equiv.swap i j) (fun k => letterWeight α β (w k))

private theorem swap_swap {m : ℕ} (w : Word m) (i j : Fin m) :
    swap (swap w i.val j.val) i.val j.val = w := by
  rw [swap_eq_comp, swap_eq_comp]
  funext k
  simp

private theorem swap_apply_left {m : ℕ} (w : Word m) (i j : Fin m) :
    swap w i.val j.val i = w j := by
  rw [swap_eq_comp]; simp

private theorem swap_apply_right {m : ℕ} (w : Word m) (i j : Fin m) :
    swap w i.val j.val j = w i := by
  rw [swap_eq_comp]; simp

/-! ### Reversibility -/

private theorem balance_average {n : ℕ} {a b : ℝ} {f g : Fin n → ℝ}
    (h : ∀ i, a * f i = b * g i) : a * average n f = b * average n g := by
  unfold average
  rw [← mul_div_assoc, ← mul_div_assoc, Finset.mul_sum, Finset.mul_sum]
  exact congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i _ => h i)

private theorem gibbs_balance_of (α β : ℝ) {m : ℕ} {x y : Path m} {A B : ℝ}
    (h : Real.exp (-energy α β x) * A = Real.exp (-energy α β y) * B) :
    gibbs α β m x * A = gibbs α β m y * B := by
  unfold gibbs
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, h]

open Classical in
private theorem swapTerm_balance (α β : ℝ) {m : ℕ} (C : Letter → Letter → Prop)
    (hC : ∀ a b, C a b → C b a) (i j : Fin m) (x y : Path m) :
    Real.exp (-energy α β x) *
        (if C (x.val i) (x.val j) then wordMass (swap x.val i.val j.val) y
          else wordMass x.val y) =
      Real.exp (-energy α β y) *
        (if C (y.val i) (y.val j) then wordMass (swap y.val i.val j.val) x
          else wordMass y.val x) := by
  by_cases hxy : x = y
  · subst hxy; rfl
  have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  by_cases hx : C (x.val i) (x.val j)
  · rw [ite_eq_left hx]
    by_cases hs : swap x.val i.val j.val = y.val
    · have hy : C (y.val i) (y.val j) := by
        rw [← hs, swap_apply_left, swap_apply_right]; exact hC _ _ hx
      have hs' : swap y.val i.val j.val = x.val := by rw [← hs, swap_swap]
      have hE : energy α β x = energy α β y := by
        rw [energy_eq_wordEnergy, energy_eq_wordEnergy, ← hs, wordEnergy_swap]
      rw [ite_eq_left hy, hs', wordMass_self, hE, show wordMass (swap x.val i.val j.val) y = 1 by
        rw [hs]; exact wordMass_self y]
    · rw [wordMass_eq_zero hs]
      split_ifs with hy
      · have : swap y.val i.val j.val ≠ x.val := fun h => hs (by rw [← h, swap_swap])
        rw [wordMass_eq_zero this, mul_zero, mul_zero]
      · rw [wordMass_eq_zero (Ne.symm hne), mul_zero, mul_zero]
  · rw [ite_eq_right hx, wordMass_eq_zero hne]
    split_ifs with hy
    · have : swap y.val i.val j.val ≠ x.val := fun h =>
        hx (by rw [← h, swap_apply_left, swap_apply_right]; exact hC _ _ hy)
      rw [wordMass_eq_zero this, mul_zero, mul_zero]
    · rw [wordMass_eq_zero (Ne.symm hne), mul_zero, mul_zero]

private theorem verticalProposal_balance (α β : ℝ) {m : ℕ} (x y : Path m) :
    gibbs α β m x * verticalProposal x y = gibbs α β m y * verticalProposal y x := by
  refine gibbs_balance_of α β ?_
  unfold verticalProposal
  refine balance_average fun i => balance_average fun j => ?_
  convert swapTerm_balance α β (fun a b => vertical a ∧ vertical b)
    (fun a b h => ⟨h.2, h.1⟩) i j x y using 2 <;> split_ifs <;> rfl

private theorem letterAt_of_lt {m : ℕ} (w : Word m) {i : ℕ} (h : i < m) :
    letterAt w i = w ⟨i, h⟩ := by
  simp [letterAt, h]

private theorem mixedProposal_balance (α β : ℝ) {m : ℕ} (x y : Path m) :
    gibbs α β m x * mixedProposal x y = gibbs α β m y * mixedProposal y x := by
  refine gibbs_balance_of α β ?_
  unfold mixedProposal
  refine balance_average fun i => ?_
  have h0 : i.val < m := by have := i.isLt; omega
  have h1 : i.val + 1 < m := by have := i.isLt; omega
  dsimp only
  rw [letterAt_of_lt x.val h0, letterAt_of_lt x.val h1, letterAt_of_lt y.val h0,
    letterAt_of_lt y.val h1]
  convert swapTerm_balance α β
    (fun a b => (vertical a ∧ horizontal b) ∨ (horizontal a ∧ vertical b))
    (fun a b h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩))
    ⟨i.val, h0⟩ ⟨i.val + 1, h1⟩ x y using 2 <;> split_ifs <;> rfl

open Classical in
private theorem heatBathTerm_balance (α β : ℝ) {m : ℕ} (C : Word m → Prop)
    (f₁ f₂ : Word m → Word m) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hA : ∀ w, C w → w = f₁ w ∨ w = f₂ w)
    (h11 : ∀ w, f₁ (f₁ w) = f₁ w) (h12 : ∀ w, f₁ (f₂ w) = f₁ w)
    (h21 : ∀ w, f₂ (f₁ w) = f₂ w) (h22 : ∀ w, f₂ (f₂ w) = f₂ w)
    (hC₁ : ∀ w, C (f₁ w)) (hC₂ : ∀ w, C (f₂ w))
    (hE : ∀ w, Real.exp (-wordEnergy α β (f₂ w)) * p = Real.exp (-wordEnergy α β (f₁ w)) * q)
    (x y : Path m) :
    Real.exp (-energy α β x) *
        (if C x.val then (p * wordMass (f₁ x.val) y + q * wordMass (f₂ x.val) y) / (p + q)
          else wordMass x.val y) =
      Real.exp (-energy α β y) *
        (if C y.val then (p * wordMass (f₁ y.val) x + q * wordMass (f₂ y.val) x) / (p + q)
          else wordMass y.val x) := by
  by_cases hxy : x = y
  · subst hxy; rfl
  have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  rw [energy_eq_wordEnergy, energy_eq_wordEnergy]
  by_cases hx : C x.val
  · rw [ite_eq_left hx]
    by_cases h1 : f₁ x.val = y.val
    · have hx2 : x.val = f₂ x.val := (hA _ hx).resolve_left fun h => hne (h.trans h1)
      have hy : C y.val := h1 ▸ hC₁ _
      have hy1 : f₁ y.val = y.val := by rw [← h1, h11]
      have hy2 : f₂ y.val = x.val := by rw [← h1, h21, ← hx2]
      rw [ite_eq_left hy, hy1, hy2, h1, wordMass_self, wordMass_self,
        wordMass_eq_zero (show f₂ x.val ≠ y.val by rw [← hx2]; exact hne),
        wordMass_eq_zero (Ne.symm hne)]
      have := hE x.val
      rw [← hx2, h1] at this
      field_simp
      linarith
    · by_cases h2 : f₂ x.val = y.val
      · have hx1 : x.val = f₁ x.val := (hA _ hx).resolve_right fun h => hne (h.trans h2)
        have hy : C y.val := h2 ▸ hC₂ _
        have hy1 : f₁ y.val = x.val := by rw [← h2, h12, ← hx1]
        have hy2 : f₂ y.val = y.val := by rw [← h2, h22]
        rw [ite_eq_left hy, hy1, hy2, h2, wordMass_self, wordMass_self, wordMass_eq_zero h1,
          wordMass_eq_zero (Ne.symm hne)]
        have := hE x.val
        rw [← hx1, h2] at this
        field_simp
        linarith
      · rw [wordMass_eq_zero h1, wordMass_eq_zero h2]
        split_ifs with hy
        · have g1 : f₁ y.val ≠ x.val := by
            intro h
            have hy2 : y.val = f₂ y.val := (hA _ hy).resolve_left fun h' => hne (h.symm.trans
              h'.symm)
            exact h2 (by rw [← h, h21, ← hy2])
          have g2 : f₂ y.val ≠ x.val := by
            intro h
            have hy1 : y.val = f₁ y.val := (hA _ hy).resolve_right fun h' => hne (h.symm.trans
              h'.symm)
            exact h1 (by rw [← h, h12, ← hy1])
          rw [wordMass_eq_zero g1, wordMass_eq_zero g2]; simp
        · rw [wordMass_eq_zero (Ne.symm hne)]; simp
  · rw [ite_eq_right hx, wordMass_eq_zero hne]
    split_ifs with hy
    · have g1 : f₁ y.val ≠ x.val := fun h => hx (h ▸ hC₁ _)
      have g2 : f₂ y.val ≠ x.val := fun h => hx (h ▸ hC₂ _)
      rw [wordMass_eq_zero g1, wordMass_eq_zero g2]; simp
    · rw [wordMass_eq_zero (Ne.symm hne)]; simp

private theorem sum_update_letterWeight (α β : ℝ) {m : ℕ} (w : Word m) (i : Fin m) (c : Letter) :
    ∑ k, letterWeight α β (Function.update w i c k) =
      ∑ k, letterWeight α β (w k) - letterWeight α β (w i) + letterWeight α β c := by
  have h : ∀ k, letterWeight α β (Function.update w i c k) =
      Function.update (fun k => letterWeight α β (w k)) i (letterWeight α β c) k := fun k => by
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  ring

private theorem wordEnergy_update (α β : ℝ) {m : ℕ} (w : Word m) (i : Fin m) (c : Letter) :
    wordEnergy α β (Function.update w i c) =
      wordEnergy α β w - letterWeight α β (w i) + letterWeight α β c := by
  rw [wordEnergy, wordEnergy, sum_update_letterWeight]; ring

private theorem colourProposal_balance (α β : ℝ) {m : ℕ} (x y : Path m) :
    gibbs α β m x * colourProposal α β x y = gibbs α β m y * colourProposal α β y x := by
  refine gibbs_balance_of α β ?_
  unfold colourProposal
  refine balance_average fun i => ?_
  convert heatBathTerm_balance α β (fun w => horizontal (w i)) (fun w => Function.update w i H)
    (fun w => Function.update w i I) (Real.exp_pos (-α)) (Real.exp_pos (-β))
    (fun w hw => by
      rcases hw with h | h
      · exact Or.inl (by rw [← h, Function.update_eq_self])
      · exact Or.inr (by rw [← h, Function.update_eq_self]))
    (fun w => by simp) (fun w => by simp) (fun w => by simp) (fun w => by simp)
    (fun w => Or.inl (by simp)) (fun w => Or.inr (by simp))
    (fun w => by
      rw [wordEnergy_update, wordEnergy_update, ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [letterWeight, H, I, U]
      norm_num
      ring)
    x y using 2

private theorem replacePair_eq_update {m : ℕ} (w : Word m) {i : ℕ} (h : i + 1 < m) (a b : Letter) :
    replacePair w i a b =
      Function.update (Function.update w ⟨i, by omega⟩ a) ⟨i + 1, h⟩ b := by
  funext k
  simp only [replacePair, Function.update_apply, Fin.ext_iff]
  split_ifs <;> omega

private theorem wordEnergy_replacePair (α β : ℝ) {m : ℕ} (w : Word m) {i : ℕ} (h : i + 1 < m)
    (a b : Letter) :
    wordEnergy α β (replacePair w i a b) = wordEnergy α β w - letterWeight α β (w ⟨i, by omega⟩)
      - letterWeight α β (w ⟨i + 1, h⟩) + letterWeight α β a + letterWeight α β b := by
  rw [replacePair_eq_update w h, wordEnergy_update, wordEnergy_update,
    Function.update_of_ne (by simp [Fin.ext_iff])]
  ring

private theorem replacePair_replacePair {m : ℕ} (w : Word m) (i : ℕ) (a b c d : Letter) :
    replacePair (replacePair w i a b) i c d = replacePair w i c d := by
  funext k
  simp only [replacePair]
  split_ifs <;> rfl

private theorem letterAt_replacePair_left {m : ℕ} (w : Word m) {i : ℕ} (h : i + 1 < m)
    (a b : Letter) : letterAt (replacePair w i a b) i = a := by
  rw [letterAt_of_lt _ (by omega)]; simp [replacePair]

private theorem letterAt_replacePair_right {m : ℕ} (w : Word m) {i : ℕ} (h : i + 1 < m)
    (a b : Letter) : letterAt (replacePair w i a b) (i + 1) = b := by
  rw [letterAt_of_lt _ h]; simp [replacePair]

private theorem replacePair_self {m : ℕ} (w : Word m) {i : ℕ} (h : i + 1 < m) :
    replacePair w i (letterAt w i) (letterAt w (i + 1)) = w := by
  funext k
  simp only [replacePair]
  split_ifs with h1 h2
  · rw [letterAt_of_lt _ (by omega)]; congr 1; ext; simp [h1]
  · rw [letterAt_of_lt _ h]; congr 1; ext; simp [h2]
  · rfl

private theorem pairProposal_balance (α β : ℝ) {m : ℕ} (x y : Path m) :
    gibbs α β m x * pairProposal α x y = gibbs α β m y * pairProposal α y x := by
  refine gibbs_balance_of α β ?_
  unfold pairProposal
  refine balance_average fun i => ?_
  have h1 : i.val + 1 < m := by have := i.isLt; omega
  dsimp only
  convert heatBathTerm_balance α β
    (fun w => (letterAt w i.val = U ∧ letterAt w (i.val + 1) = D) ∨
      (letterAt w i.val = H ∧ letterAt w (i.val + 1) = H))
    (fun w => replacePair w i.val U D) (fun w => replacePair w i.val H H) one_pos
    (Real.exp_pos (-α))
    (fun w hw => by
      rcases hw with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl (by
          conv_lhs => rw [← replacePair_self w h1]
          rw [ha, hb])
      · exact Or.inr (by
          conv_lhs => rw [← replacePair_self w h1]
          rw [ha, hb]))
    (fun w => replacePair_replacePair _ _ _ _ _ _) (fun w => replacePair_replacePair _ _ _ _ _ _)
    (fun w => replacePair_replacePair _ _ _ _ _ _) (fun w => replacePair_replacePair _ _ _ _ _ _)
    (fun w => Or.inl ⟨letterAt_replacePair_left w h1 _ _, letterAt_replacePair_right w h1 _ _⟩)
    (fun w => Or.inr ⟨letterAt_replacePair_left w h1 _ _, letterAt_replacePair_right w h1 _ _⟩)
    (fun w => by
      rw [wordEnergy_replacePair α β w h1, wordEnergy_replacePair α β w h1, ← Real.exp_add,
        mul_one]
      congr 1
      simp only [letterWeight, H, U, D, I]
      norm_num
      ring)
    x y using 2 <;> split_ifs <;> simp_all

/-- **The chain is reversible for the Gibbs law**:
`gibbs α β m x * P(x, y) = gibbs α β m y * P(y, x)` for all paths `x`, `y`. Each move type
satisfies detailed balance on its own: the `UD`/`HH` and `H`/`I` heat-bath moves propose the two
local configurations with weights proportional to their Gibbs weights, and the two kinds of swap
preserve the letter counts, hence the energy, and are proposed symmetrically.

Source: A. Kirkpatrick and K. Patton, "Markov Chain-based Sampling for Exploring RNA Secondary
Structure under the Nearest Neighbor Thermodynamic Model" (2020), Section 3 ("one can check that
M is ergodic and reversible"), https://doi.org/10.48550/arXiv.2004.01089; the proof is given
here. -/
theorem isDetailedBalance_transition (α β : ℝ) (m : ℕ) :
    ProbabilityTheory.IsDetailedBalance (gibbs α β m) (transition α β m) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rfl
  have h1 : transition α β m x y = acceptedMass α β x y := by simp [transition, hxy]
  have h2 : transition α β m y x = acceptedMass α β y x := by simp [transition, Ne.symm hxy]
  rw [h1, h2]
  unfold acceptedMass
  have := pairProposal_balance α β x y
  have := colourProposal_balance α β x y
  have := verticalProposal_balance α β x y
  have := mixedProposal_balance α β x y
  rw [mul_div_assoc', mul_div_assoc']
  congr 1
  simp only [mul_add]
  linarith

/-- **The Gibbs law is stationary for the chain**, a consequence of reversibility.

Source: A. Kirkpatrick and K. Patton, "Markov Chain-based Sampling for Exploring RNA Secondary
Structure under the Nearest Neighbor Thermodynamic Model" (2020), Section 3 ("one can check that
M is ergodic and reversible"), https://doi.org/10.48550/arXiv.2004.01089; the proof is given
here. -/
theorem gibbs_stationary (α β : ℝ) (m : ℕ) (y : Path m) :
    ∑ x, gibbs α β m x * transition α β m x y = gibbs α β m y := by
  calc ∑ x, gibbs α β m x * transition α β m x y
      = ∑ x, gibbs α β m y * transition α β m y x :=
        Finset.sum_congr rfl fun x _ => isDetailedBalance_transition α β m x y
    _ = gibbs α β m y := by rw [← Finset.mul_sum, sum_transition, mul_one]

/-! ### Irreducibility -/

private theorem prefixCount_eq_sum_int {m : ℕ} (w : Word m) (a : Letter) (n : ℕ) :
    (prefixCount w a n : ℤ) = ∑ k : Fin m, if k.val < n ∧ w k = a then (1 : ℤ) else 0 := by
  classical
  unfold prefixCount
  rw [Finset.card_filter]
  push_cast
  rfl

private theorem prefixCount_update {m : ℕ} (w : Word m) (k : Fin m) (c a : Letter) (n : ℕ) :
    (prefixCount (Function.update w k c) a n : ℤ) = prefixCount w a n +
      (if k.val < n then ((if c = a then 1 else 0) - (if w k = a then 1 else 0)) else 0) := by
  rw [prefixCount_eq_sum_int, prefixCount_eq_sum_int,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have h : ∑ k' ∈ univ.erase k, (if k'.val < n ∧ Function.update w k c k' = a then (1 : ℤ) else 0)
      = ∑ k' ∈ univ.erase k, (if k'.val < n ∧ w k' = a then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun k' hk' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk')]
  rw [h, Function.update_self]
  by_cases hk : k.val < n <;> by_cases hc : c = a <;> by_cases hw : w k = a <;>
    simp [hk, hc, hw]
  ring

private theorem prefixCount_succ {m : ℕ} (w : Word m) (a : Letter) {n : ℕ} (hn : n < m) :
    (prefixCount w a (n + 1) : ℤ) = prefixCount w a n + (if w ⟨n, hn⟩ = a then 1 else 0) := by
  rw [prefixCount_eq_sum_int, prefixCount_eq_sum_int,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n, hn⟩ : Fin m)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n, hn⟩ : Fin m))]
  have h : ∑ k' ∈ univ.erase (⟨n, hn⟩ : Fin m),
        (if k'.val < n + 1 ∧ w k' = a then (1 : ℤ) else 0) =
      ∑ k' ∈ univ.erase (⟨n, hn⟩ : Fin m), (if k'.val < n ∧ w k' = a then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun k' hk' => by
      have : k'.val ≠ n := fun h => Finset.ne_of_mem_erase hk' (Fin.ext h)
      have e : k'.val < n + 1 ↔ k'.val < n := by omega
      simp only [e]
  rw [h]
  by_cases hw : w ⟨n, hn⟩ = a <;> simp [hw]
  ring

private theorem prefixCount_zero {m : ℕ} (w : Word m) (a : Letter) : prefixCount w a 0 = 0 := by
  simp [prefixCount]

/-- The all-`H` path. -/
private def allH (m : ℕ) : Path m := default

private theorem isPath_iff {m : ℕ} (w : Word m) :
    IsPath w ↔ (prefixCount w U m : ℤ) = prefixCount w D m ∧
      ∀ k ≤ m, (prefixCount w D k : ℤ) ≤ prefixCount w U k := by
  unfold IsPath
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, fun k hk => by exact_mod_cast h2 k hk⟩
  · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, fun k hk => by exact_mod_cast h2 k hk⟩

private theorem isPath_update_horizontal {m : ℕ} {w : Word m} (hw : IsPath w) (k : Fin m)
    (hk : horizontal (w k)) {c : Letter} (hc : horizontal c) :
    IsPath (Function.update w k c) := by
  have hU : ∀ n, (prefixCount (Function.update w k c) U n : ℤ) = prefixCount w U n := fun n => by
    rw [prefixCount_update]
    rcases hk with hk | hk <;> rcases hc with hc | hc <;> simp [hk, hc, U, H, I]
  have hD : ∀ n, (prefixCount (Function.update w k c) D n : ℤ) = prefixCount w D n := fun n => by
    rw [prefixCount_update]
    rcases hk with hk | hk <;> rcases hc with hc | hc <;> simp [hk, hc, D, H, I]
  rw [isPath_iff] at hw ⊢
  exact ⟨by rw [hU, hD]; exact hw.1, fun n hn => by rw [hU, hD]; exact hw.2 n hn⟩

private theorem isPath_pair {m : ℕ} {w : Word m} (hw : IsPath w) {p : ℕ} (hq : p + 1 < m)
    (hp : w ⟨p, by omega⟩ = U) (hd : w ⟨p + 1, hq⟩ = D) :
    IsPath (Function.update (Function.update w ⟨p, by omega⟩ H) ⟨p + 1, hq⟩ H) := by
  have hpq : (⟨p + 1, hq⟩ : Fin m) ≠ ⟨p, by omega⟩ := by simp [Fin.ext_iff]
  have hU : ∀ n, (prefixCount (Function.update (Function.update w ⟨p, by omega⟩ H)
      ⟨p + 1, hq⟩ H) U n : ℤ) = prefixCount w U n - (if p < n then 1 else 0) := fun n => by
    rw [prefixCount_update, prefixCount_update, Function.update_of_ne hpq, hp, hd]
    simp [U, H, D]
    split_ifs <;> ring
  have hD : ∀ n, (prefixCount (Function.update (Function.update w ⟨p, by omega⟩ H)
      ⟨p + 1, hq⟩ H) D n : ℤ) = prefixCount w D n - (if p + 1 < n then 1 else 0) := fun n => by
    rw [prefixCount_update, prefixCount_update, Function.update_of_ne hpq, hp, hd]
    simp [U, H, D]
    split_ifs <;> ring
  rw [isPath_iff] at hw ⊢
  refine ⟨by rw [hU, hD, ite_eq_left (show p < m by omega), ite_eq_left hq]; linarith [hw.1],
    fun n hn => ?_⟩
  rw [hU, hD]
  rcases lt_trichotomy n (p + 1) with h | h | h
  · rw [ite_eq_right (show ¬ p < n by omega), ite_eq_right (show ¬ p + 1 < n by omega)]
    simpa using hw.2 n hn
  · subst h
    rw [ite_eq_left (show p < p + 1 by omega), ite_eq_right (show ¬ p + 1 < p + 1 by omega)]
    have h1 := prefixCount_succ w U (show p < m by omega)
    have h2 := prefixCount_succ w D (show p < m by omega)
    rw [hp] at h1 h2
    have h3 := hw.2 p (by omega)
    have hUD : U ≠ D := by decide
    rw [ite_eq_left rfl] at h1
    rw [ite_eq_right hUD] at h2
    linarith
  · rw [ite_eq_left (show p < n by omega), ite_eq_left (show p + 1 < n by omega)]
    linarith [hw.2 n hn]

private theorem isPath_shiftDown {m : ℕ} {w : Word m} (hw : IsPath w) {p : ℕ} (hq : p + 1 < m)
    (hp : w ⟨p, by omega⟩ = H) (hd : w ⟨p + 1, hq⟩ = D)
    (hroom : (prefixCount w D (p + 1) : ℤ) + 1 ≤ prefixCount w U (p + 1)) :
    IsPath (Function.update (Function.update w ⟨p, by omega⟩ D) ⟨p + 1, hq⟩ H) := by
  have hpq : (⟨p + 1, hq⟩ : Fin m) ≠ ⟨p, by omega⟩ := by simp [Fin.ext_iff]
  have hU : ∀ n, (prefixCount (Function.update (Function.update w ⟨p, by omega⟩ D)
      ⟨p + 1, hq⟩ H) U n : ℤ) = prefixCount w U n := fun n => by
    rw [prefixCount_update, prefixCount_update, Function.update_of_ne hpq, hp, hd]
    simp [U, H, D]
  have hD : ∀ n, (prefixCount (Function.update (Function.update w ⟨p, by omega⟩ D)
      ⟨p + 1, hq⟩ H) D n : ℤ) = prefixCount w D n + (if p < n then 1 else 0) -
        (if p + 1 < n then 1 else 0) := fun n => by
    rw [prefixCount_update, prefixCount_update, Function.update_of_ne hpq, hp, hd]
    simp [H, D]
    split_ifs <;> ring
  rw [isPath_iff] at hw ⊢
  refine ⟨by rw [hU, hD, ite_eq_left (show p < m by omega), ite_eq_left hq]; linarith [hw.1],
    fun n hn => ?_⟩
  rw [hU, hD]
  rcases lt_trichotomy n (p + 1) with h | h | h
  · rw [ite_eq_right (show ¬ p < n by omega), ite_eq_right (show ¬ p + 1 < n by omega)]
    simpa using hw.2 n hn
  · subst h
    rw [ite_eq_left (show p < p + 1 by omega), ite_eq_right (show ¬ p + 1 < p + 1 by omega)]
    linarith
  · rw [ite_eq_left (show p < n by omega), ite_eq_left (show p + 1 < n by omega)]
    linarith [hw.2 n hn]

private theorem average_pos {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) (k : Fin n)
    (hk : 0 < f k) : 0 < average n f := by
  unfold average
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos k
  exact div_pos (lt_of_lt_of_le hk
    (Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ k))) hn

private theorem transition_pos_of_acceptedMass {α β : ℝ} {m : ℕ} {x y : Path m} (hxy : x ≠ y)
    (h : 0 < acceptedMass α β x y) : 0 < transition α β m x y := by
  have : transition α β m x y = acceptedMass α β x y := by simp [transition, hxy]
  rw [this]; exact h

private theorem colour_move_pos (α β : ℝ) {m : ℕ} (x y : Path m) (k : Fin m) (hk : x.val k = I)
    (hy : y.val = Function.update x.val k H) (hxy : x ≠ y) : 0 < transition α β m x y := by
  refine transition_pos_of_acceptedMass hxy ?_
  have hc : 0 < colourProposal α β x y := by
    unfold colourProposal
    refine average_pos (fun i => ?_) k ?_
    · split_ifs
      · exact heatBath_nonneg (Real.exp_pos (-α)) (Real.exp_pos (-β)) _ _ y
      · exact wordMass_nonneg _ _
    · rw [ite_eq_left (show horizontal (x.val k) from Or.inr hk), ← hy, wordMass_self]
      have := Real.exp_pos (-α); have := Real.exp_pos (-β)
      exact div_pos (by nlinarith [wordMass_nonneg (Function.update x.val k I) y]) (by linarith)
  unfold acceptedMass
  have := pairProposal_nonneg α x y
  have := verticalProposal_nonneg x y
  have := mixedProposal_nonneg x y
  positivity

private theorem pair_move_pos (α β : ℝ) {m : ℕ} (x y : Path m) {p : ℕ} (hq : p + 1 < m)
    (hp : x.val ⟨p, by omega⟩ = U) (hd : x.val ⟨p + 1, hq⟩ = D)
    (hy : y.val = Function.update (Function.update x.val ⟨p, by omega⟩ H) ⟨p + 1, hq⟩ H)
    (hxy : x ≠ y) : 0 < transition α β m x y := by
  refine transition_pos_of_acceptedMass hxy ?_
  have hc : 0 < pairProposal α x y := by
    unfold pairProposal
    refine average_pos (fun i => ?_) ⟨p, by omega⟩ ?_
    · dsimp only
      split_ifs
      · simpa using heatBath_nonneg one_pos (Real.exp_pos (-α)) (replacePair x.val i.val U D)
          (replacePair x.val i.val H H) y
      · exact wordMass_nonneg _ _
    · dsimp only
      rw [letterAt_of_lt _ (show p < m by omega), letterAt_of_lt _ hq, hp, hd,
        ite_eq_left (Or.inl ⟨rfl, rfl⟩), ← replacePair_eq_update x.val hq H H] at *
      rw [← hy, wordMass_self]
      have := Real.exp_pos (-α)
      exact div_pos (by nlinarith [wordMass_nonneg (replacePair x.val p U D) y]) (by linarith)
  unfold acceptedMass
  have := colourProposal_nonneg α β x y
  have := verticalProposal_nonneg x y
  have := mixedProposal_nonneg x y
  positivity

private theorem swap_adjacent_eq_update {m : ℕ} (w : Word m) {p : ℕ} (hq : p + 1 < m) :
    swap w p (p + 1) = Function.update (Function.update w ⟨p, by omega⟩ (w ⟨p + 1, hq⟩))
      ⟨p + 1, hq⟩ (w ⟨p, by omega⟩) := by
  have h := swap_eq_comp w ⟨p, by omega⟩ ⟨p + 1, hq⟩
  refine h.trans ?_
  funext k
  simp only [Function.comp_apply, Equiv.swap_apply_def, Function.update_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

private theorem shift_move_pos (α β : ℝ) {m : ℕ} (x y : Path m) {p : ℕ} (hq : p + 1 < m)
    (hp : x.val ⟨p, by omega⟩ = H) (hd : x.val ⟨p + 1, hq⟩ = D)
    (hy : y.val = Function.update (Function.update x.val ⟨p, by omega⟩ D) ⟨p + 1, hq⟩ H)
    (hxy : x ≠ y) : 0 < transition α β m x y := by
  refine transition_pos_of_acceptedMass hxy ?_
  have hc : 0 < mixedProposal x y := by
    unfold mixedProposal
    refine average_pos (fun i => ?_) ⟨p, by omega⟩ ?_
    · dsimp only
      split_ifs <;> exact wordMass_nonneg _ _
    · dsimp only
      have hs : swap x.val p (p + 1) = y.val := by
        rw [swap_adjacent_eq_update x.val hq, hp, hd, hy]
      rw [letterAt_of_lt _ (show p < m by omega), letterAt_of_lt _ hq, hp, hd,
        ite_eq_left (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩), hs, wordMass_self]
      exact one_pos
  unfold acceptedMass
  have := colourProposal_nonneg α β x y
  have := verticalProposal_nonneg x y
  have := pairProposal_nonneg α x y
  positivity

/-- A potential that every move towards the all-`H` path decreases: `1` for each `I` and each
`U`, and the position of each `D`. -/
private def potential {m : ℕ} (w : Word m) : ℕ :=
  ∑ k : Fin m, if w k = I then 1 else if w k = U then 1 else if w k = D then k.val else 0

private theorem potential_update {m : ℕ} (w : Word m) (k : Fin m) (c : Letter) :
    (potential (Function.update w k c) : ℤ) = potential w -
      (if w k = I then 1 else if w k = U then 1 else if w k = D then k.val else 0 : ℕ) +
      (if c = I then 1 else if c = U then 1 else if c = D then k.val else 0 : ℕ) := by
  unfold potential
  push_cast
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have h : ∑ k' ∈ univ.erase k, ((if Function.update w k c k' = I then 1 else
        if Function.update w k c k' = U then 1 else
          if Function.update w k c k' = D then (k'.val : ℤ) else 0)) =
      ∑ k' ∈ univ.erase k, ((if w k' = I then 1 else if w k' = U then 1 else
          if w k' = D then (k'.val : ℤ) else 0)) :=
    Finset.sum_congr rfl fun k' hk' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk')]
  rw [h, Function.update_self]
  ring

private theorem exists_first_D {m : ℕ} (w : Word m) (h : ∃ k, w k = D) :
    ∃ j, ∃ hj : j < m, w ⟨j, hj⟩ = D ∧ ∀ j' < j, ∀ h' : j' < m, w ⟨j', h'⟩ ≠ D := by
  classical
  have hex : ∃ j, ∃ hj : j < m, w ⟨j, hj⟩ = D := by
    obtain ⟨k, hk⟩ := h; exact ⟨k.val, k.isLt, hk⟩
  obtain ⟨hjm, hxj⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, hjm, hxj, fun j' hj' h' hD => Nat.find_min hex hj' ⟨h', hD⟩⟩

private theorem prefixCount_eq_zero_of {m : ℕ} (w : Word m) (a : Letter) (n : ℕ)
    (h : ∀ k : Fin m, k.val < n → w k ≠ a) : prefixCount w a n = 0 := by
  unfold prefixCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun k _ hk => h k hk.1 hk.2

private theorem reach_allH (α β : ℝ) (m : ℕ) (x : Path m) :
    Relation.ReflTransGen (fun a b : Path m => 0 < transition α β m a b) x (allH m) := by
  suffices H : ∀ n, ∀ x : Path m, potential x.val = n →
      Relation.ReflTransGen (fun a b : Path m => 0 < transition α β m a b) x (allH m) from
    H _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx
  have hpath := (isPath_iff x.val).mp x.prop
  by_cases hI : ∃ k, x.val k = I
  · obtain ⟨k, hk⟩ := hI
    let y : Path m := ⟨Function.update x.val k H,
      isPath_update_horizontal x.prop k (Or.inr hk) (Or.inl rfl)⟩
    have hxy : x ≠ y := fun h => by
      have := congrArg (fun z : Path m => z.val k) h
      simp [y, hk, I, H] at this
    refine Relation.ReflTransGen.head (colour_move_pos α β x y k hk rfl hxy) (ih _ ?_ y rfl)
    have := potential_update x.val k H
    rw [hk] at this
    have : (potential y.val : ℤ) < n := by
      rw [← hx]; simp only [y] at this ⊢; rw [this]; simp [I, H, U, D]
    exact_mod_cast this
  push Not at hI
  by_cases hD : ∃ k, x.val k = D
  · obtain ⟨j, hjm, hxj, hmin⟩ := exists_first_D x.val hD
    rcases j with _ | p
    · exfalso
      have h1 := hpath.2 1 (by omega)
      have e1 := prefixCount_succ x.val D hjm
      have e2 := prefixCount_succ x.val U hjm
      rw [prefixCount_zero] at e1 e2
      rw [hxj] at e1 e2
      have hUD : D ≠ U := by decide
      simp only [zero_add, ite_eq_right hUD] at e1 e2
      push_cast at e1 e2
      linarith
    · have hq : p + 1 < m := hjm
      have hpm : p < m := by omega
      have hnD : x.val ⟨p, hpm⟩ ≠ D := hmin p (by omega) hpm
      have hnI : x.val ⟨p, hpm⟩ ≠ I := hI _
      have hcases : x.val ⟨p, hpm⟩ = U ∨ x.val ⟨p, hpm⟩ = H := by
        revert hnD hnI
        generalize x.val ⟨p, hpm⟩ = a
        fin_cases a <;> simp [U, H, I, D]
      rcases hcases with hU | hH
      · let y : Path m := ⟨Function.update (Function.update x.val ⟨p, hpm⟩ H) ⟨p + 1, hq⟩ H,
          isPath_pair x.prop hq hU hxj⟩
        have hxy : x ≠ y := fun h => by
          have := congrArg (fun z : Path m => z.val ⟨p, hpm⟩) h
          simp [y, hU, Fin.ext_iff, U, H] at this
        refine Relation.ReflTransGen.head (pair_move_pos α β x y hq hU hxj rfl hxy)
          (ih _ ?_ y rfl)
        have h1 := potential_update (Function.update x.val ⟨p, hpm⟩ H) ⟨p + 1, hq⟩ H
        have h2 := potential_update x.val ⟨p, hpm⟩ H
        rw [Function.update_of_ne (by simp [Fin.ext_iff]), hxj] at h1
        rw [hU] at h2
        have : (potential y.val : ℤ) < n := by
          rw [← hx]; simp only [y]; rw [h1, h2]; simp [I, H, U, D]; omega
        exact_mod_cast this
      · have hD0 : prefixCount x.val D (p + 1) = 0 :=
          prefixCount_eq_zero_of x.val D (p + 1) fun k hk => hmin k.val hk k.isLt
        have hroom : (prefixCount x.val D (p + 1) : ℤ) + 1 ≤ prefixCount x.val U (p + 1) := by
          have h1 := hpath.2 (p + 2) (by omega)
          have e1 := prefixCount_succ x.val D hq
          have e2 := prefixCount_succ x.val U hq
          have hUD : D ≠ U := by decide
          rw [hxj, ite_eq_left rfl] at e1
          rw [hxj, ite_eq_right hUD] at e2
          rw [hD0] at e1 ⊢
          push_cast at e1 ⊢
          linarith
        let y : Path m := ⟨Function.update (Function.update x.val ⟨p, hpm⟩ D) ⟨p + 1, hq⟩ H,
          isPath_shiftDown x.prop hq hH hxj hroom⟩
        have hxy : x ≠ y := fun h => by
          have := congrArg (fun z : Path m => z.val ⟨p, hpm⟩) h
          simp [y, hH, Fin.ext_iff, D, H] at this
        refine Relation.ReflTransGen.head (shift_move_pos α β x y hq hH hxj rfl hxy)
          (ih _ ?_ y rfl)
        have h1 := potential_update (Function.update x.val ⟨p, hpm⟩ D) ⟨p + 1, hq⟩ H
        have h2 := potential_update x.val ⟨p, hpm⟩ D
        rw [Function.update_of_ne (by simp [Fin.ext_iff]), hxj] at h1
        rw [hH] at h2
        have : (potential y.val : ℤ) < n := by
          rw [← hx]; simp only [y]; rw [h1, h2]; simp [I, H, U, D]; linarith
        exact_mod_cast this
  · push Not at hD
    have hD0 : prefixCount x.val D m = 0 := prefixCount_eq_zero_of x.val D m fun k _ => hD k
    have hU0 : prefixCount x.val U m = 0 := by have := hpath.1; omega
    have hnU : ∀ k, x.val k ≠ U := fun k hk => by
      have : 0 < prefixCount x.val U m := Finset.card_pos.mpr ⟨k, by simp [hk]⟩
      omega
    have hx' : x = allH m := by
      apply Subtype.ext
      funext k
      have h1 := hI k; have h2 := hD k; have h3 := hnU k
      change x.val k = H
      revert h1 h2 h3
      generalize x.val k = a
      fin_cases a <;> simp [U, H, I, D]
    rw [hx']

private theorem transition_pos_symm (α β : ℝ) (m : ℕ) {x y : Path m}
    (h : 0 < transition α β m x y) : 0 < transition α β m y x := by
  have hb := isDetailedBalance_transition α β m x y
  have hx := gibbs_pos α β m x
  have hy := gibbs_pos α β m y
  have : 0 < gibbs α β m y * transition α β m y x := by rw [← hb]; positivity
  exact pos_of_mul_pos_right this hy.le

private theorem pow_pos_of_reflTransGen (α β : ℝ) (m : ℕ) {x y : Path m}
    (h : Relation.ReflTransGen (fun a b : Path m => 0 < transition α β m a b) x y) :
    ∃ t : ℕ, 0 < (transition α β m ^ t) x y := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ hbc ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 1, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    refine lt_of_lt_of_le (mul_pos ht hbc) (Finset.single_le_sum (f := fun w =>
      (transition α β m ^ t) x w * transition α β m w _) (fun w _ => ?_) (Finset.mem_univ _))
    have hnn : ∀ s : ℕ, ∀ a b : Path m, 0 ≤ (transition α β m ^ s) a b := by
      intro s
      induction s with
      | zero => intro a b; by_cases hab : a = b <;> simp [hab]
      | succ s ihs =>
        intro a b
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun c _ => mul_nonneg (ihs a c) (transition_nonneg α β m c b)
    exact mul_nonneg (hnn t x w) (transition_nonneg α β m w _)

/-- **The chain is irreducible**: every path reaches every other with positive probability.
Recolouring each `I` to `H`, moving the first `D` left past the `H`s before it, and replacing an
adjacent `UD` by `HH` reach the all-`H` path; the moves have positive probability in both
directions.

Source: A. Kirkpatrick and K. Patton, "Markov Chain-based Sampling for Exploring RNA Secondary
Structure under the Nearest Neighbor Thermodynamic Model" (2020), Section 3 ("one can check that
M is ergodic and reversible"), https://doi.org/10.48550/arXiv.2004.01089; the proof is given
here. -/
theorem exists_transition_pow_pos (α β : ℝ) (m : ℕ) (x y : Path m) :
    ∃ t : ℕ, 0 < (transition α β m ^ t) x y := by
  have hsymm : ∀ {a b : Path m},
      Relation.ReflTransGen (fun a b : Path m => 0 < transition α β m a b) a b →
        Relation.ReflTransGen (fun a b : Path m => 0 < transition α β m a b) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (transition_pos_symm α β m hbc) ih
  exact pow_pos_of_reflTransGen α β m ((reach_allH α β m x).trans (hsymm (reach_allH α β m y)))

/-! ### The elementary properties together -/

/-- **Elementary properties of the RNA two-Motzkin Gibbs sampler**, in the form of the first two
parts of `relaxationTime_isBigO`: for every length `m` there are at most `4 ^ m` paths, each with
Gibbs mass at least `exp (-2 (|α| + |β|) m) / |Ω|`, and the transition matrix is nonnegative,
stochastic, lazy, irreducible and reversible, hence stationary, for the Gibbs law.

Source: A. Kirkpatrick and K. Patton, "Markov Chain-based Sampling for Exploring RNA Secondary
Structure under the Nearest Neighbor Thermodynamic Model" (2020), Sections 2–3,
https://doi.org/10.48550/arXiv.2004.01089. Section 3 says that the chain is ergodic (hence
irreducible) and reversible, with stationary distribution proportional to `exp (-E(x))`. Derived
here: the count, the lower bound on the masses, and that the matrix is nonnegative, stochastic and
lazy. All proofs are given here. -/
theorem elementary_properties (α β : ℝ) :
    (∀ m : ℕ, Fintype.card (Path m) ≤ 4 ^ m ∧
      ∀ x : Path m, Real.exp (-(2 * (|α| + |β|)) * m) /
        Fintype.card (Path m) ≤ gibbs α β m x) ∧
    (∀ m : ℕ, (∀ x y, 0 ≤ transition α β m x y) ∧
      (∀ x, ∑ y, transition α β m x y = 1) ∧
      (∀ x, (1 / 2 : ℝ) ≤ transition α β m x x) ∧
      (∀ x y : Path m, ∃ t : ℕ, 0 < (transition α β m ^ t) x y) ∧
      ProbabilityTheory.IsDetailedBalance (gibbs α β m) (transition α β m) ∧
      (∀ y, ∑ x, gibbs α β m x * transition α β m x y = gibbs α β m y)) :=
  ⟨fun m => ⟨card_path_le m, le_gibbs α β m⟩, fun m =>
    ⟨transition_nonneg α β m, sum_transition α β m, half_le_transition_self α β m,
      exists_transition_pow_pos α β m, isDetailedBalance_transition α β m,
      gibbs_stationary α β m⟩⟩

end WantedExt.Biology.RnaGibbsRelaxationWanted
