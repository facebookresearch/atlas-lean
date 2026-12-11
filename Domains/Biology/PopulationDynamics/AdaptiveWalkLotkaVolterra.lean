/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Competition with mutation on the binary cube

The coordinates are population masses, not frequencies. Time is continuous birth–death time;
`μ` is a probability per birth, not a population-scaled rate. We use the ordinary Hamming
distance on `Fin n → Bool`. Equilibrium vectors on a subset are extended by zero.

The coefficients in the initial-size bounds below are literally nonnegative: a lower coefficient
of zero gives no lower estimate on a *positive* microscopic population. The exponents are
therefore supplied explicitly whenever the invasion clock is computed.
-/

@[expose] public section

namespace Domains.Biology.PopulationDynamics.AdaptiveWalkLotkaVolterra

open scoped BigOperators

/-- The binary cube of dimension `n`, including the one-point cube for `n = 0`.

Sources: Kraut and Bovier, *From adaptive dynamics to adaptive walks*, arXiv:1810.13188v2, §2.1. -/
abbrev Genotype (n : ℕ) := Fin n → Bool

/-- Parameters on the `n`-cube under (A): nonnegative birth, death and competition rates,
with a nonnegative mutant law of row sum one, positive exactly at Hamming distance one.
The first argument of competition denotes the affected type; the first argument of the mutant
law denotes the parent. No such law exists on the zero-dimensional cube.

Sources: Kraut and Bovier, arXiv:1810.13188v2, Definitions 2.1–2.2 and assumption (A). -/
structure Model (n : ℕ) where
  /-- Birth rate per individual.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  birth : Genotype n → ℝ
  /-- Natural death rate per individual.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  death : Genotype n → ℝ
  /-- Competitive pressure on the first type from the second.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  competition : Genotype n → Genotype n → ℝ
  /-- Probability of the offspring type conditional on mutation.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  mutation : Genotype n → Genotype n → ℝ
  /-- Birth rates are nonnegative.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  birth_nonneg : ∀ x, 0 ≤ birth x
  /-- Death rates are nonnegative.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  death_nonneg : ∀ x, 0 ≤ death x
  /-- Competition is nonnegative.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  competition_nonneg : ∀ x y, 0 ≤ competition x y
  /-- The law of a mutant has nonnegative masses.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  mutation_nonneg : ∀ x y, 0 ≤ mutation x y
  /-- The law of a mutant has total mass one for each parent.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  mutation_sum : ∀ x, ∑ y, mutation x y = 1
  /-- Each and only each neighbor has positive mutant probability.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, assumption (A). -/
  mutation_pos_iff : ∀ x y, 0 < mutation x y ↔ hammingDist x y = 1

variable {n : ℕ}

/-- `b(x) − d(x) − ∑_{y∈S} α(x,y)v(y)` for a model under (A), resident set `S`, real density
vector `v` and focal type `x`. At the unique positive resident equilibrium this is invasion fitness.

Sources: Kraut and Bovier, arXiv:1810.13188v2, equations (2.2)–(2.4) and Definition 2.6. -/
noncomputable def Model.fitness (M : Model n) (S : Finset (Genotype n)) (v : Genotype n → ℝ)
    (x : Genotype n) : ℝ :=
  M.birth x - M.death x - ∑ y ∈ S, M.competition x y * v y

/-- For a model under (A), real `μ` and vector `v`, the mutation–competition field at `x` is its
net per-capita growth times `v(x)`, plus `μ ∑_y b(y)v(y)m(y,x) − μ b(x)v(x)`. Non-neighbors
contribute zero by (A); the biological domain is `0 ≤ μ ≤ 1` and nonnegative masses.

Sources: Kraut and Bovier, arXiv:1810.13188v2, equations (2.1)–(2.2). -/
noncomputable def Model.field (M : Model n) (μ : ℝ) (v : Genotype n → ℝ) (x : Genotype n) : ℝ :=
  M.fitness Finset.univ v x * v x + μ * (∑ y, (M.birth y * v y) * M.mutation y x) -
    μ * (M.birth x * v x)

/-- For a model under (A), a trajectory solves the system at mutation probability `μ` if
`0 ≤ μ ≤ 1`, masses are nonnegative at all `t ≥ 0`, and each coordinate has derivative `field`
within the nonnegative half-line (in particular, a right derivative at zero).

Sources: Kraut and Bovier, arXiv:1810.13188v2, §2.1, equation (2.2). -/
def Model.IsSolution (M : Model n) (μ : ℝ) (ξ : ℝ → Genotype n → ℝ) : Prop :=
  μ ∈ Set.Icc 0 1 ∧ ∀ t ∈ Set.Ici (0 : ℝ), ∀ x, 0 ≤ ξ t x ∧
    HasDerivWithinAt (fun u => ξ u x) (M.field μ (ξ t) x) (Set.Ici 0) t

/-- At zero mutation the field of any model under (A) at any real vector `v` and type `x` is
its per-capita growth against the full vector times `v(x)`.

Sources: Kraut and Bovier, arXiv:1810.13188v2, equation (2.3). -/
@[simp] theorem Model.field_zero (M : Model n) (v : Genotype n → ℝ) (x : Genotype n) :
    M.field 0 v x = M.fitness Finset.univ v x * v x := by
  simp [Model.field]

/-- For a model under (A), summing its field over the cube cancels all mutation terms for every
real `μ` and `v`: the sum is the total mutation-free growth. Only row normalization is used.

Sources: Derived here by summing Kraut and Bovier, arXiv:1810.13188v2, equation (2.2). -/
theorem Model.sum_field (M : Model n) (μ : ℝ) (v : Genotype n → ℝ) :
    ∑ x, M.field μ v x = ∑ x, M.fitness Finset.univ v x * v x := by
  have flux : (∑ x, ∑ y, (M.birth y * v y) * M.mutation y x) = ∑ y, M.birth y * v y := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, M.mutation_sum, mul_one]
  simp only [Model.field, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    flux, add_sub_cancel_right]

/-- For a model under (A) and a set `S`, the vector `v` is an element of `LVE⁺(S)` extended by
zero: it vanishes off `S`, and on `S` it is positive and the mutation-free field restricted to `S`
vanishes. This predicate does not assume uniqueness.

Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.3, equation (2.4). -/
def Model.IsResidentEquilibrium (M : Model n) (S : Finset (Genotype n)) (v : Genotype n → ℝ) :
    Prop :=
  (∀ x ∉ S, v x = 0) ∧ ∀ x ∈ S, 0 < v x ∧ M.fitness S v x * v x = 0

/-- In a model under (A), if `v` is a positive equilibrium on `S` extended by zero and `x ∈ S`,
then the invasion fitness of `x` at `v` is zero. The identity holds without uniqueness of `v`.

Sources: Kraut and Bovier, arXiv:1810.13188v2, observation following Definition 2.6. -/
theorem Model.IsResidentEquilibrium.fitness_eq_zero {M : Model n} {S : Finset (Genotype n)}
    {v : Genotype n → ℝ} (hv : M.IsResidentEquilibrium S v) {x : Genotype n} (hx : x ∈ S) :
    M.fitness S v x = 0 :=
  (mul_eq_zero.mp (hv.2 x hx).2).resolve_right (ne_of_gt (hv.2 x hx).1)

/-- Condition (B) on `S` for a model under (A): positive weights on `S` symmetrize the
competition matrix there and make its weighted quadratic form strictly positive for every
nonzero vector supported on `S`. Weight values outside `S` are immaterial.

Sources: Kraut and Bovier, arXiv:1810.13188v2, equations (2.5)–(2.6). -/
def Model.WeightedPositive (M : Model n) (S : Finset (Genotype n)) : Prop :=
  ∃ θ : Genotype n → ℝ, (∀ x ∈ S, 0 < θ x) ∧
    (∀ x ∈ S, ∀ y ∈ S, θ x * M.competition x y = θ y * M.competition y x) ∧
    ∀ u : Genotype n → ℝ, (∀ x ∉ S, u x = 0) → u ≠ 0 →
      0 < ∑ x ∈ S, ∑ y ∈ S, θ x * M.competition x y * u x * u y

/-- Initial-size condition for a model under (A), with explicit exponent witness `e` and unique
positive resident equilibrium `v` on `S`. For `η,c̄ > 0` and some `0 < μ₀ ≤ 1`, nonnegative
coefficients `c ≤ C` bound every mass between `c μ^e` and `C μ^e` on `(0,μ₀]`, with `e ≥ 0`.
Residents have `e = 0` and both coefficients within `η c̄ / √|S|` of `v`; outsiders have `e > 0`
or `e = 0`, `C ≤ η/3` and negative fitness. Identically absent types have exponent greater by
more than `n` than that of every type positive somewhere on that interval. The zero lower
coefficient allowed in (2.14) is not made strictly positive for a nonzero family.

Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.7, equations (2.14)–(2.17). -/
def Model.InitialCondition (M : Model n) (S : Finset (Genotype n)) (v e : Genotype n → ℝ)
    (η cbar : ℝ) (initial : ℝ → Genotype n → ℝ) : Prop :=
  0 < η ∧ 0 < cbar ∧ M.IsResidentEquilibrium S v ∧
    (∀ w, M.IsResidentEquilibrium S w → w = v) ∧
    ∃ μ₀ : ℝ, μ₀ ∈ Set.Ioc 0 1 ∧ ∃ c C : Genotype n → ℝ, ∀ y,
      (0 ≤ c y ∧ c y ≤ C y ∧ 0 ≤ e y) ∧
      (∀ μ ∈ Set.Ioc 0 μ₀, initial μ y ∈ Set.Icc (c y * μ ^ e y) (C y * μ ^ e y)) ∧
      (y ∈ S → e y = 0 ∧ v y - η * cbar / Real.sqrt S.card ≤ c y ∧
        C y ≤ v y + η * cbar / Real.sqrt S.card) ∧
      (y ∉ S → 0 < e y ∨ (e y = 0 ∧ C y ≤ η / 3 ∧ M.fitness S v y < 0)) ∧
      ((∀ μ ∈ Set.Ioc 0 μ₀, initial μ y = 0) →
        ∀ z, (∃ μ ∈ Set.Ioc 0 μ₀, 0 < initial μ z) → e z + n < e y)

/-- For any real exponent vector `e` on the `n`-cube and destination `y`, the initial effective
exponent is the minimum of `e(z) + d(z,y)` over the whole (nonempty) cube, with Hamming distance.

Sources: Kraut and Bovier, arXiv:1810.13188v2, equation (2.18). -/
noncomputable def initialExponent (e : Genotype n → ℝ) (y : Genotype n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun z => e z + hammingDist z y

/-- With resident set `S`, vector `v`, effective exponents `ρ` and a model under (A), `y` is a
first invader at finite waiting time `wait` if it has positive fitness, its ratio `ρ(y)/f(y)`
equals `wait`, and no positive-fitness type has a smaller ratio. Tied minimizers are all retained;
if there is no positive-fitness type, there is no finite first invader.

Sources: Kraut and Bovier, arXiv:1810.13188v2, equations (2.20)–(2.21). -/
def Model.IsFirstInvader (M : Model n) (S : Finset (Genotype n)) (v ρ : Genotype n → ℝ)
    (y : Genotype n) (wait : ℝ) : Prop :=
  0 < M.fitness S v y ∧ wait = ρ y / M.fitness S v y ∧
    ∀ z, 0 < M.fitness S v z → wait ≤ ρ z / M.fitness S v z

/-- For any real exponent vector `ρ`, fitness vector `f`, elapsed time `Δ` and type `y`, the
updated exponent is the minimum of `ρ(z) + d(z,y) − Δ f(z)` over the binary cube.

Sources: Kraut and Bovier, arXiv:1810.13188v2, equation (2.22). -/
noncomputable def nextExponent (ρ f : Genotype n → ℝ) (Δ : ℝ) (y : Genotype n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun z => ρ z + hammingDist z y - Δ * f z

/-- For any model under (A), `S`, `v`, nonnegative effective exponents `ρ`, and finite first
invader `y` at waiting time `Δ`, the update leaves every exponent nonnegative.

Sources: Derived here from Kraut and Bovier, arXiv:1810.13188v2, equations (2.20)–(2.22). -/
theorem Model.IsFirstInvader.nextExponent_nonneg {M : Model n} {S : Finset (Genotype n)}
    {v ρ : Genotype n → ℝ} {y : Genotype n} {Δ : ℝ} (h : M.IsFirstInvader S v ρ y Δ)
    (hρ : ∀ z, 0 ≤ ρ z) (x : Genotype n) : 0 ≤ nextExponent ρ (M.fitness S v) Δ x := by
  have hΔ : 0 ≤ Δ := h.2.1 ▸ div_nonneg (hρ y) h.1.le
  apply Finset.le_inf'
  intro z _
  apply sub_nonneg.mpr
  refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  by_cases hf : 0 < M.fitness S v z
  · exact (le_div_iff₀ hf).mp (h.2.2 z hf)
  · exact (mul_nonpos_of_nonneg_of_nonpos hΔ (le_of_not_gt hf)).trans (hρ z)

/-- For any model under (A), `S`, `v` and nonnegative effective exponents `ρ`, a finite first
invader `y` at waiting time `Δ` has updated exponent exactly zero, including when minimizers tie.

Sources: Derived here from Kraut and Bovier, arXiv:1810.13188v2, equations (2.20)–(2.22). -/
theorem Model.IsFirstInvader.nextExponent_eq_zero {M : Model n} {S : Finset (Genotype n)}
    {v ρ : Genotype n → ℝ} {y : Genotype n} {Δ : ℝ} (h : M.IsFirstInvader S v ρ y Δ)
    (hρ : ∀ z, 0 ≤ ρ z) : nextExponent ρ (M.fitness S v) Δ y = 0 := by
  apply le_antisymm _ (h.nextExponent_nonneg hρ y)
  refine (Finset.inf'_le _ (Finset.mem_univ y)).trans ?_
  simp only [hammingDist_self, Nat.cast_zero, add_zero, h.2.1, div_mul_cancel₀ _ h.1.ne',
    sub_self, le_refl]

end Domains.Biology.PopulationDynamics.AdaptiveWalkLotkaVolterra
