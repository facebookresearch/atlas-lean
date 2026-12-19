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
public import MathlibExt.Analysis.Fourier.BooleanCube
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Competition with mutation on the binary cube

The coordinates are population masses, not frequencies. Time is continuous birth–death time;
`μ` is a probability per birth, not a population-scaled rate. We use the ordinary Hamming
distance on `BooleanCube.BoolCube n`, interpreting the bits as `0,1` rather than signs.
Equilibrium vectors on a subset are extended by zero.

The coefficients in the initial-size bounds below are literally nonnegative: a lower coefficient
of zero gives no lower estimate on a *positive* microscopic population. The exponents are
therefore supplied explicitly whenever the invasion clock is computed.
`oneLocus_clock_witnesses` exhibits two admissible clocks for one initial state;
`oneLocus_incompatible_predictions` compares them away from both jump times.
-/

@[expose] public section

namespace Domains.Biology.PopulationDynamics.AdaptiveWalkLotkaVolterra

open scoped BigOperators

open BooleanCube (BoolCube)

/-- Parameters on the `n`-cube under (A): nonnegative birth, death and competition rates,
with a nonnegative mutant law of row sum one, positive exactly at Hamming distance one.
The first argument of competition denotes the affected type; the first argument of the mutant
law denotes the parent. No such law exists on the zero-dimensional cube.

Sources: Kraut and Bovier, arXiv:1810.13188v2, Definitions 2.1–2.2 and assumption (A). -/
structure Model (n : ℕ) where
  /-- Birth rate per individual.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  birth : BoolCube n → ℝ
  /-- Natural death rate per individual.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  death : BoolCube n → ℝ
  /-- Competitive pressure on the first type from the second.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  competition : BoolCube n → BoolCube n → ℝ
  /-- Probability of the offspring type conditional on mutation.
  Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1. -/
  mutation : BoolCube n → BoolCube n → ℝ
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
noncomputable def Model.fitness (M : Model n) (S : Finset (BoolCube n)) (v : BoolCube n → ℝ)
    (x : BoolCube n) : ℝ :=
  M.birth x - M.death x - ∑ y ∈ S, M.competition x y * v y

/-- For a model under (A), real `μ` and vector `v`, the mutation–competition field at `x` is its
net per-capita growth times `v(x)`, plus `μ ∑_y b(y)v(y)m(y,x) − μ b(x)v(x)`. Non-neighbors
contribute zero by (A); the biological domain is `0 ≤ μ ≤ 1` and nonnegative masses.

Sources: Kraut and Bovier, arXiv:1810.13188v2, equations (2.1)–(2.2). -/
noncomputable def Model.field (M : Model n) (μ : ℝ) (v : BoolCube n → ℝ) (x : BoolCube n) : ℝ :=
  M.fitness Finset.univ v x * v x + μ * (∑ y, (M.birth y * v y) * M.mutation y x) -
    μ * (M.birth x * v x)

/-- For a model under (A), a trajectory solves the system at mutation probability `μ` if
`0 ≤ μ ≤ 1`, masses are nonnegative at all `t ≥ 0`, and each coordinate has derivative `field`
within the nonnegative half-line (in particular, a right derivative at zero).

Sources: Kraut and Bovier, arXiv:1810.13188v2, §2.1, equation (2.2). -/
def Model.IsSolution (M : Model n) (μ : ℝ) (ξ : ℝ → BoolCube n → ℝ) : Prop :=
  μ ∈ Set.Icc 0 1 ∧ ∀ t ∈ Set.Ici (0 : ℝ), ∀ x, 0 ≤ ξ t x ∧
    HasDerivWithinAt (fun u => ξ u x) (M.field μ (ξ t) x) (Set.Ici 0) t

/-- At zero mutation the field of any model under (A) at any real vector `v` and type `x` is
its per-capita growth against the full vector times `v(x)`.

Sources: Kraut and Bovier, arXiv:1810.13188v2, equation (2.3). -/
@[simp] theorem Model.field_zero (M : Model n) (v : BoolCube n → ℝ) (x : BoolCube n) :
    M.field 0 v x = M.fitness Finset.univ v x * v x := by
  simp [Model.field]

/-- For a model under (A), summing its field over the cube cancels all mutation terms for every
real `μ` and `v`: the sum is the total mutation-free growth. Only row normalization is used.

Sources: Derived here by summing Kraut and Bovier, arXiv:1810.13188v2, equation (2.2). -/
theorem Model.sum_field (M : Model n) (μ : ℝ) (v : BoolCube n → ℝ) :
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
def Model.IsResidentEquilibrium (M : Model n) (S : Finset (BoolCube n)) (v : BoolCube n → ℝ) :
    Prop :=
  (∀ x ∉ S, v x = 0) ∧ ∀ x ∈ S, 0 < v x ∧ M.fitness S v x * v x = 0

/-- In a model under (A), if `v` is a positive equilibrium on `S` extended by zero and `x ∈ S`,
then the invasion fitness of `x` at `v` is zero. The identity holds without uniqueness of `v`.

Sources: Kraut and Bovier, arXiv:1810.13188v2, observation following Definition 2.6. -/
theorem Model.IsResidentEquilibrium.fitness_eq_zero {M : Model n} {S : Finset (BoolCube n)}
    {v : BoolCube n → ℝ} (hv : M.IsResidentEquilibrium S v) {x : BoolCube n} (hx : x ∈ S) :
    M.fitness S v x = 0 :=
  (mul_eq_zero.mp (hv.2 x hx).2).resolve_right (ne_of_gt (hv.2 x hx).1)

/-- Condition (B) on `S` for a model under (A): positive weights on `S` symmetrize the
competition matrix there and make its weighted quadratic form strictly positive for every
nonzero vector supported on `S`. Weight values outside `S` are immaterial.

Sources: Kraut and Bovier, arXiv:1810.13188v2, equations (2.5)–(2.6). -/
def Model.WeightedPositive (M : Model n) (S : Finset (BoolCube n)) : Prop :=
  ∃ θ : BoolCube n → ℝ, (∀ x ∈ S, 0 < θ x) ∧
    (∀ x ∈ S, ∀ y ∈ S, θ x * M.competition x y = θ y * M.competition y x) ∧
    ∀ u : BoolCube n → ℝ, (∀ x ∉ S, u x = 0) → u ≠ 0 →
      0 < ∑ x ∈ S, ∑ y ∈ S, θ x * M.competition x y * u x * u y

/-- Initial-size condition for a model under (A), with explicit exponent witness `e` and unique
positive resident equilibrium `v` on `S`. For `η,c̄ > 0` and some `0 < μ₀ ≤ 1`, nonnegative
coefficients `c ≤ C` bound every mass between `c μ^e` and `C μ^e` on `(0,μ₀]`, with `e ≥ 0`.
Residents have `e = 0` and both coefficients within `η c̄ / √|S|` of `v`; outsiders have `e > 0`
or `e = 0`, `C ≤ η/3` and negative fitness. Identically absent types have exponent greater by
more than `n` than that of every type positive somewhere on that interval. The zero lower
coefficient allowed in (2.14) is not made strictly positive for a nonzero family.

Sources: Kraut and Bovier, arXiv:1810.13188v2, Definition 2.7, equations (2.14)–(2.17). -/
def Model.InitialCondition (M : Model n) (S : Finset (BoolCube n)) (v e : BoolCube n → ℝ)
    (η cbar : ℝ) (initial : ℝ → BoolCube n → ℝ) : Prop :=
  0 < η ∧ 0 < cbar ∧ M.IsResidentEquilibrium S v ∧
    (∀ w, M.IsResidentEquilibrium S w → w = v) ∧
    ∃ μ₀ : ℝ, μ₀ ∈ Set.Ioc 0 1 ∧ ∃ c C : BoolCube n → ℝ, ∀ y,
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
noncomputable def initialExponent (e : BoolCube n → ℝ) (y : BoolCube n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun z => e z + hammingDist z y

/-- With resident set `S`, vector `v`, effective exponents `ρ` and a model under (A), `y` is a
first invader at finite waiting time `wait` if it has positive fitness, its ratio `ρ(y)/f(y)`
equals `wait`, and no positive-fitness type has a smaller ratio. Tied minimizers are all retained;
if there is no positive-fitness type, there is no finite first invader.

Sources: Kraut and Bovier, arXiv:1810.13188v2, equations (2.20)–(2.21). -/
def Model.IsFirstInvader (M : Model n) (S : Finset (BoolCube n)) (v ρ : BoolCube n → ℝ)
    (y : BoolCube n) (wait : ℝ) : Prop :=
  0 < M.fitness S v y ∧ wait = ρ y / M.fitness S v y ∧
    ∀ z, 0 < M.fitness S v z → wait ≤ ρ z / M.fitness S v z

/-- For any real exponent vector `ρ`, fitness vector `f`, elapsed time `Δ` and type `y`, the
updated exponent is the minimum of `ρ(z) + d(z,y) − Δ f(z)` over the binary cube.

Sources: Kraut and Bovier, arXiv:1810.13188v2, equation (2.22). -/
noncomputable def nextExponent (ρ f : BoolCube n → ℝ) (Δ : ℝ) (y : BoolCube n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun z => ρ z + hammingDist z y - Δ * f z

/-- For any model under (A), `S`, `v`, nonnegative effective exponents `ρ`, and finite first
invader `y` at waiting time `Δ`, the update leaves every exponent nonnegative.

Sources: Derived here from Kraut and Bovier, arXiv:1810.13188v2, equations (2.20)–(2.22). -/
theorem Model.IsFirstInvader.nextExponent_nonneg {M : Model n} {S : Finset (BoolCube n)}
    {v ρ : BoolCube n → ℝ} {y : BoolCube n} {Δ : ℝ} (h : M.IsFirstInvader S v ρ y Δ)
    (hρ : ∀ z, 0 ≤ ρ z) (x : BoolCube n) : 0 ≤ nextExponent ρ (M.fitness S v) Δ x := by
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
theorem Model.IsFirstInvader.nextExponent_eq_zero {M : Model n} {S : Finset (BoolCube n)}
    {v ρ : BoolCube n → ℝ} {y : BoolCube n} {Δ : ℝ} (h : M.IsFirstInvader S v ρ y Δ)
    (hρ : ∀ z, 0 ≤ ρ z) : nextExponent ρ (M.fitness S v) Δ y = 0 := by
  apply le_antisymm _ (h.nextExponent_nonneg hρ y)
  refine (Finset.inf'_le _ (Finset.mem_univ y)).trans ?_
  simp only [hammingDist_self, Nat.cast_zero, add_zero, h.2.1, div_mul_cancel₀ _ h.1.ne',
    sub_self, le_refl]

/-! ## Incompatible first invasion clocks on the one-locus cube -/

open Filter Topology

private abbrev a : BoolCube 1 := fun _ => false
private abbrev b : BoolCube 1 := fun _ => true

private theorem cases_one (x : BoolCube 1) : x = a ∨ x = b := by
  cases h : x 0 with
  | false =>
    left
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  | true =>
    right
    funext i
    rw [Subsingleton.elim i 0]
    exact h

private theorem ab : a ≠ b := by decide
private theorem hab : hammingDist a b = 1 := by decide
private theorem hba : hammingDist b a = 1 := by decide

private theorem cube : (Finset.univ : Finset (BoolCube 1)) = {a, b} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact cases_one x

/-- A one-locus model with birth rate `3`, death rate `1`, competition `2` on the diagonal and
`1` off it, and mutation always flipping the sole bit.

Sources: Concrete instance of Kraut and Bovier, arXiv:1810.13188v2, Definition 2.1 and (A). -/
noncomputable def oneLocusModel : Model 1 where
  birth := fun _ => 3
  death := fun _ => 1
  competition := fun x y => if x 0 = y 0 then 2 else 1
  mutation := fun x y => if x 0 = y 0 then 0 else 1
  birth_nonneg := by intro x; norm_num
  death_nonneg := by intro x; norm_num
  competition_nonneg := by intro x y; split <;> norm_num
  mutation_nonneg := by intro x y; split <;> norm_num
  mutation_sum := by
    intro x
    rcases cases_one x with rfl | rfl <;> rw [cube] <;> norm_num [ab, a, b]
  mutation_pos_iff := by
    intro x y
    rcases cases_one x with rfl | rfl <;> rcases cases_one y with rfl | rfl <;>
      norm_num [hab, hba, a, b]

/-- The vector `(p,q)` on the one-locus cube: value `p` at the false bit, `q` at the true bit,
for arbitrary real `p,q`. This notation is used for both masses and exponents.

Sources: One-locus coordinates for Kraut and Bovier, arXiv:1810.13188v2, §§2.1–2.2. -/
def oneLocusMasses (p q : ℝ) (x : BoolCube 1) : ℝ := if x 0 then q else p
private abbrev S : Finset (BoolCube 1) := {a}
private abbrev resident := oneLocusMasses 1 0
private abbrev initial (μ : ℝ) := oneLocusMasses 1 μ
private noncomputable abbrev coexist : BoolCube 1 → ℝ := fun _ => 2 / 3

private theorem resident_eq : oneLocusModel.IsResidentEquilibrium S resident := by
  constructor
  · intro x hx
    rcases cases_one x with rfl | rfl
    · exact (hx (Finset.mem_singleton_self _)).elim
    · rfl
  · intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    norm_num [Model.fitness, oneLocusModel, S, oneLocusMasses, a]

private theorem unique_resident (v : BoolCube 1 → ℝ) (h : oneLocusModel.IsResidentEquilibrium S v) :
    v = resident := by
  funext x
  rcases cases_one x with rfl | rfl
  · have fit := h.fitness_eq_zero (Finset.mem_singleton_self a)
    change v a = 1
    norm_num [Model.fitness, S, oneLocusModel] at fit
    linarith
  · exact h.1 b (by simpa only [S, Finset.mem_singleton] using ab.symm)

private theorem coexist_eq : oneLocusModel.IsResidentEquilibrium Finset.univ coexist := by
  constructor
  · simp
  · intro x _
    rcases cases_one x with rfl | rfl <;>
      norm_num [Model.fitness, cube, oneLocusModel, ab, a, b, coexist]

private theorem unique_coexist (v : BoolCube 1 → ℝ)
    (h : oneLocusModel.IsResidentEquilibrium Finset.univ v) : v = coexist := by
  have ha := h.fitness_eq_zero (Finset.mem_univ a)
  have hb := h.fitness_eq_zero (Finset.mem_univ b)
  norm_num [Model.fitness, cube, oneLocusModel, ab, a, b] at ha hb
  funext x
  rcases cases_one x with rfl | rfl <;> dsimp [coexist] <;> linarith

private theorem weighted : oneLocusModel.WeightedPositive Finset.univ := by
  refine ⟨fun _ => 1, by simp, ?_, ?_⟩
  · intro x _ y _
    simp [oneLocusModel, eq_comm]
  · intro u _ hu
    have hn : u a ≠ 0 ∨ u b ≠ 0 := by
      by_contra! h
      apply hu
      funext x
      rcases cases_one x with rfl | rfl
      · exact h.1
      · exact h.2
    norm_num [cube, oneLocusModel, ab, a, b]
    rcases hn with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (u b), sq_nonneg (u a + u b)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (u a), sq_nonneg (u a + u b)]

private theorem initial_ok {s η cbar : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hη : 0 < η) (hc : 0 < cbar) :
    oneLocusModel.InitialCondition S resident (oneLocusMasses 0 s) η cbar initial := by
  refine ⟨hη, hc, resident_eq, unique_resident, 1, ⟨zero_lt_one, le_rfl⟩, resident,
    fun _ => 1, ?_⟩
  intro y
  rcases cases_one y with rfl | rfl
  · have hp : 0 ≤ η * cbar := (mul_pos hη hc).le
    refine ⟨by norm_num [oneLocusMasses, a], ?_, ?_, ?_, ?_⟩
    · intro μ _
      simp [oneLocusMasses, a]
    · intro _
      simpa [S, oneLocusMasses, a] using And.intro hp hp
    · simp [S]
    · intro hz
      have := hz 1 ⟨zero_lt_one, le_rfl⟩
      norm_num [oneLocusMasses, a] at this
  · refine ⟨by simp [oneLocusMasses, b, hs.le], ?_, ?_, fun _ => Or.inl hs, ?_⟩
    · intro μ hμ
      have hu := Real.rpow_le_rpow_of_exponent_ge hμ.1 hμ.2 hs'
      rw [Real.rpow_one] at hu
      simpa [oneLocusMasses, b] using And.intro hμ.1.le hu
    · simp [S, Ne.symm ab]
    · intro hz
      have := hz 1 ⟨zero_lt_one, le_rfl⟩
      norm_num [oneLocusMasses, b] at this

private theorem effective {s : ℝ} (hs : s ≤ 1) : initialExponent (oneLocusMasses 0 s) b = s := by
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ b)).trans (by simp [oneLocusMasses, b])
  · apply Finset.le_inf'
    intro x _
    rcases cases_one x with rfl | rfl
    · simpa [oneLocusMasses, hab, a] using hs
    · simp [oneLocusMasses, b]

private theorem clock {s : ℝ} (hs : s ≤ 1) (x : BoolCube 1) (T : ℝ) :
    oneLocusModel.IsFirstInvader S resident (initialExponent (oneLocusMasses 0 s)) x T ↔
      x = b ∧ T = s := by
  have fa := resident_eq.fitness_eq_zero (Finset.mem_singleton_self a)
  have fb : oneLocusModel.fitness S resident b = 1 := by
    norm_num [Model.fitness, oneLocusModel, oneLocusMasses, S, a, b]
  constructor
  · intro h
    rcases cases_one x with rfl | rfl
    · exact (lt_irrefl 0 (fa ▸ h.1)).elim
    · exact ⟨rfl, by simpa [fb, effective hs] using h.2.1⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by rw [fb]; exact zero_lt_one, by simp [fb, effective hs], ?_⟩
    intro z hz
    rcases cases_one z with rfl | rfl
    · exact (lt_irrefl 0 (fa ▸ hz)).elim
    · simp [fb, effective hs]

/-- With positive tolerance `η` and radius constant `cbar`, the one-locus model has positive
weighted competition on the whole cube. The resident set `{false}` with equilibrium `(1,0)`
becomes the whole cube on adjoining `true`; the unique positive full-cube equilibrium is
`(2/3,2/3)`. For each `q = 1/2` or `q = 1`, the same initial masses `(1,μ)` satisfy the
printed initial bounds with exponents `(0,q)`, and the unique first invader is `true` at time `q`.

Sources: Example derived here from Kraut and Bovier, arXiv:1810.13188v2, Definitions 2.3 and 2.7,
assumption (B), and equations (2.18), (2.20)–(2.21). -/
theorem oneLocus_clock_witnesses {η cbar : ℝ} (hη : 0 < η) (hc : 0 < cbar) :
    let s : Finset (BoolCube 1) := {fun _ => false}
    let y : BoolCube 1 := fun _ => true
    let v := oneLocusMasses 1 0
    let w : BoolCube 1 → ℝ := fun _ => 2 / 3
    oneLocusModel.WeightedPositive Finset.univ ∧ insert y s = Finset.univ ∧
      oneLocusModel.IsResidentEquilibrium s v ∧ oneLocusModel.IsResidentEquilibrium Finset.univ w ∧
      (∀ u, oneLocusModel.IsResidentEquilibrium Finset.univ u → u = w) ∧
      ∀ q : ℝ, q = 1 / 2 ∨ q = 1 →
        oneLocusModel.InitialCondition s v (oneLocusMasses 0 q) η cbar (oneLocusMasses 1) ∧
        ∀ z t, oneLocusModel.IsFirstInvader s v (initialExponent (oneLocusMasses 0 q)) z t ↔
          z = y ∧ t = q := by
  refine ⟨weighted, ?_, resident_eq, coexist_eq, unique_coexist, ?_⟩
  · change insert b S = Finset.univ
    ext x
    rcases cases_one x with rfl | rfl <;> simp [S]
  · intro q hq
    have bounds : 0 < q ∧ q ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
    exact ⟨initial_ok bounds.1 bounds.2 hη hc, clock bounds.2⟩

/-- For positive tolerance `η` and radius constant `cbar`, consider the one-locus model with the
single false-bit resident at mass `1` and initial masses `(1,μ)`. No real observable `L(μ)` has
at time `3/4` the right limit predicted for every admissible exponent witness with a unique first
invasion **away from** `3/4`: the true-bit coordinate is `0` before that invasion and `2/3` after
it. The witnesses of `oneLocus_clock_witnesses` put that invasion at `1/2` and `1`, respectively.
This is an incompatibility of the two predictions, not a claim about the ODE at a jump time.

Sources: Counterexample derived here from Kraut and Bovier, arXiv:1810.13188v2, Definition 2.7,
equations (2.18), (2.20)–(2.21), and the piecewise prediction (2.23). -/
theorem oneLocus_incompatible_predictions {η cbar : ℝ} (hη : 0 < η) (hc : 0 < cbar) :
    let s : Finset (BoolCube 1) := {fun _ => false}
    let y : BoolCube 1 := fun _ => true
    let v := oneLocusMasses 1 0
    ¬ ∃ L : ℝ → ℝ, ∀ (e : BoolCube 1 → ℝ) (T : ℝ), T ≠ 3 / 4 →
      oneLocusModel.InitialCondition s v e η cbar (oneLocusMasses 1) →
      (∀ z t, oneLocusModel.IsFirstInvader s v (initialExponent e) z t ↔ z = y ∧ t = T) →
      Tendsto L (𝓝[>] 0) (𝓝 (if (3 / 4 : ℝ) < T then 0 else (2 / 3 : ℝ))) := by
  dsimp only
  rintro ⟨L, hL⟩
  obtain ⟨_, _, _, _, _, hw⟩ := oneLocus_clock_witnesses hη hc
  obtain ⟨hi₁, ht₁⟩ := hw (1 / 2) (Or.inl rfl)
  obtain ⟨hi₂, ht₂⟩ := hw 1 (Or.inr rfl)
  have h₁ := hL _ _ (by norm_num : (1 / 2 : ℝ) ≠ 3 / 4) hi₁ ht₁
  have h₂ := hL _ _ (by norm_num : (1 : ℝ) ≠ 3 / 4) hi₂ ht₂
  have heq := tendsto_nhds_unique h₁ h₂
  norm_num at heq

end Domains.Biology.PopulationDynamics.AdaptiveWalkLotkaVolterra
