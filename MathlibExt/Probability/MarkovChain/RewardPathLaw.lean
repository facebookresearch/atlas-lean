/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Finite-horizon laws of Markov chains with transition rewards

A Markov chain with transition rewards on a finite set `S` of states moves from a state `s` to a
state `s'` with probability `P s' s` (the destination index first, as for a column-stochastic
matrix) and pays a real reward with law `q s' s` on that transition. Its path `ω : ℕ → S × ℝ`
records at time `t` the state `x_t` and the reward `r_t` of the transition from `x_t` to
`x_{t+1}`.

For every horizon `n` and starting state `s`, `pathLaw P q n s` is the joint law of the states
`x₀, …, xₙ` and the rewards `r₀, …, r_{n-1}`. It is the law whose cylinder probabilities are
`[x₀ = s] ∏_{t<n} P(x_{t+1}, x_t) q(x_{t+1}, x_t)(B_t)` (`pathLaw_singleton_prod_pi`), and a
measure on paths with these cylinder probabilities has `pathLaw P q n s` as the law of its first
states and rewards (`map_pathPrefix_eq_pathLaw`). An integral against `pathLaw P q (n + 1) s`
averages, over the first transition `s → s'`, integrals against `q s' s` and `pathLaw P q n s'`
(`lintegral_pathLaw_succ`, `integral_pathLaw_succ`). The state at time `n` has law the column `s`
of `Pⁿ` (`pathLaw_state_last`), and from an absorbing state that pays nothing the law is a point
mass (`pathLaw_of_absorbing`).

## Main definitions

* `MathlibExt.Probability.MarkovChain.RewardPathLaw.pathLaw`: the finite-horizon law.

## Main results

* `pathLaw_singleton_prod_pi`: the cylinder probabilities.
* `map_pathPrefix_eq_pathLaw`: uniqueness of the finite-horizon laws.
* `lintegral_pathLaw_succ`: the first-step formula.
* `pathLaw_state_last`: the law of the state at time `n`.
* `pathLaw_of_absorbing`: the law from an absorbing state.

## Implementation notes

`pathLaw P q (n + 1) s` is the sum over `s'` of `P s' s` times the image of
`q s' s ⊗ pathLaw P q n s'` under the map `consStep s` that puts `s` in front of the states and the
first reward in front of the rewards, so the first-step formulas hold by construction, and the
cylinder probabilities follow by induction on `n`. Uniqueness follows from the cylinder
probabilities, since the sets `A ×ˢ B₀ × ⋯ × B_{n-1}` with `B_t` measurable form a π-system
generating the σ-algebra on `(Fin (n + 1) → S) × (Fin n → ℝ)`, and `A` is a finite union of
points. The space of states carries a discrete σ-algebra;
`Sum.instDiscreteMeasurableSpaceOfDiscrete` provides one on a sum of two discrete spaces.
`P` is any real matrix and the `q s' s` any measures; a negative entry of `P` counts as `0`, and
`pathLaw P q n s` is a probability measure when `P` is column-stochastic and the `q s' s` are
probability measures (`isProbabilityMeasure_pathLaw`). It is not the finite-dimensional
distributions of main's Markov chains without rewards (`markovFDD`), nor CSLibExt's path measure
of a chain on infinite paths, nor Mathlib's trajectory measures of a sequence of kernels: it
carries the transition rewards, and its recursive form gives the first-step formula directly.
Supporting public lemmas: `measurable_consStep`, `measurable_pathPrefix`,
`isFiniteMeasure_pathLaw`, `isProbabilityMeasure_pathLaw`, `consStep_preimage_singleton_prod_pi`
and `integral_pathLaw_succ`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

-- A sum of two discrete measurable spaces is discrete.
instance Sum.instDiscreteMeasurableSpaceOfDiscrete {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] :
    DiscreteMeasurableSpace (α ⊕ β) :=
  ⟨fun _ => measurableSet_sum_iff.2 ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩

namespace MathlibExt.Probability.MarkovChain.RewardPathLaw

variable {S : Type*} [MeasurableSpace S]

-- Put the state `s` in front of the states, and the reward `z.1` of the first transition in front
-- of the rewards, of the rest of a path.
def consStep (s : S) {n : ℕ} (z : ℝ × ((Fin (n + 1) → S) × (Fin n → ℝ))) :
    (Fin (n + 2) → S) × (Fin (n + 1) → ℝ) :=
  (Fin.cons s z.2.1, Fin.cons z.1 z.2.2)

-- `consStep s` is measurable.
theorem measurable_consStep (s : S) (n : ℕ) : Measurable (consStep s (n := n)) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun t => ?_) (measurable_pi_iff.2 fun t => ?_)
  · cases t using Fin.cases with
    | zero => simp
    | succ u =>
      simp only [Fin.cons_succ]
      exact (measurable_pi_apply u).comp (measurable_fst.comp measurable_snd)
  · cases t using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact measurable_fst
    | succ u =>
      simp only [Fin.cons_succ]
      exact (measurable_pi_apply u).comp (measurable_snd.comp measurable_snd)

-- `Fin.cons a f = x` exactly when `a = x 0` and `f` is the tail of `x`.
private theorem cons_eq_iff {β : Type*} {n : ℕ} (a : β) (f : Fin n → β) (x : Fin (n + 1) → β) :
    (Fin.cons a f : Fin (n + 1) → β) = x ↔ x 0 = a ∧ f = Fin.tail x := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, rfl⟩
    rw [← h0]
    exact Fin.cons_self_tail x

omit [MeasurableSpace S] in
-- The cylinders of length `n + 2` pulled back along `consStep s`.
theorem consStep_preimage_singleton_prod_pi [DecidableEq S] (s : S) {n : ℕ} (x : Fin (n + 2) → S)
    (B : Fin (n + 1) → Set ℝ) :
    consStep s ⁻¹' ({x} ×ˢ univ.pi B) =
      if x 0 = s then B 0 ×ˢ ({Fin.tail x} ×ˢ univ.pi fun t : Fin n => B t.succ) else ∅ := by
  ext ⟨r, y, r'⟩
  simp only [consStep, mem_preimage, mem_prod, mem_singleton_iff, mem_univ_pi]
  rw [cons_eq_iff, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  split_ifs with h
  · simp only [mem_prod, mem_singleton_iff, mem_univ_pi, h, true_and]
    tauto
  · simp [h]

/-- **Finite-horizon law of a Markov chain with transition rewards.** For a real matrix $P$
on a finite set $S$ of states ($P(s', s)$, the entry `P s' s`, for a move from $s$ to $s'$,
read as $0$ where it is negative), measures $q(s', s)$ (`q s' s`) on the rewards of the
transitions, a horizon $n$ and a starting state $s$, the measure on
`(Fin (n + 1) → S) × (Fin n → ℝ)` (the states $x_0, \dots, x_n$ and the rewards
$r_0, \dots, r_{n-1}$) defined by recursion on $n$: the point mass at the one-state path $(s)$
for $n = 0$, and for $n + 1$ the sum over $s'$ of $P(s', s)$ times the image of the product of
$q(s', s)$ and `pathLaw P q n s'` under putting $s$ in front of the states and the first reward
in front of the rewards.

Source: introduced here. -/
noncomputable def pathLaw [Fintype S] (P : Matrix S S ℝ) (q : S → S → Measure ℝ) :
    (n : ℕ) → S → Measure ((Fin (n + 1) → S) × (Fin n → ℝ))
  | 0, s => Measure.dirac (fun _ => s, Fin.elim0)
  | n + 1, s => ∑ s' : S, ENNReal.ofReal (P s' s) •
      ((q s' s).prod (pathLaw P q n s')).map (consStep s)

variable [Fintype S] {P : Matrix S S ℝ} {q : S → S → Measure ℝ}

-- The finite-horizon laws are finite measures.
instance isFiniteMeasure_pathLaw [∀ i j, IsFiniteMeasure (q i j)] (n : ℕ) (s : S) :
    IsFiniteMeasure (pathLaw P q n s) := by
  induction n generalizing s with
  | zero => rw [pathLaw]; infer_instance
  | succ n ih =>
    refine ⟨?_⟩
    rw [pathLaw, FunLike.coe_sum, Finset.sum_apply]
    refine ENNReal.sum_lt_top.2 fun s' _ => ?_
    rw [smul_apply, Measure.map_apply (measurable_consStep s n) MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _))

-- With `P` column-stochastic and probability reward laws, the finite-horizon laws are probability
-- measures.
theorem isProbabilityMeasure_pathLaw [∀ i j, IsProbabilityMeasure (q i j)]
    (hP : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i, P i j = 1) (n : ℕ) (s : S) :
    IsProbabilityMeasure (pathLaw P q n s) := by
  induction n generalizing s with
  | zero => rw [pathLaw]; infer_instance
  | succ n ih =>
    have h1 : ∀ s', (ENNReal.ofReal (P s' s) •
        ((q s' s).prod (pathLaw P q n s')).map (consStep s)) univ = ENNReal.ofReal (P s' s) := by
      intro s'
      have := ih s'
      rw [smul_apply, Measure.map_apply (measurable_consStep s n) MeasurableSet.univ,
        Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]
    refine ⟨?_⟩
    rw [pathLaw, FunLike.coe_sum, Finset.sum_apply, Finset.sum_congr rfl fun s' _ => h1 s',
      ← ENNReal.ofReal_sum_of_nonneg fun s' _ => hP s' s, hcol s, ENNReal.ofReal_one]

/-- **Cylinder probabilities of the finite-horizon law.** Let the set $S$ of states be finite,
with the discrete σ-algebra, and let the reward measures $q(s', s)$ be finite. For every
horizon $n$, starting state $s$, states $x_0, \dots, x_n$ and measurable sets
$B_0, \dots, B_{n-1}$ of rewards, the `pathLaw P q n s`-measure of the paths whose states are
$x_0, \dots, x_n$ and whose rewards satisfy $r_t \in B_t$ is
$[x_0 = s] \prod_{t<n} P(x_{t+1}, x_t) \, q(x_{t+1}, x_t)(B_t)$, with $P(x_{t+1}, x_t)$ read as
$0$ when it is negative.

Source: derived here, by induction on $n$. -/
theorem pathLaw_singleton_prod_pi [DecidableEq S] [DiscreteMeasurableSpace S]
    [∀ i j, IsFiniteMeasure (q i j)] (n : ℕ) (s : S)
    (x : Fin (n + 1) → S) {B : Fin n → Set ℝ} (hB : ∀ t, MeasurableSet (B t)) :
    pathLaw P q n s ({x} ×ˢ univ.pi B) =
      (if x 0 = s then 1 else 0) *
        ∏ t : Fin n, ENNReal.ofReal (P (x t.succ) (x t.castSucc)) *
          q (x t.succ) (x t.castSucc) (B t) := by
  induction n generalizing s with
  | zero =>
    rw [pathLaw,
      Measure.dirac_apply' _ ((measurableSet_singleton x).prod (MeasurableSet.univ_pi hB))]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    by_cases hx : x 0 = s
    · have : x = fun _ => s := funext fun t => by rw [Fin.fin_one_eq_zero t, hx]
      subst this
      simp [Set.indicator, Set.mem_prod]
    · have : (fun _ : Fin 1 => s) ≠ x := fun h => hx (by rw [← h])
      simp [Set.indicator, Set.mem_prod, this, hx]
  | succ n ih =>
    rw [pathLaw, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [smul_apply, smul_eq_mul]
    simp_rw [Measure.map_apply (measurable_consStep s n)
      ((measurableSet_singleton x).prod (MeasurableSet.univ_pi hB)),
      consStep_preimage_singleton_prod_pi]
    rw [Fin.prod_univ_succ]
    by_cases hx : x 0 = s
    · simp only [hx, ite_true, one_mul]
      simp_rw [Measure.prod_prod, ih _ (Fin.tail x) (fun t => hB t.succ)]
      rw [Finset.sum_eq_single (x 1)]
      · simp only [Fin.tail, Fin.succ_zero_eq_one, ite_true, one_mul, Fin.castSucc_zero, hx,
          Fin.succ_castSucc]
        ring
      · intro b _ hb
        simp [Fin.tail, Ne.symm hb]
      · simp
    · simp [hx]

-- The first `n + 1` states and the first `n` rewards of a path.
def pathPrefix (n : ℕ) (ω : ℕ → S × ℝ) : (Fin (n + 1) → S) × (Fin n → ℝ) :=
  (fun t => (ω t).1, fun t => (ω t).2)

omit [Fintype S] in
-- `pathPrefix n` is measurable.
theorem measurable_pathPrefix (n : ℕ) : Measurable (pathPrefix (S := S) n) :=
  Measurable.prodMk
    (measurable_pi_iff.2 fun t => measurable_fst.comp (measurable_pi_apply (t : ℕ)))
    (measurable_pi_iff.2 fun t => measurable_snd.comp (measurable_pi_apply (t : ℕ)))

open Classical in
-- A measure of a rectangle `A ×ˢ E` with `A` a set of state sequences is the sum of the measures
-- of the rectangles `{x} ×ˢ E` over `x ∈ A`.
private theorem measure_prod_eq_sum [DiscreteMeasurableSpace S] {n : ℕ} {Y : Type*}
    [MeasurableSpace Y]
    (ν : Measure ((Fin (n + 1) → S) × Y)) (A : Set (Fin (n + 1) → S)) {E : Set Y}
    (hE : MeasurableSet E) :
    ν (A ×ˢ E) = ∑ x ∈ Finset.univ.filter (· ∈ A), ν ({x} ×ˢ E) := by
  classical
  have : A ×ˢ E = ⋃ x ∈ Finset.univ.filter (· ∈ A), {x} ×ˢ E := by
    ext ⟨a, e⟩
    simp
  rw [this, measure_biUnion_finset]
  · intro x _ y _ hxy
    exact Set.disjoint_left.2 fun z hz hz' => hxy (by
      rw [← (mem_singleton_iff.1 (mem_prod.1 hz).1), (mem_singleton_iff.1 (mem_prod.1 hz').1)])
  · exact fun x _ => (measurableSet_singleton x).prod hE

/-- **Uniqueness of the finite-horizon laws.** Let the set $S$ of states be finite, with the
discrete σ-algebra, let the reward measures $q(s', s)$ be finite, and let $\mu$ be a finite
measure on paths `ℕ → S × ℝ` whose cylinder sets have the measures of the chain started
at $s$: for every $n$, states $x_0, \dots, x_n$ and measurable sets $B_0, \dots, B_{n-1}$, the
measure under $\mu$ of the paths that visit $x_0, \dots, x_n$ with each reward $r_t$ in $B_t$
is $[x_0 = s] \prod_{t<n} P(x_{t+1}, x_t) \, q(x_{t+1}, x_t)(B_t)$, with $P(x_{t+1}, x_t)$
read as $0$ when it is negative. Then for every $n$ the law of the states $x_0, \dots, x_n$
and the rewards $r_0, \dots, r_{n-1}$ under $\mu$ is `pathLaw P q n s`.

Source: derived here, from the uniqueness of finite measures that agree on a π-system generating
the σ-algebra. -/
theorem map_pathPrefix_eq_pathLaw [DecidableEq S] [DiscreteMeasurableSpace S]
    [∀ i j, IsFiniteMeasure (q i j)] (μ : Measure (ℕ → S × ℝ))
    [IsFiniteMeasure μ] (s : S)
    (hμ : ∀ (n : ℕ) (x : Fin (n + 1) → S) (B : Fin n → Set ℝ), (∀ t, MeasurableSet (B t)) →
      μ {ω | (∀ t : Fin (n + 1), (ω t.val).1 = x t) ∧ (∀ t : Fin n, (ω t.val).2 ∈ B t)} =
        (if x 0 = s then 1 else 0) *
          ∏ t : Fin n, ENNReal.ofReal (P (x t.succ) (x t.castSucc)) *
            q (x t.succ) (x t.castSucc) (B t))
    (n : ℕ) : μ.map (pathPrefix n) = pathLaw P q n s := by
  set D : Set (Set (Fin n → ℝ)) := univ.pi '' univ.pi fun _ => {s : Set ℝ | MeasurableSet s}
  set C := image2 (· ×ˢ ·) {A : Set (Fin (n + 1) → S) | MeasurableSet A} D
  have hDspan : IsCountablySpanning D :=
    IsCountablySpanning.pi fun _ => isCountablySpanning_measurableSet
  have hgen : (Prod.instMeasurableSpace : MeasurableSpace ((Fin (n + 1) → S) × (Fin n → ℝ))) =
      MeasurableSpace.generateFrom C := by
    rw [← generateFrom_prod_eq isCountablySpanning_measurableSet hDspan,
      MeasurableSpace.generateFrom_measurableSet, generateFrom_pi]
  have hpi : IsPiSystem C := MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_pi
  -- the two measures agree on the rectangles `{x} ×ˢ B₀ × ⋯ × B_{n-1}`
  have hrect : ∀ (x : Fin (n + 1) → S) (B : Fin n → Set ℝ), (∀ t, MeasurableSet (B t)) →
      μ.map (pathPrefix n) ({x} ×ˢ univ.pi B) = pathLaw P q n s ({x} ×ˢ univ.pi B) := by
    intro x B hB
    rw [pathLaw_singleton_prod_pi n s x hB, Measure.map_apply (measurable_pathPrefix n)
      ((measurableSet_singleton x).prod (MeasurableSet.univ_pi hB)), ← hμ n x B hB]
    congr 1
    ext ω
    simp [pathPrefix, mem_prod, funext_iff]
  have hC : ∀ t ∈ C, μ.map (pathPrefix n) t = pathLaw P q n s t := by
    rintro _ ⟨A, -, _, ⟨B, hB, rfl⟩, rfl⟩
    have hB' : ∀ t, MeasurableSet (B t) := fun t => hB t (mem_univ t)
    rw [measure_prod_eq_sum _ A (MeasurableSet.univ_pi hB'),
      measure_prod_eq_sum _ A (MeasurableSet.univ_pi hB')]
    exact Finset.sum_congr rfl fun x _ => hrect x B hB'
  refine ext_of_generate_finite C hgen hpi hC ?_
  have hu : (univ : Set ((Fin (n + 1) → S) × (Fin n → ℝ))) = univ ×ˢ univ.pi fun _ => univ := by
    simp
  rw [hu]
  exact hC _ ⟨univ, by simp, _, ⟨fun _ => univ, fun _ _ => by simp, rfl⟩, rfl⟩

/-- **First-step formula for the finite-horizon law, nonnegative integrands.** Let the set
$S$ of states be finite and the reward laws $q(s', s)$ be finite measures. For every horizon
$n$, starting state $s$ and measurable function $F$, with values in $[0, \infty]$, of the states
$x_0, \dots, x_{n+1}$ and the rewards $r_0, \dots, r_n$, the integral of $F$ against
`pathLaw P q (n + 1) s` is the sum over $s'$ of $P(s', s)$ times the integral, against the
product of $q(s', s)$ (the first reward $r$) and `pathLaw P q n s'` (the states and rewards of
the rest of the path), of $F$ at the path that starts at $s$, pays $r$ and continues as the
rest; $P(s', s)$ is read as $0$ when it is negative.

Source: derived here. -/
theorem lintegral_pathLaw_succ [∀ i j, IsFiniteMeasure (q i j)] (n : ℕ) (s : S)
    {F : (Fin (n + 2) → S) × (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂pathLaw P q (n + 1) s =
      ∑ s', ENNReal.ofReal (P s' s) *
        ∫⁻ z, F (consStep s z) ∂(q s' s).prod (pathLaw P q n s') := by
  rw [pathLaw, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hF (measurable_consStep s n)]

-- First-step formula for real integrands, when the integrand along each first transition is
-- integrable.
theorem integral_pathLaw_succ [∀ i j, IsFiniteMeasure (q i j)] (hP : ∀ i j, 0 ≤ P i j)
    (n : ℕ) (s : S) {F : (Fin (n + 2) → S) × (Fin (n + 1) → ℝ) → ℝ} (hF : Measurable F)
    (hint : ∀ s', Integrable (fun z => F (consStep s z)) ((q s' s).prod (pathLaw P q n s'))) :
    ∫ z, F z ∂pathLaw P q (n + 1) s =
      ∑ s', P s' s * ∫ z, F (consStep s z) ∂(q s' s).prod (pathLaw P q n s') := by
  have hmap : ∀ s', Integrable F (((q s' s).prod (pathLaw P q n s')).map (consStep s)) := fun s' =>
    (integrable_map_measure hF.aestronglyMeasurable (measurable_consStep s n).aemeasurable).2
      (hint s')
  rw [pathLaw, integral_finsetSum_measure fun s' _ => (hmap s').smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hP s' s), smul_eq_mul,
    integral_map (measurable_consStep s n).aemeasurable hF.aestronglyMeasurable]

/-- **Law of the state at time $n$.** Let the set $S$ of states be finite, with the discrete
σ-algebra, let $P$ have nonnegative entries and let the reward laws $q(s', s)$ be probability
measures. For every horizon $n$ and states $s$, $s''$, the `pathLaw P q n s`-measure of the
paths whose state at time $n$ is $s''$ is the entry $(P^n)(s'', s)$.

Source: derived here, by induction on $n$. -/
theorem pathLaw_state_last [DecidableEq S] [DiscreteMeasurableSpace S]
    [∀ i j, IsProbabilityMeasure (q i j)]
    (hP : ∀ i j, 0 ≤ P i j) (n : ℕ) (s s'' : S) :
    pathLaw P q n s {z | z.1 (Fin.last n) = s''} = ENNReal.ofReal ((P ^ n) s'' s) := by
  have hmeas : ∀ m : ℕ, MeasurableSet {z : (Fin (m + 1) → S) × (Fin m → ℝ) |
      z.1 (Fin.last m) = s''} := fun m => by
    change MeasurableSet ((fun z : (Fin (m + 1) → S) × (Fin m → ℝ) => z.1 (Fin.last m)) ⁻¹' {s''})
    exact ((measurable_pi_apply (Fin.last m)).comp measurable_fst) (measurableSet_singleton s'')
  induction n generalizing s with
  | zero =>
    rw [pathLaw, Measure.dirac_apply' _ (hmeas 0)]
    by_cases h : s'' = s
    · simp [Set.indicator, h]
    · simp [Set.indicator, Ne.symm h, h]
  | succ n ih =>
    rw [pathLaw, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_consStep s n)
      (hmeas (n + 1))]
    have hpre : consStep s ⁻¹' {z : (Fin (n + 2) → S) × (Fin (n + 1) → ℝ) |
        z.1 (Fin.last (n + 1)) = s''} =
        univ ×ˢ {w : (Fin (n + 1) → S) × (Fin n → ℝ) | w.1 (Fin.last n) = s''} := by
      ext ⟨r, y, r'⟩
      simp [consStep, ← Fin.succ_last, Fin.cons_succ]
    simp_rw [hpre, Measure.prod_prod, measure_univ, one_mul, ih]
    rw [pow_succ, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg fun s' _ =>
      mul_nonneg (Matrix.pow_apply_nonneg hP n s'' s') (hP s' s)]
    exact Finset.sum_congr rfl fun s' _ => by
      rw [ENNReal.ofReal_mul (Matrix.pow_apply_nonneg hP n s'' s'), mul_comm]

/-- **Law from an absorbing state.** Let the set $S$ of states be finite, and let $s$ be
absorbing ($P(s', s) = 1$ for $s' = s$ and $0$ otherwise) and pay nothing ($q(s, s)$ is the
point mass at $0$). Then for every horizon $n$, `pathLaw P q n s` is the point mass at the path
that stays at $s$ with rewards $0$.

Source: derived here, by induction on $n$. -/
theorem pathLaw_of_absorbing [DecidableEq S] (s : S)
    (hs : ∀ s', P s' s = if s' = s then 1 else 0)
    (hqs : q s s = Measure.dirac 0) (n : ℕ) :
    pathLaw P q n s = Measure.dirac (fun _ => s, fun _ => 0) := by
  induction n with
  | zero =>
    rw [pathLaw]
    congr 2
    exact funext fun t => t.elim0
  | succ n ih =>
    rw [pathLaw, Finset.sum_eq_single s]
    · simp only [hs s, ite_true, ENNReal.ofReal_one, one_smul, hqs, ih, Measure.dirac_prod_dirac]
      rw [Measure.map_dirac' (measurable_consStep s n)]
      congr 1
      simp only [consStep, Prod.mk.injEq]
      constructor <;> exact funext fun t => by cases t using Fin.cases <;> simp
    · intro b _ hb
      simp [hs b, hb]
    · simp

end MathlibExt.Probability.MarkovChain.RewardPathLaw
