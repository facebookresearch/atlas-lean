/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Continuous, discontinuous and supermodular games

Statements of the equilibrium existence theorems of Glicksberg, Dasgupta and Maskin, Reny,
Milgrom and Roberts, and Rosen for strategic games with infinite strategy sets.
-/

@[expose] public section

namespace WantedExt.GameTheory.ContinuousDiscontinuousSupermodularGamesWanted

open MeasureTheory

/-- A profile s is a pure Nash equilibrium of the game with strategy sets K i and payoffs
u i when s i ∈ K i for every i and u i (update s i x) ≤ u i s for every player i and every
x ∈ K i. Glicksberg (1952), https://doi.org/10.1090/s0002-9939-1952-0046638-5 -/
def IsPureNashOn {ι : Type*} [DecidableEq ι] {E : ι → Type*} (K : ∀ i, Set (E i))
    (u : ι → (∀ i, E i) → ℝ) (s : ∀ i, E i) : Prop :=
  (∀ i, s i ∈ K i) ∧ ∀ i, ∀ x ∈ K i, u i (Function.update s i x) ≤ u i s

/-- Quasiconcavity in own strategy: for every profile s ∈ ∏ K j and every α ∈ ℝ the upper
level set {x ∈ K i | α ≤ u i (update s i x)} is convex. Glicksberg (1952),
https://doi.org/10.1090/s0002-9939-1952-0046638-5 -/
def IsQuasiconcaveInOwn {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] (K : ∀ i, Set (E i))
    (u : ι → (∀ i, E i) → ℝ) : Prop :=
  ∀ i, ∀ s : ∀ j, E j, (∀ j, s j ∈ K j) → ∀ α : ℝ,
    Convex ℝ {x | x ∈ K i ∧ α ≤ u i (Function.update s i x)}

/-- The profile space ∏ i, S i as a type synonym carrying the product topology and the Borel
σ-algebra borel (∏ i, S i) of that topology. Glicksberg (1952),
https://doi.org/10.1090/s0002-9939-1952-0046638-5 -/
def BorelProfile {ι : Type*} (S : ι → Type*) : Type _ := ∀ i, S i

/-- The product topology on BorelProfile S = ∏ i, S i. Glicksberg (1952),
https://doi.org/10.1090/s0002-9939-1952-0046638-5 -/
instance {ι : Type*} (S : ι → Type*) [∀ i, TopologicalSpace (S i)] :
    TopologicalSpace (BorelProfile S) :=
  inferInstanceAs (TopologicalSpace (∀ i, S i))

/-- The Borel σ-algebra borel (∏ i, S i) of the product topology. Glicksberg (1952),
https://doi.org/10.1090/s0002-9939-1952-0046638-5 -/
noncomputable instance {ι : Type*} (S : ι → Type*) [∀ i, TopologicalSpace (S i)] :
    MeasurableSpace (BorelProfile S) :=
  borel (BorelProfile S)

/-- μ is the regular product of the σ i: μ is a regular Borel probability measure on ∏ i, S i
with μ (B 1 × ⋯ × B n) = ∏ i, σ i (B i) for all Borel sets B i. Glicksberg (1952),
https://doi.org/10.1090/s0002-9939-1952-0046638-5 -/
def IsRegularProduct {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
    [∀ i, MeasurableSpace (S i)] (σ : ∀ i, Measure (S i))
    (μ : Measure (BorelProfile S)) : Prop :=
  μ.Regular ∧ IsProbabilityMeasure μ ∧
    ∀ B : ∀ i, Set (S i), (∀ i, MeasurableSet (B i)) →
      μ (Set.pi Set.univ B : Set (∀ i, S i)) = ∏ i, σ i (B i)

open Classical in
/-- The mixed payoff U i (σ) = ∫ u i d(σ 1 ⊗ ⋯ ⊗ σ n), the integral against the regular
product of the σ j (zero if none exists). Glicksberg (1952),
https://doi.org/10.1090/s0002-9939-1952-0046638-5 -/
noncomputable def mixedPayoff {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)] (u : ι → (∀ i, S i) → ℝ)
    (σ : ∀ i, Measure (S i)) (i : ι) : ℝ :=
  if h : ∃ μ, IsRegularProduct σ μ then integral h.choose (fun s => u i s) else 0

/-- σ is a mixed Nash equilibrium: every σ i is a regular Borel probability measure, the regular
product of the σ j exists, and U i (update σ i τ) ≤ U i (σ) for every player i and every regular
Borel probability measure τ on S i. Glicksberg (1952),
https://doi.org/10.1090/s0002-9939-1952-0046638-5 -/
def IsMixedNash {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)] (u : ι → (∀ i, S i) → ℝ)
    (σ : ∀ i, ProbabilityMeasure (S i)) : Prop :=
  (∀ i, (σ i : Measure (S i)).Regular) ∧
    (∃ μ, IsRegularProduct (fun j => (σ j : Measure (S j))) μ) ∧
    ∀ i, ∀ τ : ProbabilityMeasure (S i), (τ : Measure (S i)).Regular →
      mixedPayoff u (fun j => (Function.update σ i τ j : Measure (S j))) i ≤
        mixedPayoff u (fun j => (σ j : Measure (S j))) i

/-- **Debreu–Glicksberg–Fan theorem.** (1) Fan–Glicksberg: a correspondence Φ on a nonempty
compact convex subset K of a locally convex Hausdorff space with nonempty convex values in K and
closed graph has a fixed point x ∈ Φ x. (2) If every K i is a nonempty compact convex subset of a
locally convex Hausdorff space, every u i is continuous on ∏ K j and quasiconcave in own strategy,
there is a pure Nash equilibrium. (3) If every S i is compact Hausdorff and every u i is continuous,
there is a mixed Nash equilibrium in regular Borel probability measures. Glicksberg (1952),
https://doi.org/10.1090/s0002-9939-1952-0046638-5 ; Fan (1952),
https://doi.org/10.1073/pnas.38.2.121 ; Debreu (1952), https://doi.org/10.1073/pnas.38.10.886 -/
theorem_wanted glicksberg_continuous_game_equilibrium_existence
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
    (E : ι → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)]
    (S : ι → Type*) [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, T2Space (S i)] [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, BorelSpace (S i)] :
    (∀ (K : Set F) (Φ : F → Set F), K.Nonempty → IsCompact K → Convex ℝ K →
      (∀ x ∈ K, (Φ x).Nonempty ∧ Φ x ⊆ K ∧ Convex ℝ (Φ x)) →
      IsClosed {p : F × F | p.1 ∈ K ∧ p.2 ∈ Φ p.1} → ∃ x ∈ K, x ∈ Φ x) ∧
    (∀ (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ),
      (∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧ Convex ℝ (K i)) →
      (∀ i, ContinuousOn (u i) (Set.univ.pi K)) → IsQuasiconcaveInOwn K u →
      ∃ s, IsPureNashOn K u s) ∧
    (∀ u : ι → (∀ i, S i) → ℝ, (∀ i, Continuous (u i)) →
      ∃ σ : ∀ i, ProbabilityMeasure (S i), IsMixedNash u σ)

/-- Graph continuity: for every player i and every s̄ ∈ ∏ K j there is a map F, depending only
on the coordinates j ≠ i, from ∏ K j into K i with F s̄ = s̄ i such that
s ↦ u i (update s i (F s)) is continuous within ∏ K j at s̄. Dasgupta–Maskin (1986),
https://doi.org/10.2307/2297588 -/
def IsGraphContinuous {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ) : Prop :=
  ∀ i, ∀ t : ∀ j, E j, (∀ j, t j ∈ K j) → ∃ F : (∀ j, E j) → E i,
    (∀ s s' : ∀ j, E j, (∀ j, j ≠ i → s j = s' j) → F s = F s') ∧
    (∀ s : ∀ j, E j, (∀ j, s j ∈ K j) → F s ∈ K i) ∧ F t = t i ∧
    ContinuousWithinAt (fun s => u i (Function.update s i (F s))) (Set.univ.pi K) t

/-- The box ∏ j, [a j, b j] of profiles. Dasgupta–Maskin (1986),
https://doi.org/10.2307/2297588 -/
def intervalBox {ι : Type*} (a b : ι → ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun j => Set.Icc (a j) (b j)

/-- **Dasgupta–Maskin theorem.** (1) Pure: compact convex Euclidean strategy sets and upper
semicontinuous, own-quasiconcave, graph continuous payoffs give a pure Nash equilibrium.
(2) Mixed: on intervals [a i, b i] with a i < b i, with bounded (measurable) payoffs continuous
off S*(i) = {s | s j = f i j d (s i) for some j ≠ i, d < D i} (f i j d continuous injective),
with ∑ i u i upper semicontinuous and u i weakly lower semicontinuous in s i on its
discontinuity set (one weight l per x̄, at every s with u i discontinuous at (x̄, s -i)),
there is a mixed Nash equilibrium. Dasgupta–Maskin (1986), https://doi.org/10.2307/2297588 -/
theorem_wanted dasgupta_maskin_discontinuous_game_equilibrium_existence
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ (m : ι → ℕ) (K : ∀ i, Set (EuclideanSpace ℝ (Fin (m i))))
      (u : ι → (∀ i, EuclideanSpace ℝ (Fin (m i))) → ℝ),
      (∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧ Convex ℝ (K i)) →
      (∀ i, UpperSemicontinuousOn (u i) (Set.univ.pi K)) → IsQuasiconcaveInOwn K u →
      IsGraphContinuous K u → ∃ s, IsPureNashOn K u s) ∧
    (∀ (a b : ι → ℝ) (D : ι → ℕ) (f : ι → ι → ℕ → ℝ → ℝ) (u : ι → (ι → ℝ) → ℝ),
      (∀ i, a i < b i) → (∀ i, ∃ M, ∀ s ∈ intervalBox a b, |u i s| ≤ M) →
      (∀ i, Measurable (u i)) →
      (∀ i j, j ≠ i → ∀ d < D i, Continuous (f i j d) ∧ Function.Injective (f i j d)) →
      (∀ i, ∀ s ∈ intervalBox a b, (¬ ∃ j, j ≠ i ∧ ∃ d < D i, s j = f i j d (s i)) →
        ContinuousWithinAt (u i) (intervalBox a b) s) →
      UpperSemicontinuousOn (fun s => ∑ i, u i s) (intervalBox a b) →
      (∀ i, ∀ x ∈ Set.Icc (a i) (b i), ∃ l ∈ Set.Icc (0 : ℝ) 1,
        (x = a i → l = 0) ∧ (x = b i → l = 1) ∧ ∀ s ∈ intervalBox a b,
          ¬ ContinuousWithinAt (u i) (intervalBox a b) (Function.update s i x) →
          u i (Function.update s i x) ≤
            l * Filter.liminf (fun y => u i (Function.update s i y))
                (nhdsWithin x (Set.Iio x)) +
              (1 - l) * Filter.liminf (fun y => u i (Function.update s i y))
                (nhdsWithin x (Set.Ioi x))) →
      ∃ σ : ∀ i, ProbabilityMeasure (Set.Icc (a i) (b i)),
        IsMixedNash (S := fun i => Set.Icc (a i) (b i)) (fun i s => u i fun j => (s j : ℝ)) σ)

/-- Player i can secure α at s: some x ∈ K i has α ≤ u i (update t i x) for all t ∈ ∏ K j in a
neighborhood of s. Reny (1999), https://doi.org/10.1111/1468-0262.00069 -/
def CanSecure {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ) (i : ι) (α : ℝ) (s : ∀ i, E i) : Prop :=
  ∃ x ∈ K i, Filter.Eventually (fun t => α ≤ u i (Function.update t i x))
    (nhdsWithin s (Set.univ.pi K))

/-- The closure of the payoff graph {(s, (u i s) i) | s ∈ ∏ K j} within the feasible
profiles, i.e. closure ∩ ((∏ K j) × ℝ^n). Reny (1999),
https://doi.org/10.1111/1468-0262.00069 -/
def payoffGraphClosure {ι : Type*} {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ) : Set ((∀ i, E i) × (ι → ℝ)) :=
  closure {p | p.1 ∈ Set.univ.pi K ∧ p.2 = fun i => u i p.1} ∩ {p | p.1 ∈ Set.univ.pi K}

/-- Better-reply security: whenever (s, v) lies in the closed payoff graph and s is not a Nash
equilibrium, some player i can secure a payoff α > v i at s. Reny (1999),
https://doi.org/10.1111/1468-0262.00069 -/
def IsBetterReplySecure {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ) : Prop :=
  ∀ s v, (s, v) ∈ payoffGraphClosure K u → ¬ IsPureNashOn K u s →
    ∃ i α, v i < α ∧ CanSecure K u i α s

/-- Payoff security: for all s ∈ ∏ K j, ε > 0 and i, player i can secure u i s - ε at s.
Reny (1999), https://doi.org/10.1111/1468-0262.00069 -/
def IsPayoffSecure {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ) : Prop :=
  ∀ s ∈ Set.univ.pi K, ∀ ε > 0, ∀ i, CanSecure K u i (u i s - ε) s

/-- Reciprocal upper semicontinuity: (s, v) in the closed payoff graph with u i s ≤ v i for all
i forces u i s = v i for all i. Reny (1999), https://doi.org/10.1111/1468-0262.00069 -/
def IsReciprocallyUSC {ι : Type*} {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ) : Prop :=
  ∀ s v, (s, v) ∈ payoffGraphClosure K u → (∀ i, u i s ≤ v i) → ∀ i, u i s = v i

/-- **Reny's theorem.** (1) Compact convex strategy sets in Hausdorff topological vector spaces,
bounded own-quasiconcave payoffs and better-reply security give a pure Nash equilibrium.
(2) Payoff security and reciprocal upper semicontinuity imply better-reply security. (3) For
compact Hausdorff S i and bounded Borel measurable u i, better-reply security of the mixed
extension gives a mixed Nash equilibrium. Reny (1999), https://doi.org/10.1111/1468-0262.00069 -/
theorem_wanted reny_better_reply_secure_equilibrium_existence
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, T2Space (E i)]
    (S : ι → Type*) [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, T2Space (S i)] [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, BorelSpace (S i)] :
    (∀ (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ),
      (∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧ Convex ℝ (K i)) →
      (∀ i, ∃ M, ∀ s ∈ Set.univ.pi K, |u i s| ≤ M) → IsQuasiconcaveInOwn K u →
      IsBetterReplySecure K u → ∃ s, IsPureNashOn K u s) ∧
    (∀ (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ),
      IsPayoffSecure K u → IsReciprocallyUSC K u → IsBetterReplySecure K u) ∧
    (∀ u : ι → (∀ i, S i) → ℝ, (∀ i, ∃ M, ∀ s, |u i s| ≤ M) →
      (∀ i, Measurable (fun s : BorelProfile S => u i s)) →
      IsBetterReplySecure (E := fun i => ProbabilityMeasure (S i))
        (fun i => {τ | (τ : Measure (S i)).Regular})
        (fun i σ => mixedPayoff u (fun j => (σ j : Measure (S j))) i) →
      ∃ σ : ∀ i, ProbabilityMeasure (S i), IsMixedNash u σ)

/-- Order upper semicontinuity on a complete lattice: for every nonempty chain C and ε > 0,
eventually along C upward f x ≤ f (sSup C) + ε, and eventually downward f x ≤ f (sInf C) + ε.
Milgrom–Roberts (1990), https://doi.org/10.2307/2938316 -/
def IsOrderUSC {L : Type*} [CompleteLattice L] (f : L → ℝ) : Prop :=
  ∀ C : Set L, IsChain (· ≤ ·) C → C.Nonempty → ∀ ε > 0,
    (∃ c ∈ C, ∀ x ∈ C, c ≤ x → f x ≤ f (sSup C) + ε) ∧
    (∃ c ∈ C, ∀ x ∈ C, x ≤ c → f x ≤ f (sInf C) + ε)

/-- Order continuity: both f and -f are order upper semicontinuous. Milgrom–Roberts (1990),
https://doi.org/10.2307/2938316 -/
def IsOrderContinuous {L : Type*} [CompleteLattice L] (f : L → ℝ) : Prop :=
  IsOrderUSC f ∧ IsOrderUSC fun x => -f x

/-- Supermodular game: each u i is bounded above, order usc in s i, order continuous in s -i,
supermodular in s i (u(x) + u(y) ≤ u(x ⊔ y) + u(x ⊓ y)) and has increasing differences.
Milgrom–Roberts (1990), https://doi.org/10.2307/2938316 -/
def IsSupermodularGame {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, CompleteLattice (S i)] (u : ι → (∀ i, S i) → ℝ) : Prop :=
  ∀ i, BddAbove (Set.range (u i)) ∧
    (∀ s : ∀ j, S j, IsOrderUSC fun x => u i (Function.update s i x)) ∧
    (∀ x : S i, IsOrderContinuous fun t : (∀ j, S j) => u i (Function.update t i x)) ∧
    (∀ s : ∀ j, S j, ∀ x y : S i,
      u i (Function.update s i x) + u i (Function.update s i y) ≤
        u i (Function.update s i (x ⊔ y)) + u i (Function.update s i (x ⊓ y))) ∧
    (∀ s t : ∀ j, S j, (∀ j, j ≠ i → s j ≤ t j) → ∀ x x' : S i, x ≤ x' →
      u i (Function.update s i x') - u i (Function.update s i x) ≤
        u i (Function.update t i x') - u i (Function.update t i x))

/-- x is strictly dominated relative to the product set ∏ T j: some x' has
u i (update t i x) < u i (update t i x') for all t with t j ∈ T j for j ≠ i.
Milgrom–Roberts (1990), https://doi.org/10.2307/2938316 -/
def IsStrictlyDominatedRel {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (u : ι → (∀ i, S i) → ℝ) (T : ∀ i, Set (S i)) (i : ι) (x : S i) : Prop :=
  ∃ x' : S i, ∀ t : ∀ j, S j, (∀ j, j ≠ i → t j ∈ T j) →
    u i (Function.update t i x) < u i (Function.update t i x')

/-- The sets T⁰ = S and T^(k+1) j = {x ∈ T^k j | x not strictly dominated relative to T^k}.
Milgrom–Roberts (1990), https://doi.org/10.2307/2938316 -/
def iteratedUndominated {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (u : ι → (∀ i, S i) → ℝ) : ℕ → ∀ i, Set (S i)
  | 0 => fun _ => Set.univ
  | k + 1 => fun i => {x | x ∈ iteratedUndominated u k i ∧
      ¬ IsStrictlyDominatedRel u (iteratedUndominated u k) i x}

/-- The serially undominated profiles T^∞ = ⋂ k, ∏ i, T^k i. Milgrom–Roberts (1990),
https://doi.org/10.2307/2938316 -/
def serialUndominated {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (u : ι → (∀ i, S i) → ℝ) : Set (∀ i, S i) :=
  {s | ∀ k i, s i ∈ iteratedUndominated u k i}

/-- A finitely supported correlated equilibrium: weights w > 0 on F summing to 1 with
∑ w s u i (update s i (δ (s i))) ≤ ∑ w s u i s for every i and every δ : S i → S i.
Milgrom–Roberts (1990), https://doi.org/10.2307/2938316 -/
def IsCorrelatedEquilibriumFin {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (u : ι → (∀ i, S i) → ℝ) (F : Finset (∀ i, S i)) (w : (∀ i, S i) → ℝ) : Prop :=
  (∀ s ∈ F, 0 < w s) ∧ ∑ s ∈ F, w s = 1 ∧ ∀ i (δ : S i → S i),
    ∑ s ∈ F, w s * u i (Function.update s i (δ (s i))) ≤ ∑ s ∈ F, w s * u i s

/-- A finitely supported mixed equilibrium: p j > 0 on F j summing to 1 and, for the product
distribution, E[u i (update s i x)] ≤ E[u i s] for every i and x. Milgrom–Roberts (1990),
https://doi.org/10.2307/2938316 -/
def IsMixedNashFin {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    (u : ι → (∀ i, S i) → ℝ) (F : ∀ i, Finset (S i)) (p : ∀ i, S i → ℝ) : Prop :=
  (∀ j, ∀ x ∈ F j, 0 < p j x) ∧ (∀ j, ∑ x ∈ F j, p j x = 1) ∧ ∀ i (x : S i),
    ∑ s ∈ Fintype.piFinset F, (∏ j, p j (s j)) * u i (Function.update s i x) ≤
      ∑ s ∈ Fintype.piFinset F, (∏ j, p j (s j)) * u i s

/-- Adaptive dynamics: for every T there is T' such that for t ≥ T' no s i (t) is strictly
dominated relative to the order interval spanned by {s τ | T ≤ τ < t}. Milgrom–Roberts (1990),
https://doi.org/10.2307/2938316 -/
def IsAdaptive {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, CompleteLattice (S i)]
    (u : ι → (∀ i, S i) → ℝ) (x : ℕ → ∀ i, S i) : Prop :=
  ∀ T : ℕ, ∃ T' : ℕ, ∀ t ≥ T', ∀ i, ¬ IsStrictlyDominatedRel u
    (fun j => Set.Icc (sInf ((fun τ => x τ j) '' Set.Ico T t))
      (sSup ((fun τ => x τ j) '' Set.Ico T t))) i (x t i)

/-- A best-response set ∏ R i: every x ∈ R i maximizes ∫ u i (update s i ·) dν for a
probability belief ν on ∏ S j giving (outer) probability one to {s | s j ∈ R j for j ≠ i}, among
deviations y with integrable payoff, the payoff of x being integrable. Milgrom–Roberts (1990),
https://doi.org/10.2307/2938316 -/
def IsBestResponseSet {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)] (u : ι → (∀ i, S i) → ℝ) (R : ∀ i, Set (S i)) : Prop :=
  ∀ i, ∀ x ∈ R i, ∃ ν : ProbabilityMeasure (∀ j, S j),
    (ν : Measure (∀ j, S j)) {s | ∀ j, j ≠ i → s j ∈ R j} = 1 ∧
    Integrable (fun s => u i (Function.update s i x)) (ν : Measure (∀ j, S j)) ∧
    ∀ y : S i, Integrable (fun s => u i (Function.update s i y)) (ν : Measure (∀ j, S j)) →
      integral (ν : Measure (∀ j, S j)) (fun s => u i (Function.update s i y)) ≤
        integral (ν : Measure (∀ j, S j)) (fun s => u i (Function.update s i x))

/-- s is rationalizable: s i ∈ R i for all i for some best-response set R.
Milgrom–Roberts (1990), https://doi.org/10.2307/2938316 -/
def IsRationalizable {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    (u : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) : Prop :=
  ∃ R, IsBestResponseSet u R ∧ ∀ i, s i ∈ R i

/-- Correlated equilibrium μ: a probability measure on ∏ S i under which every u i is
integrable, with ∫ u i (update s i (δ (s i))) dμ ≤ ∫ u i s dμ for every i and measurable
δ : S i → S i with integrable deviation payoff. Milgrom–Roberts (1990),
https://doi.org/10.2307/2938316 -/
def IsCorrelatedEquilibriumMeas {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)] (u : ι → (∀ i, S i) → ℝ) (μ : Measure (∀ i, S i)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ i, Integrable (u i) μ) ∧ ∀ i (δ : S i → S i), Measurable δ →
    Integrable (fun s => u i (Function.update s i (δ (s i)))) μ →
      integral μ (fun s => u i (Function.update s i (δ (s i)))) ≤ integral μ (fun s => u i s)

/-- Mixed Nash equilibrium σ with product μ = σ 1 ⊗ ⋯ ⊗ σ n: every u i is μ-integrable and
∫ u i (update s i x) dμ ≤ ∫ u i s dμ for every i and x with integrable deviation payoff.
Milgrom–Roberts (1990), https://doi.org/10.2307/2938316 -/
def IsMixedNashMeas {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)] (u : ι → (∀ i, S i) → ℝ)
    (σ : ∀ i, ProbabilityMeasure (S i)) : Prop :=
  (∀ i, Integrable (u i) (Measure.pi fun j => (σ j : Measure (S j)))) ∧
    ∀ i (x : S i), Integrable (fun s => u i (Function.update s i x))
        (Measure.pi fun j => (σ j : Measure (S j))) →
      integral (Measure.pi fun j => (σ j : Measure (S j)))
          (fun s => u i (Function.update s i x)) ≤
        integral (Measure.pi fun j => (σ j : Measure (S j))) (fun s => u i s)

/-- **Milgrom–Roberts theorem.** In a supermodular game T^∞ has a largest element hi and a
smallest element lo, both pure Nash equilibria; pure equilibria lie in T^∞; rationalizable
profiles (Borel probability beliefs) lie in [lo, hi]; mixed and correlated equilibria, finitely
supported or measure-valued (with measurable lattice operations), put probability one on
[lo, hi]; uniqueness of pure equilibrium,
lo = hi and T^∞ being a singleton are equivalent; adaptive sequences satisfy
lo ≤ liminf ≤ limsup ≤ hi. Milgrom–Roberts (1990), https://doi.org/10.2307/2938316 -/
theorem_wanted milgrom_roberts_supermodular_games
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, CompleteLattice (S i)]
    (u : ι → (∀ i, S i) → ℝ) :
    IsSupermodularGame u → ∃ hi lo : ∀ i, S i,
      IsGreatest (serialUndominated u) hi ∧ IsLeast (serialUndominated u) lo ∧
      IsPureNashOn (fun _ => Set.univ) u hi ∧ IsPureNashOn (fun _ => Set.univ) u lo ∧
      (∀ s, IsPureNashOn (fun _ => Set.univ) u s → s ∈ serialUndominated u) ∧
      (∀ (F : ∀ j, Finset (S j)) (p : ∀ j, S j → ℝ), IsMixedNashFin u F p →
        ∀ j, ∀ x ∈ F j, lo j ≤ x ∧ x ≤ hi j) ∧
      (∀ (F : Finset (∀ j, S j)) (w : (∀ j, S j) → ℝ), IsCorrelatedEquilibriumFin u F w →
        ∀ s ∈ F, lo ≤ s ∧ s ≤ hi) ∧
      (∀ (_ : ∀ i, MeasurableSpace (S i)), (∀ i, MeasurableSingletonClass (S i)) →
        (∀ i (c : S i), Measurable (fun x => x ⊔ c) ∧ Measurable (fun x => x ⊓ c)) →
        (∀ i, Measurable (u i)) →
        (∀ s, IsRationalizable u s → lo ≤ s ∧ s ≤ hi) ∧
        (∀ μ, IsCorrelatedEquilibriumMeas u μ → μ {s | lo ≤ s ∧ s ≤ hi} = 1) ∧
        ∀ σ, IsMixedNashMeas u σ → ∀ i, (σ i : Measure (S i)) (Set.Icc (lo i) (hi i)) = 1) ∧
      ((∃! s, IsPureNashOn (fun _ => Set.univ) u s) ↔ lo = hi) ∧
      (lo = hi ↔ ∃ s, serialUndominated u = {s}) ∧
      ∀ x : ℕ → ∀ i, S i, IsAdaptive u x →
        lo ≤ Filter.liminf x Filter.atTop ∧
          Filter.liminf x Filter.atTop ≤ Filter.limsup x Filter.atTop ∧
          Filter.limsup x Filter.atTop ≤ hi

/-- The own-strategy derivative ∇ i f (x) = fderiv of y ↦ f (update x i y) at x i.
Rosen (1965), https://doi.org/10.2307/1911749 -/
noncomputable def ownFDeriv {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (f : (∀ i, E i) → ℝ) (i : ι) (x : ∀ i, E i) : E i →L[ℝ] ℝ :=
  fderiv ℝ (fun y => f (Function.update x i y)) (x i)

/-- x is an equilibrium point: x ∈ R and φ i (update x i y) ≤ φ i x whenever
update x i y ∈ R. Rosen (1965), https://doi.org/10.2307/1911749 -/
def IsRosenEquilibrium {ι : Type*} [DecidableEq ι] {E : ι → Type*} (R : Set (∀ i, E i))
    (φ : ι → (∀ i, E i) → ℝ) (x : ∀ i, E i) : Prop :=
  x ∈ R ∧ ∀ i (y : E i), Function.update x i y ∈ R → φ i (Function.update x i y) ≤ φ i x

/-- Normalized equilibrium for r: an equilibrium point with multipliers w ≥ 0, w j h j x = 0
and r i ∇ i φ i (x) + ∑ j, w j ∇ i h j (x) = 0 for every i. Rosen (1965),
https://doi.org/10.2307/1911749 -/
def IsNormalizedEquilibrium {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {k : ℕ}
    (R : Set (∀ i, E i)) (φ : ι → (∀ i, E i) → ℝ) (h : Fin k → (∀ i, E i) → ℝ)
    (r : ι → ℝ) (x : ∀ i, E i) : Prop :=
  IsRosenEquilibrium R φ x ∧ ∃ w : Fin k → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j, w j * h j x = 0) ∧
    ∀ i, r i • ownFDeriv (φ i) i x + ∑ j, w j • ownFDeriv (h j) i x = 0

/-- Diagonal strict concavity: for distinct x, y ∈ R,
∑ i r i ∇ i φ i (x) (y i - x i) + ∑ i r i ∇ i φ i (y) (x i - y i) > 0. Rosen (1965),
https://doi.org/10.2307/1911749 -/
def IsDiagonallyStrictlyConcave {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (R : Set (∀ i, E i))
    (φ : ι → (∀ i, E i) → ℝ) (r : ι → ℝ) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, x ≠ y → 0 < ∑ i, r i * ownFDeriv (φ i) i x (y i - x i) +
    ∑ i, r i * ownFDeriv (φ i) i y (x i - y i)

/-- **Rosen's theorem.** For a nonempty compact convex R ⊆ ∏ ℝ^(m i), an open convex U ⊇ ∏ j pr j R,
and φ i continuous on U and concave in x i on U: (1) an equilibrium point exists; under
R = {h j ≥ 0} with concave C¹ h j, Slater's condition and continuous own derivatives: (2) a
normalized equilibrium exists for every r > 0; (3) diagonal strict concavity for r makes it
unique; (5) with uncoupled constraints every equilibrium is normalized for every r and diagonal
strict concavity gives a unique equilibrium. (4) If φ i are C² and the symmetric part of the
pseudogradient Jacobian is negative definite on R, i.e. D (z ↦ g(z, r) w)(x) w < 0 for w ≠ 0,
then diagonal strict concavity holds. Rosen (1965), https://doi.org/10.2307/1911749 -/
theorem_wanted rosen_concave_game_existence_uniqueness
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (R U : Set (∀ i, EuclideanSpace ℝ (Fin (m i))))
    (φ : ι → (∀ i, EuclideanSpace ℝ (Fin (m i))) → ℝ) :
    R.Nonempty → IsCompact R → Convex ℝ R → IsOpen U → Convex ℝ U →
    Set.univ.pi (fun j => (fun x : ∀ i, EuclideanSpace ℝ (Fin (m i)) => x j) '' R) ⊆ U →
    (∀ i, ContinuousOn (φ i) U) →
    (∀ i, ∀ x ∈ U, ConcaveOn ℝ {y | Function.update x i y ∈ U}
      (fun y => φ i (Function.update x i y))) →
    (∃ x, IsRosenEquilibrium R φ x) ∧
    ((∀ i, ContDiffOn ℝ 2 (φ i) U) → ∀ r : ι → ℝ, (∀ i, 0 < r i) →
      (∀ x ∈ R, ∀ w : ∀ i, EuclideanSpace ℝ (Fin (m i)), w ≠ 0 →
        fderiv ℝ (fun z => ∑ i, r i * ownFDeriv (φ i) i z (w i)) x w < 0) →
      IsDiagonallyStrictlyConcave R φ r) ∧
    ∀ (k : ℕ) (h : Fin k → (∀ i, EuclideanSpace ℝ (Fin (m i))) → ℝ),
      R = {x | ∀ j, 0 ≤ h j x} → (∀ j, ConcaveOn ℝ Set.univ (h j)) →
      (∀ j, ContDiff ℝ 1 (h j)) → (∃ x, ∀ j, 0 < h j x) →
      (∀ i, ∀ x ∈ U, DifferentiableAt ℝ (fun y => φ i (Function.update x i y)) (x i)) →
      (∀ i, ContinuousOn (fun x => ownFDeriv (φ i) i x) U) →
      (∀ r : ι → ℝ, (∀ i, 0 < r i) → ∃ x, IsNormalizedEquilibrium R φ h r x) ∧
      (∀ r : ι → ℝ, (∀ i, 0 < r i) → IsDiagonallyStrictlyConcave R φ r →
        ∀ x y, IsNormalizedEquilibrium R φ h r x → IsNormalizedEquilibrium R φ h r y →
          x = y) ∧
      ((∃ o : Fin k → ι, ∀ j, ∀ x y : ∀ i, EuclideanSpace ℝ (Fin (m i)),
          x (o j) = y (o j) → h j x = h j y) →
        (∀ x, IsRosenEquilibrium R φ x → ∀ r : ι → ℝ, (∀ i, 0 < r i) →
          IsNormalizedEquilibrium R φ h r x) ∧
        ∀ r : ι → ℝ, (∀ i, 0 < r i) → IsDiagonallyStrictlyConcave R φ r →
          ∃! x, IsRosenEquilibrium R φ x)

end WantedExt.GameTheory.ContinuousDiscontinuousSupermodularGamesWanted
