/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Subjective expected utility and ambiguity preferences

Savage, Anscombe–Aumann, Schmeidler (Choquet), Gilboa–Schmeidler (maxmin),
Maccheroni–Marinacci–Rustichini (variational) and Tversky–Kahneman / Wakker–Tversky
(cumulative prospect theory) representation theorems.

## References

* P. C. Fishburn, Subjective expected utility: a review of normative theories (1981),
  https://doi.org/10.1007/bf00134215 (on L. J. Savage, The Foundations of Statistics, 1954)
* F. J. Anscombe, R. J. Aumann (1963), https://doi.org/10.1214/aoms/1177704255
* D. Schmeidler (1989), https://doi.org/10.2307/1911053
* I. Gilboa, D. Schmeidler (1989), https://doi.org/10.1016/0304-4068(89)90018-9
* F. Maccheroni, M. Marinacci, A. Rustichini (2006),
  https://doi.org/10.1111/j.1468-0262.2006.00716.x
* A. Tversky, D. Kahneman (1992), https://doi.org/10.1007/bf00122574
* P. Wakker, A. Tversky (1993), https://doi.org/10.1007/bf01065812
-/

@[expose] public section

namespace WantedExt.Economics.SubjectiveAmbiguityPreferencesWanted

open MeasureTheory

/-- `R` is a *weak order on* `D`: complete and transitive on elements of `D`.
See https://doi.org/10.1007/bf00134215. -/
def IsWeakOrderOn {A : Type*} (D : Set A) (R : A → A → Prop) : Prop :=
  (∀ f ∈ D, ∀ g ∈ D, R f g ∨ R g f) ∧
    ∀ f ∈ D, ∀ g ∈ D, ∀ h ∈ D, R f g → R g h → R f h

/-- The asymmetric part of `R`: `R f g ∧ ¬ R g f`. See https://doi.org/10.1007/bf00134215. -/
def StrictPref {A : Type*} (R : A → A → Prop) (f g : A) : Prop :=
  R f g ∧ ¬ R g f

/-- The symmetric part of `R`: `R f g ∧ R g f`. See https://doi.org/10.1007/bf00134215. -/
def Indiff {A : Type*} (R : A → A → Prop) (f g : A) : Prop :=
  R f g ∧ R g f

/-! ### Savage model -/

open Classical in
/-- The Savage act `f_A g`: equal to `f` on the event `A` and to `g` off `A`.
See https://doi.org/10.1007/bf00134215. -/
noncomputable def splice {S X : Type*} (A : Set S) (f g : S → X) : S → X :=
  fun s => if s ∈ A then f s else g s

/-- Conditional preference: `f ≿_A g` iff `f_A h ≿ g_A h` for every act `h`.
See https://doi.org/10.1007/bf00134215. -/
def CondPref {S X : Type*} (R : (S → X) → (S → X) → Prop) (A : Set S) (f g : S → X) :
    Prop :=
  ∀ h : S → X, R (splice A f h) (splice A g h)

/-- An event `A` is *null* if `f ∼_A g` for all acts `f g`.
See https://doi.org/10.1007/bf00134215. -/
def IsNullEvent {S X : Type*} (R : (S → X) → (S → X) → Prop) (A : Set S) : Prop :=
  ∀ f g : S → X, CondPref R A f g ∧ CondPref R A g f

/-- `P` is a *finitely additive probability on* `ev`: nonnegative on `ev`, `P univ = 1`, and
`P (A ∪ B) = P A + P B` for disjoint `A B ∈ ev`. It is used only for an algebra `ev`
(every theorem below assumes `IsAlgebra ev`, or takes `ev = Set.univ`), so that `∅ ∈ ev`,
`P ∅ = 0` and `P ≤ 1` on `ev`; values off `ev` are irrelevant.
See https://doi.org/10.1214/aoms/1177704255. -/
def IsFAProb {S : Type*} (ev : Set (Set S)) (P : Set S → ℝ) : Prop :=
  (∀ A ∈ ev, 0 ≤ P A) ∧ P Set.univ = 1 ∧
    ∀ A ∈ ev, ∀ B ∈ ev, Disjoint A B → P (A ∪ B) = P A + P B

/-- `μ` is *convex-ranged*: for every event `A` and `a ∈ [0,1]` some `B ⊆ A` has
`μ B = a * μ A`. See https://doi.org/10.1007/bf00134215. -/
def IsConvexRanged {S : Type*} (μ : Set S → ℝ) : Prop :=
  ∀ A : Set S, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∃ B ⊆ A, μ B = a * μ A

/-- Integral of a finite-range `φ`: the finite sum `∑_{c ∈ φ(S)} c * P {s | φ s = c}`, written
as a finitary sum over all `c : ℝ`. For `c ∉ φ(S)` the level set is empty and `P ∅ = 0` for a
finitely additive probability on an algebra, so only the finitely many values of `φ` count.
See https://doi.org/10.1214/aoms/1177704255. -/
noncomputable def simpleIntegral {S : Type*} (P : Set S → ℝ) (φ : S → ℝ) : ℝ :=
  ∑ᶠ c : ℝ, c * P (φ ⁻¹' {c})

/-- Integral of a bounded `φ` against a finitely additive probability on all subsets: the
supremum of integrals of finite-range `ψ ≤ φ`. For bounded `φ` this equals the uniform limit
of integrals of simple approximations used by Savage. See https://doi.org/10.1007/bf00134215. -/
noncomputable def boundedIntegral {S : Type*} (μ : Set S → ℝ) (φ : S → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ ψ : S → ℝ, (Set.range ψ).Finite ∧ (∀ s, ψ s ≤ φ s) ∧
    r = simpleIntegral μ ψ}

/-- Savage's postulates P1–P7 on a relation over acts `S → X`; `x` also denotes the constant
act `fun _ => x`. See https://doi.org/10.1007/bf00134215. -/
structure SavageAxioms {S X : Type*} (R : (S → X) → (S → X) → Prop) : Prop where
  /-- P1: weak order. -/
  p1 : IsWeakOrderOn Set.univ R
  /-- P2: sure-thing principle. -/
  p2 : ∀ (f g h h' : S → X) (A : Set S),
    R (splice A f h) (splice A g h) ↔ R (splice A f h') (splice A g h')
  /-- P3: conditional ranking of consequences on non-null events. -/
  p3 : ∀ A : Set S, ¬ IsNullEvent R A → ∀ x y : X,
    (CondPref R A (fun _ => x) (fun _ => y) ↔ R (fun _ => x) (fun _ => y))
  /-- P4: comparative likelihood does not depend on the stakes. -/
  p4 : ∀ (A B : Set S) (x y x' y' : X),
    StrictPref R (fun _ => x) (fun _ => y) → StrictPref R (fun _ => x') (fun _ => y') →
    (R (splice A (fun _ => x) (fun _ => y)) (splice B (fun _ => x) (fun _ => y)) ↔
      R (splice A (fun _ => x') (fun _ => y')) (splice B (fun _ => x') (fun _ => y')))
  /-- P5: nondegeneracy. -/
  p5 : ∃ x y : X, StrictPref R (fun _ => x) (fun _ => y)
  /-- P6: small-event continuity. -/
  p6 : ∀ f g : S → X, StrictPref R f g → ∀ x : X, ∃ (n : ℕ) (A : Fin n → Set S),
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (⋃ i, A i) = Set.univ ∧
    ∀ i, StrictPref R (splice (A i) (fun _ => x) f) g ∧
      StrictPref R f (splice (A i) (fun _ => x) g)
  /-- P7: dominance on events. -/
  p7 : ∀ (A : Set S) (f g : S → X),
    ((∀ s ∈ A, CondPref R A f (fun _ => g s)) → CondPref R A f g) ∧
    ((∀ s ∈ A, CondPref R A (fun _ => g s) f) → CondPref R A g f)

/-- `(u, μ)` is a subjective expected utility representation of `R`: `u` is bounded, `μ` is a
finitely additive probability on all subsets, and `f ≿ g ↔ ∫ u ∘ g dμ ≤ ∫ u ∘ f dμ`.
See https://doi.org/10.1007/bf00134215. -/
def IsSEURep {S X : Type*} (R : (S → X) → (S → X) → Prop) (u : X → ℝ) (μ : Set S → ℝ) :
    Prop :=
  BddAbove (Set.range u) ∧ BddBelow (Set.range u) ∧ IsFAProb Set.univ μ ∧
    ∀ f g : S → X, R f g ↔ boundedIntegral μ (u ∘ g) ≤ boundedIntegral μ (u ∘ f)

/-- Savage's representation class: a subjective expected utility representation `(u, μ)`
with `μ` convex-ranged and `u` nonconstant. See https://doi.org/10.1007/bf00134215. -/
def IsSavageRep {S X : Type*} (R : (S → X) → (S → X) → Prop) (u : X → ℝ) (μ : Set S → ℝ) :
    Prop :=
  IsSEURep R u μ ∧ IsConvexRanged μ ∧ ∃ x y : X, u x ≠ u y

/-- **Savage's subjective expected utility theorem** (Savage 1954). P1–P7 hold iff there is
a subjective expected utility representation `(u, μ)` with `μ` convex-ranged and `u` bounded
and nonconstant; then `μ` is unique, `u` is unique up to `a * u + b` with `a > 0`, and `A` is
null iff `μ A = 0`. See https://doi.org/10.1007/bf00134215. -/
theorem_wanted savage_subjective_expected_utility {S X : Type*} [Nonempty S] [Nonempty X]
    (R : (S → X) → (S → X) → Prop) :
    (SavageAxioms R ↔ ∃ (u : X → ℝ) (μ : Set S → ℝ), IsSavageRep R u μ) ∧
      ∀ (u : X → ℝ) (μ : Set S → ℝ), IsSavageRep R u μ →
        (∀ (u' : X → ℝ) (μ' : Set S → ℝ), IsSavageRep R u' μ' →
          μ' = μ ∧ ∃ a b : ℝ, 0 < a ∧ ∀ x, u' x = a * u x + b) ∧
        ∀ A : Set S, IsNullEvent R A ↔ μ A = 0

/-! ### Anscombe–Aumann model -/

/-- `ev` is an algebra of subsets of `S`. See https://doi.org/10.1214/aoms/1177704255. -/
def IsAlgebra {S : Type*} (ev : Set (Set S)) : Prop :=
  Set.univ ∈ ev ∧ (∀ A ∈ ev, Aᶜ ∈ ev) ∧ ∀ A ∈ ev, ∀ B ∈ ev, A ∪ B ∈ ev

/-- `p` is a simple lottery: nonnegative, finite support, total mass `1`.
See https://doi.org/10.1214/aoms/1177704255. -/
def IsSimpleLottery {X : Type*} (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∃ t : Finset X, (∀ x ∉ t, p x = 0) ∧ ∑ x ∈ t, p x = 1

/-- An Anscombe–Aumann act: lottery-valued, finitely many values, each preimage in `ev`.
See https://doi.org/10.1214/aoms/1177704255. -/
def IsAAAct {S X : Type*} (ev : Set (Set S)) (f : S → X → ℝ) : Prop :=
  (∀ s, IsSimpleLottery (f s)) ∧ (Set.range f).Finite ∧ ∀ p : X → ℝ, f ⁻¹' {p} ∈ ev

/-- The set of Anscombe–Aumann acts. See https://doi.org/10.1214/aoms/1177704255. -/
def AAActs {S X : Type*} (ev : Set (Set S)) : Set (S → X → ℝ) :=
  {f | IsAAAct ev f}

/-- Statewise mixture `a f + (1 - a) g` of acts.
See https://doi.org/10.1214/aoms/1177704255. -/
def mixAct {S X : Type*} (a : ℝ) (f g : S → X → ℝ) : S → X → ℝ :=
  fun s x => a * f s x + (1 - a) * g s x

/-- `U` is a nonconstant affine utility on simple lotteries.
See https://doi.org/10.1214/aoms/1177704255. -/
def IsNonconstantAffine {X : Type*} (U : (X → ℝ) → ℝ) : Prop :=
  (∀ p q : X → ℝ, IsSimpleLottery p → IsSimpleLottery q → ∀ a ∈ Set.Icc (0 : ℝ) 1,
    U (fun x => a * p x + (1 - a) * q x) = a * U p + (1 - a) * U q) ∧
  ∃ p q : X → ℝ, IsSimpleLottery p ∧ IsSimpleLottery q ∧ U p ≠ U q

/-- `U'` is a positive affine transformation of `U` on simple lotteries.
See https://doi.org/10.1214/aoms/1177704255. -/
def PosAffineEquiv {X : Type*} (U U' : (X → ℝ) → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ p : X → ℝ, IsSimpleLottery p → U' p = a * U p + b

open Classical in
/-- Extension by zero of a set function on `ev` to all subsets.
See https://doi.org/10.1016/0304-4068(89)90018-9. -/
noncomputable def extendToSets {S : Type*} {ev : Set (Set S)} (P : ev → ℝ) : Set S → ℝ :=
  fun A => if h : A ∈ ev then P ⟨A, h⟩ else 0

/-- `Δ(Σ)`: finitely additive probabilities on `ev`, as functions on `ev`; the product
topology on `ev → ℝ` is the weak* topology. See https://doi.org/10.1016/0304-4068(89)90018-9. -/
def FAProbs {S : Type*} (ev : Set (Set S)) : Set (ev → ℝ) :=
  {P | IsFAProb ev (extendToSets P)}

/-- `∫ φ dP` for `P ∈ Δ(Σ)` and simple `φ`. See https://doi.org/10.1214/aoms/1177704255. -/
noncomputable def aaIntegral {S : Type*} {ev : Set (Set S)} (P : ev → ℝ) (φ : S → ℝ) : ℝ :=
  simpleIntegral (extendToSets P) φ

/-- Monotonicity: statewise weak preference of constant acts implies `f ≿ g`.
See https://doi.org/10.1214/aoms/1177704255. -/
def Monotonicity {S X : Type*} (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop) :
    Prop :=
  ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev, (∀ s, R (fun _ => f s) (fun _ => g s)) → R f g

/-- Archimedean continuity. See https://doi.org/10.1214/aoms/1177704255. -/
def ArchimedeanContinuity {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev, ∀ h ∈ AAActs ev,
    StrictPref R f g → StrictPref R g h → ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
      StrictPref R (mixAct a f h) g ∧ StrictPref R g (mixAct b f h)

/-- Nondegeneracy: some act is strictly preferred to another.
See https://doi.org/10.1214/aoms/1177704255. -/
def Nondegenerate {S X : Type*} (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop) :
    Prop :=
  ∃ f ∈ AAActs ev, ∃ g ∈ AAActs ev, StrictPref R f g

/-- Uncertainty aversion: `f ∼ g` and `a ∈ (0,1)` imply `a f + (1 - a) g ≿ f`.
See https://doi.org/10.1016/0304-4068(89)90018-9. -/
def UncertaintyAversion {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev, Indiff R f g → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
    R (mixAct a f g) f

/-- Independence: `f ≿ g ↔ a f + (1 - a) h ≿ a g + (1 - a) h` for `a ∈ (0,1]`.
See https://doi.org/10.1214/aoms/1177704255. -/
def Independence {S X : Type*} (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop) :
    Prop :=
  ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev, ∀ h ∈ AAActs ev, ∀ a ∈ Set.Ioc (0 : ℝ) 1,
    (R f g ↔ R (mixAct a f h) (mixAct a g h))

/-- `(U, P)` is an Anscombe–Aumann SEU representation on acts.
See https://doi.org/10.1214/aoms/1177704255. -/
def IsAASEURep {S X : Type*} (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop)
    (U : (X → ℝ) → ℝ) (P : ev → ℝ) : Prop :=
  IsNonconstantAffine U ∧ P ∈ FAProbs ev ∧ ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev,
    (R f g ↔ aaIntegral P (fun s => U (g s)) ≤ aaIntegral P (fun s => U (f s)))

/-- **Anscombe–Aumann subjective expected utility theorem** (1963; standard form on an
algebra). Weak order, independence, Archimedean continuity, monotonicity and nondegeneracy
hold iff there is a representation `(U, P)`; then `P` is unique and `U` unique up to positive
affine transformation. See https://doi.org/10.1214/aoms/1177704255. -/
theorem_wanted anscombe_aumann_subjective_expected_utility {S X : Type*} [Nonempty S]
    [Nonempty X] (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop) :
    IsAlgebra ev →
    ((IsWeakOrderOn (AAActs ev) R ∧ Independence ev R ∧ ArchimedeanContinuity ev R ∧
        Monotonicity ev R ∧ Nondegenerate ev R) ↔
      ∃ (U : (X → ℝ) → ℝ) (P : ev → ℝ), IsAASEURep ev R U P) ∧
    ∀ (U U' : (X → ℝ) → ℝ) (P P' : ev → ℝ), IsAASEURep ev R U P → IsAASEURep ev R U' P' →
      P' = P ∧ PosAffineEquiv U U'

/-! ### Choquet expected utility -/

/-- `ν` (on `ev`, extended by zero) is a capacity: `ν ∅ = 0`, `ν univ = 1`, monotone on `ev`.
See https://doi.org/10.2307/1911053. -/
def IsCapacity {S : Type*} {ev : Set (Set S)} (ν : ev → ℝ) : Prop :=
  extendToSets ν ∅ = 0 ∧ extendToSets ν Set.univ = 1 ∧
    ∀ A ∈ ev, ∀ B ∈ ev, A ⊆ B → extendToSets ν A ≤ extendToSets ν B

/-- `ν` is a convex capacity: `ν (A ∪ B) + ν (A ∩ B) ≥ ν A + ν B` on `ev`.
See https://doi.org/10.2307/1911053. -/
def IsConvexCapacity {S : Type*} {ev : Set (Set S)} (ν : ev → ℝ) : Prop :=
  ∀ A ∈ ev, ∀ B ∈ ev, extendToSets ν A + extendToSets ν B ≤
    extendToSets ν (A ∪ B) + extendToSets ν (A ∩ B)

/-- Choquet integral `∫₀^∞ ν {φ ≥ t} dt + ∫_{-∞}^0 (ν {φ ≥ t} - 1) dt`.
See https://doi.org/10.2307/1911053. -/
noncomputable def choquetIntegral {S : Type*} (ν : Set S → ℝ) (φ : S → ℝ) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), ν {s | t ≤ φ s}) + ∫ t in Set.Iic (0 : ℝ), (ν {s | t ≤ φ s} - 1)

/-- Acts `f g` are comonotonic: no `s t` with `f s ≻ f t` and `g t ≻ g s` (constant acts).
See https://doi.org/10.2307/1911053. -/
def ComonotonicActs {S X : Type*} (R : (S → X → ℝ) → (S → X → ℝ) → Prop)
    (f g : S → X → ℝ) : Prop :=
  ¬ ∃ s t : S, StrictPref R (fun _ => f s) (fun _ => f t) ∧
    StrictPref R (fun _ => g t) (fun _ => g s)

/-- Comonotonic independence. See https://doi.org/10.2307/1911053. -/
def ComonotonicIndependence {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev, ∀ h ∈ AAActs ev, ComonotonicActs R f g →
    ComonotonicActs R g h → ComonotonicActs R f h → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      StrictPref R f g → StrictPref R (mixAct a f h) (mixAct a g h)

/-- `(U, ν)` is a Choquet expected utility representation.
See https://doi.org/10.2307/1911053. -/
def IsChoquetRep {S X : Type*} (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop)
    (U : (X → ℝ) → ℝ) (ν : ev → ℝ) : Prop :=
  IsNonconstantAffine U ∧ IsCapacity ν ∧ ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev,
    (R f g ↔ choquetIntegral (extendToSets ν) (fun s => U (g s)) ≤
      choquetIntegral (extendToSets ν) (fun s => U (f s)))

/-- **Schmeidler's Choquet expected utility theorem** (1989). (1) Weak order, comonotonic
independence, Archimedean continuity, monotonicity and nondegeneracy hold iff there is a
Choquet representation `(U, ν)`, with `ν` unique and `U` unique up to positive affine
transformation; (2) then uncertainty aversion holds iff `ν` is convex.
See https://doi.org/10.2307/1911053. -/
theorem_wanted schmeidler_choquet_expected_utility {S X : Type*} [Nonempty S] [Nonempty X]
    (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop) :
    IsAlgebra ev →
    ((IsWeakOrderOn (AAActs ev) R ∧ ComonotonicIndependence ev R ∧
        ArchimedeanContinuity ev R ∧ Monotonicity ev R ∧ Nondegenerate ev R) ↔
      ∃ (U : (X → ℝ) → ℝ) (ν : ev → ℝ), IsChoquetRep ev R U ν) ∧
    (∀ (U U' : (X → ℝ) → ℝ) (ν ν' : ev → ℝ), IsChoquetRep ev R U ν →
      IsChoquetRep ev R U' ν' → ν' = ν ∧ PosAffineEquiv U U') ∧
    ∀ (U : (X → ℝ) → ℝ) (ν : ev → ℝ), IsChoquetRep ev R U ν →
      (UncertaintyAversion ev R ↔ IsConvexCapacity ν)

/-! ### Maxmin expected utility -/

/-- Certainty independence: for constant `h` and `a ∈ (0,1)`,
`f ≻ g ↔ a f + (1 - a) h ≻ a g + (1 - a) h`.
See https://doi.org/10.1016/0304-4068(89)90018-9. -/
def CertaintyIndependence {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev, ∀ p : X → ℝ, IsSimpleLottery p →
    ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      (StrictPref R f g ↔ StrictPref R (mixAct a f (fun _ => p)) (mixAct a g (fun _ => p)))

/-- Maxmin value of an act: the infimum of `∫ U ∘ f dP` over `P ∈ C`. For a nonempty
weak*-compact `C ⊆ Δ(Σ)` (e.g. nonempty and weak*-closed) it is a minimum, attained at some
`P ∈ C`; the maxmin theorem below states this attainment.
See https://doi.org/10.1016/0304-4068(89)90018-9. -/
noncomputable def maxminValue {S X : Type*} {ev : Set (Set S)} (C : Set (ev → ℝ))
    (U : (X → ℝ) → ℝ) (f : S → X → ℝ) : ℝ :=
  sInf ((fun P => aaIntegral P (fun s => U (f s))) '' C)

/-- `(U, C)` is a maxmin representation: `C ⊆ Δ(Σ)` nonempty, convex, weak*-closed.
See https://doi.org/10.1016/0304-4068(89)90018-9. -/
def IsMaxminRep {S X : Type*} (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop)
    (U : (X → ℝ) → ℝ) (C : Set (ev → ℝ)) : Prop :=
  IsNonconstantAffine U ∧ C ⊆ FAProbs ev ∧ C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧
    ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev, (R f g ↔ maxminValue C U g ≤ maxminValue C U f)

/-- **Gilboa–Schmeidler maxmin expected utility theorem** (1989). Weak order, certainty
independence, Archimedean continuity, monotonicity, uncertainty aversion and nondegeneracy
hold iff there is a maxmin representation `(U, C)`; then `C` is unique, `U` is unique up to
positive affine transformation, and each minimum over `C` is attained.
See https://doi.org/10.1016/0304-4068(89)90018-9. -/
theorem_wanted gilboa_schmeidler_maxmin_expected_utility {S X : Type*} [Nonempty S]
    [Nonempty X] (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop) :
    IsAlgebra ev →
    ((IsWeakOrderOn (AAActs ev) R ∧ CertaintyIndependence ev R ∧
        ArchimedeanContinuity ev R ∧ Monotonicity ev R ∧ UncertaintyAversion ev R ∧
        Nondegenerate ev R) ↔
      ∃ (U : (X → ℝ) → ℝ) (C : Set (ev → ℝ)), IsMaxminRep ev R U C) ∧
    (∀ (U U' : (X → ℝ) → ℝ) (C C' : Set (ev → ℝ)), IsMaxminRep ev R U C →
      IsMaxminRep ev R U' C' → C' = C ∧ PosAffineEquiv U U') ∧
    ∀ (U : (X → ℝ) → ℝ) (C : Set (ev → ℝ)), IsMaxminRep ev R U C → ∀ f ∈ AAActs ev,
      IsLeast ((fun P => aaIntegral P (fun s => U (f s))) '' C) (maxminValue C U f)

/-! ### Variational preferences -/

/-- Weak certainty independence. See https://doi.org/10.1111/j.1468-0262.2006.00716.x. -/
def WeakCertaintyIndependence {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev, ∀ p q : X → ℝ, IsSimpleLottery p → IsSimpleLottery q →
    ∀ a ∈ Set.Ioo (0 : ℝ) 1, R (mixAct a f (fun _ => p)) (mixAct a g (fun _ => p)) →
      R (mixAct a f (fun _ => q)) (mixAct a g (fun _ => q))

/-- Mixture continuity: `{a ∈ [0,1] | a f + (1 - a) g ≿ h}` and its dual are closed.
See https://doi.org/10.1111/j.1468-0262.2006.00716.x. -/
def MixtureContinuity {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev, ∀ h ∈ AAActs ev,
    IsClosed {a : ℝ | a ∈ Set.Icc (0 : ℝ) 1 ∧ R (mixAct a f g) h} ∧
    IsClosed {a : ℝ | a ∈ Set.Icc (0 : ℝ) 1 ∧ R h (mixAct a f g)}

/-- Variational value: the infimum of `∫ U ∘ f dP + c P` over `P`, where the cost is `c` on
`dom` and `∞` off `dom`. For a grounded, weak*-lower semicontinuous cost it is a minimum; the
variational theorem below states this attainment.
See https://doi.org/10.1111/j.1468-0262.2006.00716.x. -/
noncomputable def variationalValue {S X : Type*} {ev : Set (Set S)} (dom : Set (ev → ℝ))
    (c : (ev → ℝ) → ℝ) (U : (X → ℝ) → ℝ) (f : S → X → ℝ) : ℝ :=
  sInf ((fun P => aaIntegral P (fun s => U (f s)) + c P) '' dom)

/-- `(U, c)` is a variational representation; the `[0,∞]`-valued cost is encoded by its
effective domain `dom ⊆ Δ(Σ)` and finite values `c`: grounded (`inf = 0`), convex, and
weak*-lower semicontinuous (closed sublevel sets).
See https://doi.org/10.1111/j.1468-0262.2006.00716.x. -/
def IsVariationalRep {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) (U : (X → ℝ) → ℝ) (dom : Set (ev → ℝ))
    (c : (ev → ℝ) → ℝ) : Prop :=
  IsNonconstantAffine U ∧ dom ⊆ FAProbs ev ∧ dom.Nonempty ∧ (∀ P ∈ dom, 0 ≤ c P) ∧
    (∀ ε : ℝ, 0 < ε → ∃ P ∈ dom, c P < ε) ∧ ConvexOn ℝ dom c ∧
    (∀ r : ℝ, IsClosed {P | P ∈ dom ∧ c P ≤ r}) ∧
    ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev,
      (R f g ↔ variationalValue dom c U g ≤ variationalValue dom c U f)

/-- The numbers `U x_f - ∫ U ∘ f dP` over acts `f` and constant acts `x_f ∼ f`, whose
supremum is the minimal cost `c* P`. See https://doi.org/10.1111/j.1468-0262.2006.00716.x. -/
def minimalCostGaps {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) (U : (X → ℝ) → ℝ) (P : ev → ℝ) : Set ℝ :=
  {r | ∃ f ∈ AAActs ev, ∃ x : X → ℝ, IsSimpleLottery x ∧ Indiff R (fun _ => x) f ∧
    r = U x - aaIntegral P (fun s => U (f s))}

/-- **Variational preferences representation** (Maccheroni–Marinacci–Rustichini 2006). The
axioms hold iff there is a variational representation; `U` is unique up to positive affine
transformation; each minimum is attained; maxmin expected utility is exactly the case of a
cost taking only the values `0` (on `C`) and `∞`; and for a given `U` the cost
`c* P = sup (U x_f - ∫ U ∘ f dP)` gives a representation and is pointwise below every cost
representing with that `U`. See https://doi.org/10.1111/j.1468-0262.2006.00716.x. -/
theorem_wanted maccheroni_marinacci_rustichini_variational_representation {S X : Type*}
    [Nonempty S] [Nonempty X] (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop) :
    IsAlgebra ev →
    ((IsWeakOrderOn (AAActs ev) R ∧ WeakCertaintyIndependence ev R ∧
        MixtureContinuity ev R ∧ Monotonicity ev R ∧ UncertaintyAversion ev R ∧
        Nondegenerate ev R) ↔
      ∃ (U : (X → ℝ) → ℝ) (dom : Set (ev → ℝ)) (c : (ev → ℝ) → ℝ),
        IsVariationalRep ev R U dom c) ∧
    (∀ (U U' : (X → ℝ) → ℝ) (dom dom' : Set (ev → ℝ)) (c c' : (ev → ℝ) → ℝ),
      IsVariationalRep ev R U dom c → IsVariationalRep ev R U' dom' c' →
        PosAffineEquiv U U') ∧
    (∀ (U : (X → ℝ) → ℝ) (dom : Set (ev → ℝ)) (c : (ev → ℝ) → ℝ),
      IsVariationalRep ev R U dom c → ∀ f ∈ AAActs ev,
        IsLeast ((fun P => aaIntegral P (fun s => U (f s)) + c P) '' dom)
          (variationalValue dom c U f)) ∧
    (∀ (U : (X → ℝ) → ℝ) (C : Set (ev → ℝ)),
      IsMaxminRep ev R U C ↔ IsVariationalRep ev R U C (fun _ => 0)) ∧
    ∀ (U : (X → ℝ) → ℝ) (dom : Set (ev → ℝ)) (c : (ev → ℝ) → ℝ),
      IsVariationalRep ev R U dom c →
        IsVariationalRep ev R U
          {P | P ∈ FAProbs ev ∧ BddAbove (minimalCostGaps ev R U P)}
          (fun P => sSup (minimalCostGaps ev R U P)) ∧
        ∀ (dom' : Set (ev → ℝ)) (c' : (ev → ℝ) → ℝ), IsVariationalRep ev R U dom' c' →
          ∀ P ∈ dom', BddAbove (minimalCostGaps ev R U P) ∧
            sSup (minimalCostGaps ev R U P) ≤ c' P

/-! ### Cumulative prospect theory -/

/-- The sign-comonotonic set `C_{ρ,k}` (0-indexed ranks: ranks `< k` are gains).
See https://doi.org/10.1007/bf01065812. -/
def SignComonotonicSet (n : ℕ) (ρ : Equiv.Perm (Fin n)) (k : ℕ) : Set (Fin n → ℝ) :=
  {f | (∀ i j : Fin n, i ≤ j → f (ρ j) ≤ f (ρ i)) ∧
    ∀ j : Fin n, ((j : ℕ) < k → 0 ≤ f (ρ j)) ∧ (k ≤ (j : ℕ) → f (ρ j) ≤ 0)}

/-- Four acts lie in one sign-comonotonic set. See https://doi.org/10.1007/bf01065812. -/
def InOneSignComonotonicSet (n : ℕ) (f₁ f₂ f₃ f₄ : Fin n → ℝ) : Prop :=
  ∃ (ρ : Equiv.Perm (Fin n)) (k : ℕ), k ≤ n ∧ f₁ ∈ SignComonotonicSet n ρ k ∧
    f₂ ∈ SignComonotonicSet n ρ k ∧ f₃ ∈ SignComonotonicSet n ρ k ∧
    f₄ ∈ SignComonotonicSet n ρ k

/-- Wakker–Tversky axioms: weak order, strong monotonicity, continuity, sign-comonotonic
tradeoff consistency. See https://doi.org/10.1007/bf01065812. -/
structure CPTAxioms (n : ℕ) (R : (Fin n → ℝ) → (Fin n → ℝ) → Prop) : Prop where
  /-- Weak order. -/
  weakOrder : IsWeakOrderOn Set.univ R
  /-- Strong monotonicity. -/
  strongMono : ∀ f g : Fin n → ℝ, (∀ s, g s ≤ f s) → f ≠ g → StrictPref R f g
  /-- Continuity. -/
  continuity : ∀ f : Fin n → ℝ, IsClosed {g | R g f} ∧ IsClosed {g | R f g}
  /-- Sign-comonotonic tradeoff consistency. -/
  tradeoff : ∀ (i j : Fin n) (a b c d : ℝ) (f g f' g' : Fin n → ℝ),
    InOneSignComonotonicSet n (Function.update f i a) (Function.update g i b)
      (Function.update f i c) (Function.update g i d) →
    InOneSignComonotonicSet n (Function.update f' j a) (Function.update g' j b)
      (Function.update f' j c) (Function.update g' j d) →
    R (Function.update g i b) (Function.update f i a) →
    R (Function.update f i c) (Function.update g i d) →
    R (Function.update f' j a) (Function.update g' j b) →
    R (Function.update f' j c) (Function.update g' j d)

/-- `W` is a strictly monotone capacity on subsets of `Fin n`.
See https://doi.org/10.1007/bf01065812. -/
def IsStrictCapacity {n : ℕ} (W : Set (Fin n) → ℝ) : Prop :=
  W ∅ = 0 ∧ W Set.univ = 1 ∧ (∀ A B, A ⊆ B → W A ≤ W B) ∧ ∀ A B, A ⊂ B → W A < W B

/-- CPT value `∫₀^∞ W⁺ {v ∘ f > t} dt - ∫_{-∞}^0 W⁻ {v ∘ f < t} dt`.
See https://doi.org/10.1007/bf00122574. -/
noncomputable def cptValue {n : ℕ} (v : ℝ → ℝ) (Wp Wm : Set (Fin n) → ℝ) (f : Fin n → ℝ) :
    ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), Wp {s | t < v (f s)}) - ∫ t in Set.Iio (0 : ℝ), Wm {s | v (f s) < t}

/-- `(v, W⁺, W⁻)` is a CPT representation of `R`. See https://doi.org/10.1007/bf01065812. -/
def IsCPTRep (n : ℕ) (R : (Fin n → ℝ) → (Fin n → ℝ) → Prop) (v : ℝ → ℝ)
    (Wp Wm : Set (Fin n) → ℝ) : Prop :=
  Continuous v ∧ StrictMono v ∧ v 0 = 0 ∧ IsStrictCapacity Wp ∧ IsStrictCapacity Wm ∧
    ∀ f g : Fin n → ℝ, R f g ↔ cptValue v Wp Wm g ≤ cptValue v Wp Wm f

/-- **Cumulative prospect theory representation** (Tversky–Kahneman 1992; axiomatization by
Wakker–Tversky 1993). For `n ≥ 3` states the axioms hold iff a CPT representation exists;
then `W⁺, W⁻` are unique and `v` is unique up to a positive factor.
See https://doi.org/10.1007/bf00122574 and https://doi.org/10.1007/bf01065812. -/
theorem_wanted tversky_kahneman_cumulative_prospect_theory_representation (n : ℕ)
    (R : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :
    3 ≤ n →
    (CPTAxioms n R ↔ ∃ (v : ℝ → ℝ) (Wp Wm : Set (Fin n) → ℝ), IsCPTRep n R v Wp Wm) ∧
    ∀ (v v' : ℝ → ℝ) (Wp Wm Wp' Wm' : Set (Fin n) → ℝ), IsCPTRep n R v Wp Wm →
      IsCPTRep n R v' Wp' Wm' → Wp' = Wp ∧ Wm' = Wm ∧ ∃ a : ℝ, 0 < a ∧ ∀ x, v' x = a * v x

end WantedExt.Economics.SubjectiveAmbiguityPreferencesWanted
