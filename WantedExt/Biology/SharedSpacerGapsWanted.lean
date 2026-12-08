/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Shared-spacer gaps in two CRISPR arrays

Construct the ordered independent loss process from exponential insertion waiting times,
independent spacer lifetimes, and uniform labels.
-/

@[expose] public section

namespace WantedExt.Biology.SharedSpacerGapsWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal unitInterval

/-- Primitive noise: uniform label streams, insertion waiting times, and spacer lifetimes.
Label stream `0` is the ancestral array; streams `1,2` supply insertions. Loss clocks
are indexed by branch, origin (`0` ancestral, `1` inserted), and spacer index. -/
abbrev Noise := ((Fin 3 × ℕ) → unitInterval) ×
  ((Fin 2 × ℕ) → ℝ) × ((Fin 2 × Fin 2 × ℕ) → ℝ)

/-- Independent uniform labels, rate-`θ` exponential insertion waiting times, and
rate-`ρ` exponential loss clocks. The ancestral label stream has equilibrium law `π`;
sampling it at the common ancestor uses the source's equilibrium Lemma 2.2.
No endpoint survival probabilities or surviving-insertion counts enter this measure.
Outside positive rates the infinite-product construction may give the zero measure. -/
noncomputable def noiseLaw (θ ρ : ℝ) : Measure Noise :=
  (Measure.infinitePi (fun _ : Fin 3 × ℕ => (volume : Measure unitInterval))).prod
    ((Measure.infinitePi (fun _ : Fin 2 × ℕ => expMeasure θ)).prod
      (Measure.infinitePi (fun _ : Fin 2 × Fin 2 × ℕ => expMeasure ρ)))

/-- Time of insertion `n` on branch `ℓ`, with insertion indices starting at zero.
Sums of independent exponential waiting times realize the rate-`θ` insertion process. -/
noncomputable def insertionTime (ω : Noise) (ℓ : Fin 2) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ω.2.1 (ℓ, k)

/-- Number of insertions by time `t`: the first insertion index whose time exceeds `t`.
If no such index exists the value is `0`; the theorem asserts nonexplosion almost surely. -/
noncomputable def birthCount (ω : Noise) (ℓ : Fin 2) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ n, t < insertionTime ω ℓ n then Nat.find h else 0

/-- Insertion indices alive at time `t`. An insertion at time `u` is kept exactly when
its independent loss clock exceeds `t - u`. -/
noncomputable def survivingInsertions (ω : Noise) (ℓ : Fin 2) (t : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (birthCount ω ℓ t)).filter
    (fun n => t - insertionTime ω ℓ n < ω.2.2 (ℓ, 1, n))

/-- An ancestral spacer is present at time `t` exactly when its loss clock exceeds `t`. -/
def survivesAncestor (ω : Noise) (ℓ : Fin 2) (t : ℝ) (k : ℕ) : Prop :=
  t < ω.2.2 (ℓ, 0, k)

/-- Array on branch `ℓ` at time `t`, indexed from zero at the leader.
Surviving insertions are read in decreasing insertion index (newest first), followed by
surviving ancestral spacers in their original order. Missing `Nat.nth` entries default
to zero; almost-sure infinitude in the theorem excludes missing ancestral entries. -/
noncomputable def array (ω : Noise) (ℓ : Fin 2) (t : ℝ) (n : ℕ) : unitInterval := by
  classical
  let J := survivingInsertions ω ℓ t
  exact if n < J.card then
    ω.1 (⟨ℓ.val + 1, by omega⟩, Nat.nth (fun k => k ∈ J) (J.card - 1 - n))
  else
    ω.1 (0, Nat.nth (survivesAncestor ω ℓ t) (n - J.card))

/-- One-based position of the `i`-th shared spacer of `s` in `t`, with position zero
for `i = 0`. Equality of labels defines sharing. `Nat.nth`'s fallback only affects
outcomes without enough shared spacers. -/
noncomputable def sharedPosition (s t : ℕ → unitInterval) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.nth (fun n => s n ∈ Set.range t) i + 1

/-- The zero-based ancestral index of the `i`-th spacer surviving in both branches.
The first shared ancestral spacer has index `i = 0`. -/
noncomputable def sharedAncestor (ω : Noise) (T : ℝ) (i : ℕ) : ℕ :=
  Nat.nth (fun k => survivesAncestor ω 0 T k ∧ survivesAncestor ω 1 T k) i

/-- Counts `(Aᵢ₊₁,Bᵢ₊₁)` of spacers surviving in only one branch before shared
ancestor `i`, after shared ancestor `i - 1` when `i > 0`. Spacers lost in both branches
and the shared endpoints are excluded. -/
noncomputable def ancestralGap (ω : Noise) (T : ℝ) (i : ℕ) : ℕ × ℕ := by
  classical
  let start := if i = 0 then 0 else sharedAncestor ω T (i - 1) + 1
  let interval := Finset.Ico start (sharedAncestor ω T i)
  exact
    (∑ k ∈ interval, if survivesAncestor ω 0 T k ∧ ¬survivesAncestor ω 1 T k then 1 else 0,
    ∑ k ∈ interval, if survivesAncestor ω 1 T k ∧ ¬survivesAncestor ω 0 T k then 1 else 0)

/-- The joint zero-based ancestral-gap measure, with mass
`choose (a + b) a * p / (2 - p) * ((1 - p) / (2 - p)) ^ (a + b)` at `(a,b)`. -/
noncomputable def ancestralGapLaw (p : unitInterval) : Measure (ℕ × ℕ) :=
  Measure.sum (fun x : ℕ × ℕ =>
    ENNReal.ofReal (((x.1 + x.2).choose x.1 : ℝ) * (p : ℝ) / (2 - (p : ℝ)) *
      ((1 - (p : ℝ)) / (2 - (p : ℝ))) ^ (x.1 + x.2)) • Measure.dirac x)

/-- **Distribution of shared-spacer positions in two CRISPR arrays.**
Start from the i.i.d. uniform equilibrium array, evolve independently down two branches
of length `T ≥ 0` with insertion rate `θ > 0` and independent per-spacer loss rate `ρ > 0`.
The leaf distance is `2 * T`. The primitive law `noiseLaw θ ρ` supplies exponential
waiting times for insertions and independent exponential lifetimes for all spacers.
An insertion at time `u` survives exactly when its lifetime exceeds `T - u`.
The common ancestor is sampled from `π`, using the source's equilibrium Lemma 2.2
to pass from the root to that ancestor. Thus exponential ancestral survival and the
Poisson count of surviving insertions are conclusions about the constructed arrays.

Almost surely clocks are positive, insertion times tend to infinity, all labels are
distinct, there are infinitely many shared ancestral spacers, and the shared positions
`V`, `W` increase strictly from zero. Here `p = exp (-ρ * T)` as specified by `hp`.
The ancestral count pairs `A i = (Aᵢ₊₁,Bᵢ₊₁)` are i.i.d. with law `ancestralGapLaw p`.
The two Poisson counts are independent of that entire family. Pair-valued position
increments are independent; the first shifted increment has law `(C₁+A₁,C₂+B₁)`,
and each subsequent shifted increment has law `(Aᵢ,Bᵢ)`.
Both ancestral-count marginals are geometric on `ℕ` with mass `p * (1 - p) ^ a`.
Subsequent marginal position gaps have the corresponding geometric law on the positive
integers. The entire subsequent pair-gap family has a product law depending only on `p`,
hence on `ρ,T`, and not on `θ`. The case `T = 0` is included.

Source: Franz Baumdicker, Ariana M. I. Huebner and Peter Pfaffelhuber,
"The independent loss model with ordered insertions for the evolution of CRISPR spacers",
Theoretical Population Biology 119 (2018), 72–82,
https://doi.org/10.1016/j.tpb.2017.11.001.
Numbering follows https://arxiv.org/abs/1703.00220: Definitions 2.1, 2.5 and 2.7,
Lemma 2.2, Theorem 1 and Remarks 3.1 and 3.3. The shifts by one count the shared spacer
itself; the proof of Theorem 1 counts the intervening spacers. The source does not prove the
probability-measure clauses, the almost-sure clauses other than distinct labels, or the Poisson
law of `birthCount`. -/
theorem_wanted shared_spacer_gap_laws (θ ρ T : ℝ) (hθ : 0 < θ) (hρ : 0 < ρ)
    (hT : 0 ≤ T) (p : unitInterval) (hp : (p : ℝ) = Real.exp (-ρ * T)) :
    let ν := Real.toNNReal (θ / ρ * (1 - (p : ℝ)))
    let P := noiseLaw θ ρ
    let V := fun ω i => sharedPosition (array ω 0 T) (array ω 1 T) i
    let W := fun ω i => sharedPosition (array ω 1 T) (array ω 0 T) i
    let A := fun i ω => ancestralGap ω T i
    let C := fun ℓ (ω : Noise) => (survivingInsertions ω ℓ T).card
    IsProbabilityMeasure P ∧
    IsProbabilityMeasure (ancestralGapLaw p) ∧
    (∀ᵐ ω ∂P,
      (∀ k : Fin 2 × ℕ, 0 < ω.2.1 k) ∧
      (∀ k : Fin 2 × Fin 2 × ℕ, 0 < ω.2.2 k) ∧
      (∀ ℓ : Fin 2, Filter.Tendsto (insertionTime ω ℓ) Filter.atTop Filter.atTop) ∧
      Function.Injective ω.1 ∧
      Set.Infinite {k | survivesAncestor ω 0 T k ∧ survivesAncestor ω 1 T k} ∧
      StrictMono (V ω) ∧ StrictMono (W ω) ∧ V ω 0 = 0 ∧ W ω 0 = 0) ∧
    (∀ ℓ : Fin 2, ∀ k : ℕ,
      P.real {ω | survivesAncestor ω ℓ T k} = (p : ℝ)) ∧
    (∀ ℓ : Fin 2,
      HasLaw (fun ω => birthCount ω ℓ T) (poissonMeasure (Real.toNNReal (θ * T))) P) ∧
    iIndepFun A P ∧
    (∀ i : ℕ, HasLaw (A i) (ancestralGapLaw p) P) ∧
    (∀ i a b : ℕ, P.real {ω | A i ω = (a, b)} =
      ((a + b).choose a : ℝ) * (p : ℝ) / (2 - (p : ℝ)) *
        ((1 - (p : ℝ)) / (2 - (p : ℝ))) ^ (a + b)) ∧
    iIndepFun C P ∧
    (∀ ℓ : Fin 2, HasLaw (C ℓ) (poissonMeasure ν) P) ∧
    IndepFun (fun ω ℓ => C ℓ ω) (fun ω i => A i ω) P ∧
    iIndepFun (fun i ω => (V ω (i + 1) - V ω i, W ω (i + 1) - W ω i)) P ∧
    IdentDistrib (fun ω => (V ω 1 - 1, W ω 1 - 1))
      (fun ω => (C 0 ω + (A 0 ω).1, C 1 ω + (A 0 ω).2)) P P ∧
    (∀ i : ℕ, 2 ≤ i →
      IdentDistrib (fun ω => (V ω i - V ω (i - 1) - 1, W ω i - W ω (i - 1) - 1))
        (A (i - 1)) P P) ∧
    (∀ i : ℕ,
      HasLaw (fun ω => (A i ω).1) (geometricMeasure p) P ∧
      HasLaw (fun ω => (A i ω).2) (geometricMeasure p) P ∧
      ∀ a : ℕ, P.real {ω | (A i ω).1 = a} = (p : ℝ) * (1 - (p : ℝ)) ^ a ∧
        P.real {ω | (A i ω).2 = a} = (p : ℝ) * (1 - (p : ℝ)) ^ a) ∧
    (∀ i : ℕ, 2 ≤ i →
      HasLaw (fun ω => V ω i - V ω (i - 1))
        (Measure.map (fun a : ℕ => a + 1) (geometricMeasure p)) P ∧
      HasLaw (fun ω => W ω i - W ω (i - 1))
        (Measure.map (fun a : ℕ => a + 1) (geometricMeasure p)) P ∧
      ∀ a : ℕ, P.real {ω | V ω i - V ω (i - 1) = a + 1} =
          (p : ℝ) * (1 - (p : ℝ)) ^ a ∧
        P.real {ω | W ω i - W ω (i - 1) = a + 1} =
          (p : ℝ) * (1 - (p : ℝ)) ^ a) ∧
    HasLaw (fun ω => fun i : ℕ =>
      (V ω (i + 2) - V ω (i + 1), W ω (i + 2) - W ω (i + 1)))
      (Measure.infinitePi (fun _ : ℕ =>
        Measure.map (fun x : ℕ × ℕ => (x.1 + 1, x.2 + 1)) (ancestralGapLaw p))) P

end WantedExt.Biology.SharedSpacerGapsWanted
