/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# GTaS model and marginal Poisson laws

The construction uses a whole-line mother process and marking-dependent jitter laws.
-/

@[expose] public section

namespace WantedExt.Biology.GTaSMarginalsWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

/-- A stationary Poisson counting measure on the whole real line: bounded measurable sets
have Poisson counts with mean rate times Lebesgue measure, and disjoint sets have independent
counts. Counts take values in `ℝ≥0∞`, without truncating infinite counts to natural numbers.
Local finiteness holds simultaneously on all compact intervals almost surely. -/
def IsWholeLinePoisson {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Measure ℝ) (rate : ℝ≥0) : Prop :=
  Measurable X ∧
  (∀ᵐ ω ∂P, ∀ a b : ℝ, X ω (Icc a b) < ⊤) ∧
  (∀ B : Set ℝ, MeasurableSet B → Bornology.IsBounded B →
    HasLaw (fun ω => X ω B)
      ((poissonMeasure (rate * (volume B).toNNReal)).map (fun k : ℕ => (k : ℝ≥0∞))) P) ∧
  (∀ (m : ℕ) (B : Fin m → Set ℝ), (∀ k, MeasurableSet (B k)) →
    (∀ k, Bornology.IsBounded (B k)) → Pairwise (fun j k => Disjoint (B j) (B k)) →
    iIndepFun (fun k ω => X ω (B k)) P)

/-- Probability that a mother event is copied to every neuron of `D`, possibly others.
Neuron `i : Fin N` represents the source's neuron numbered `i.val + 1`. -/
noncomputable def tailWeight {N : ℕ} (p : Finset (Fin N) → ℝ≥0)
    (D : Finset (Fin N)) : ℝ≥0 :=
  ∑ E : Finset (Fin N), if D ⊆ E then p E else 0

/-- The joint law of one marking and its conditional jitter vector. Across mother events,
independent draws from this law implement marking probabilities `p D` and jitter law `Q D`. -/
noncomputable def markJitterLaw {N : ℕ} (p : Finset (Fin N) → ℝ≥0)
    (Q : Finset (Fin N) → Measure (Fin N → ℝ)) :
    Measure (Finset (Fin N) × (Fin N → ℝ)) :=
  ∑ D : Finset (Fin N), (p D : ℝ≥0∞) • (Q D).map (fun y => (D, y))

/-- The normalized mixture of coordinate marginals for markings containing `i`.
It is a probability law when `tailWeight p {i} > 0`. At zero retention this definition
is the zero measure; no conditional jitter probability law is asserted in that case. -/
noncomputable def marginalJitterLaw {N : ℕ} (p : Finset (Fin N) → ℝ≥0)
    (Q : Finset (Fin N) → Measure (Fin N → ℝ)) (i : Fin N) : Measure ℝ := by
  classical
  exact (tailWeight p {i} : ℝ≥0∞)⁻¹ •
    ∑ D : Finset (Fin N), if i ∈ D then
      (p D : ℝ≥0∞) • (Q D).map (fun y => y i) else 0

/-- The mother counting measure of an enumeration of all mother events on `ℝ`.
The enumeration need not be chronological; every index contributes one Dirac mass. -/
noncomputable def motherMeasure (t : ℕ → ℝ) : Measure ℝ :=
  Measure.sum (fun j => Measure.dirac (t j))

/-- GTaS daughter `i`: retain mother event `j` precisely when `i` belongs to its marking,
then translate it by coordinate `i` of its jitter vector. Dirac sums preserve multiplicities. -/
noncomputable def daughterMeasure {N : ℕ} (t : ℕ → ℝ)
    (a : ℕ → Finset (Fin N) × (Fin N → ℝ)) (i : Fin N) : Measure ℝ := by
  classical
  exact Measure.sum (fun j => if i ∈ (a j).1 then
    Measure.dirac (t j + (a j).2 i) else 0)

/-- **GTaS marginal Poisson structure.** For `N ≥ 1`, a positive whole-line mother rate,
a probability distribution on markings, and probability jitter laws on `ℝ^N`, draw independent
mark–jitter pairs, independent of the entire mother process. Each daughter is a homogeneous
Poisson process of rate `rate * tailWeight p {i}`. For positive retention probability, conditioning
any finite set of mother indices on retention in daughter `i` gives independent jitters with
law `marginalJitterLaw p Q i`, independent of the mother times. This states the i.i.d. displacement
interpretation without conditioning on an infinite event of probability zero.
At zero retention the daughter is the zero counting measure almost surely.

The probability and measurability hypotheses make the independent sampling construction
precise; no regularity or moment assumption is imposed on the jitter laws. Zero jitter laws
are allowed, including the single-interaction and independent-retention special cases.

Sources: J. Trousdale, Y. Hu, E. Shea-Brown and K. Josić, "A generative spike train model with
time-structured higher order correlations", Frontiers in Computational Neuroscience 7 (2013),
84, Sections 2.1, 2.2.1 and 2.3, Equations 8–10, https://doi.org/10.3389/fncom.2013.00084;
N. Bäuerle and R. Grübel, "Multivariate counting processes: copulas and beyond", ASTIN Bulletin
35 (2005), 379–408, https://doi.org/10.2143/AST.35.2.2003459. -/
theorem_wanted gtas_marginals {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (hN : 1 ≤ N)
    (rate : ℝ≥0) (hrate : 0 < rate) (p : Finset (Fin N) → ℝ≥0)
    (hp : ∑ D : Finset (Fin N), p D = 1)
    (Q : Finset (Fin N) → Measure (Fin N → ℝ))
    (hQ : ∀ D, IsProbabilityMeasure (Q D))
    (T : Ω → ℕ → ℝ) (A : Ω → ℕ → Finset (Fin N) × (Fin N → ℝ))
    (hT : Measurable T) (hA : Measurable A)
    (hmother : IsWholeLinePoisson P (fun ω => motherMeasure (T ω)) rate)
    (hind : IndepFun T A P) (hiid : iIndepFun (fun j ω => A ω j) P)
    (hlaw : ∀ j, HasLaw (fun ω => A ω j) (markJitterLaw p Q) P) :
    ∀ i : Fin N,
      IsWholeLinePoisson P (fun ω => daughterMeasure (T ω) (A ω) i)
        (rate * tailWeight p {i}) ∧
      (0 < tailWeight p {i} → IsProbabilityMeasure (marginalJitterLaw p Q i) ∧
        ∀ J : Finset ℕ,
          HasLaw (fun ω => (T ω, fun j : J => (A ω j).2 i))
            ((P.map T).prod (Measure.pi (fun _ : J => marginalJitterLaw p Q i)))
            (cond P {ω | ∀ j : J, i ∈ (A ω j).1})) ∧
      (tailWeight p {i} = 0 → ∀ᵐ ω ∂P, daughterMeasure (T ω) (A ω) i = 0)

end WantedExt.Biology.GTaSMarginalsWanted
