/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure

/-!
# The reconstructed tree of a multi-type birth–death process

In a multi-type birth–death process on the types `Fin k`, an individual of type `i` gives birth
to a type-`j` individual at rate `b i j`, keeping its own type, and dies at rate `d i`. Fix a
horizon `T`. The reconstructed (ancestral) process `W(t)`, for `0 ≤ t ≤ T`, counts by type the
individuals alive at time `t` that have a descendant alive at time `T`; its tree is the tree of
the process pruned of every lineage with no extant descendant.

This module builds the process and its tree from noise on a forest of potential individuals,
and states Popovic and Rivas' description of `W`: it is a Markov process, and a
time-inhomogeneous multi-type pure birth process with type changes along lineages, whose rates
are expressed through the extinction probabilities `p_i(t, T)`, which solve a backward equation.

## Main definitions

* `indType`, `segmentLength`, `IsBorn`, `birthTime`, `IsAlive`: the tree of the process, read off
  the noise `ω` on the forest of potential individuals; `popSize` is `Z_i(t)`.
* `LineageSurvives`, `reconSize`, `reconState`: the reconstructed process `W_i(t)` and the vector
  `W(t)`; `reconTransition` gives its transition probabilities.
* `extinctionProb`: `p_i(t, T)`; `reconBirthRate` and `reconSwitchRate`: the rates `q_i^{ij}(t)`
  and `q_i^{j}(t)` of the reconstructed process.

## Implementation notes

A potential individual `p : List Bool` is one segment of a lineage, the choices on the way to it
being listed from the most recent event backwards. The founder is `[]`; the event that ends the
segment `p` either kills the lineage or creates both the continuation `false :: p`, of the type
of `p`, and the newborn `true :: p`; and `q` descends from `p` exactly when `p` is a suffix of
`q`. A living individual is thus the chain of its segments, exactly one of which covers each
time of its life, so the individuals alive at a time are in bijection with the segments alive
then.

The noise `ω p = (U, V)` gives the segment `p` of a type-`i` individual the length
`-ln U / Λ_i`, exponential with rate `Λ_i = d i + ∑ j, b i j`, and the event that ends it: a
death when `V < d i / Λ_i`, and otherwise the birth of an individual of the type whose interval,
of length `b i j / Λ_i`, contains `V`. So the individual dies at rate `d i` and gives birth to a
type-`j` individual at rate `b i j`, as the model asks.

The definitions are total. With `ln 0 = 0`, a coordinate `U = 0` gives a segment of length `0`
and `V = 1` gives a death, both of probability `0` under `noiseLaw`. A type of total rate `0`,
which by nonnegativity neither gives birth nor dies, has no event at all: `event` gives its
segment no birth, and `IsAlive` keeps that segment alive for ever, which `x / 0 = 0` would
otherwise end at once. The counts use `Set.ncard`, which is `0` on an infinite set, an event of
probability `0` as well. Probabilities are real numbers through `Measure.real`, except in the
Markov property, which is stated in the product form that needs no conditioning on a possibly
null event. The construction follows that of
`Domains.Biology.CancerGenomics.BirthDeathTumourTree` for the single-type process.

## References

* L. Popovic and M. Rivas, *Topology and inference for multi-type Yule trees*, arXiv:1409.2957
  (2014), the version read, Section 3: Lemma 3.1 (p. 16), Proposition 3.2 with its rates (5),
  Remark 3.3 and the transition probability (6) (p. 19), and the transition probability (7)
  (p. 20), https://doi.org/10.48550/arXiv.1409.2957.
* L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*, Journal
  of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6, the
  published version of the above; the locators here refer to the arXiv version.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval Topology

namespace WantedExt.Biology.ReconstructedMultitypeBirthDeathWanted

variable {k : ℕ}

/-- A potential individual `p : List Bool`: one segment of a lineage, the choices on the way to
it listed from the most recent event backwards. The founder is `[]`, the event ending the
segment `p` creates the continuation `false :: p` and the newborn `true :: p`, and `q` descends
from `p` exactly when `p` is a suffix of `q`. -/
abbrev Individual := List Bool

/-- The noise of one potential individual: a uniform clock coordinate `U` giving the length of
its segment and a uniform coordinate `V` choosing the event that ends the segment. -/
abbrev IndividualNoise := I × I

/-- The noise of the whole forest of potential individuals. -/
abbrev Noise := Individual → IndividualNoise

/-- The law of the noise: independent pairs of coordinates uniform on `[0, 1]`, one pair at each
potential individual. -/
noncomputable def noiseLaw : Measure Noise :=
  Measure.infinitePi fun _ : Individual ↦ (volume : Measure I).prod (volume : Measure I)

instance : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

/-- The total event rate `Λ_i = d i + ∑ j, b i j` of a type-`i` individual, which gives birth to
a type-`j` individual at rate `b i j` and dies at rate `d i`. -/
def totalRate (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i : Fin k) : ℝ := d i + ∑ j, b i j

/-- The cumulative event rate `d i + ∑ l ≤ j, b i l` of a type-`i` individual: its death, or its
giving birth to an individual of a type at most `j`. -/
def cumulativeRate (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i j : Fin k) : ℝ :=
  d i + ∑ l ∈ Finset.Iic j, b i l

/-- The event that ends the segment of a type-`i` individual whose coordinate `V` is `v`: `none`
when the individual dies, for `v` below `d i / Λ_i`, and `some j` when it gives birth to a
type-`j` individual, for `v` in the interval of length `b i j / Λ_i` that follows the death
interval and those of the types below `j`. The coordinate `v = 1`, of probability `0`, gives a
death. A type of total rate `0`, which by nonnegativity neither gives birth nor dies, has `none`
at every `v`: it has no event at all, and `IsAlive` keeps its segment alive for ever. -/
noncomputable def event (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i : Fin k) (v : ℝ) :
    Option (Fin k) :=
  if v * totalRate b d i < d i then none
  else (List.finRange k).find? fun j ↦ decide (v * totalRate b d i < cumulativeRate b d i j)

/-- The type of the potential individual `p`: the founder has type `i₀`, the continuation
`false :: p` keeps the type of `p`, and the newborn `true :: p` has the type of the birth ending
the segment of `p`; when that event is a death neither child is born, and the value is the type
of `p`. -/
noncomputable def indType (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i₀ : Fin k) (ω : Noise) :
    Individual → Fin k
  | [] => i₀
  | false :: p => indType b d i₀ ω p
  | true :: p =>
      let i := indType b d i₀ ω p
      (event b d i ((ω p).2 : ℝ)).getD i

/-- The length `-ln U / Λ_i` of the segment `p` of a type-`i` individual, exponentially
distributed with rate `Λ_i` when `Λ_i > 0`, as `U` is uniform on `[0, 1]`. -/
noncomputable def segmentLength (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i₀ : Fin k) (ω : Noise)
    (p : Individual) : ℝ :=
  -Real.log ((ω p).1 : ℝ) / totalRate b d (indType b d i₀ ω p)

/-- The potential individual `p` is born: the founder is, and a child `x :: p` is born when `p`
is born and the event ending its segment is a birth. -/
def IsBorn (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i₀ : Fin k) (ω : Noise) :
    Individual → Prop
  | [] => True
  | _ :: p => IsBorn b d i₀ ω p ∧ (event b d (indType b d i₀ ω p) ((ω p).2 : ℝ)).isSome

/-- The time at which the segment `p` starts: `0` for the founder, and the end of its parent's
segment for a child. -/
noncomputable def birthTime (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i₀ : Fin k) (ω : Noise) :
    Individual → ℝ
  | [] => 0
  | _ :: p => birthTime b d i₀ ω p + segmentLength b d i₀ ω p

/-- The segment `p` is alive at time `t`: it is born and
`birthTime p ≤ t < birthTime p + segmentLength p`, where a segment of a type of total rate `0`,
which has no event, never ends. The individuals alive at time `t` are in bijection with the
segments alive at `t`. -/
def IsAlive (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i₀ : Fin k) (ω : Noise) (t : ℝ)
    (p : Individual) : Prop :=
  IsBorn b d i₀ ω p ∧ birthTime b d i₀ ω p ≤ t ∧
    (totalRate b d (indType b d i₀ ω p) = 0 ∨
      t < birthTime b d i₀ ω p + segmentLength b d i₀ ω p)

/-- `Z_i(t)`: the number of individuals of type `i` alive at time `t` in the tree of one founder
of type `i₀` (`0` if infinitely many). -/
noncomputable def popSize (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i₀ : Fin k) (t : ℝ)
    (i : Fin k) (ω : Noise) : ℕ :=
  {p | IsAlive b d i₀ ω t p ∧ indType b d i₀ ω p = i}.ncard

/-- The lineage of the segment `p` reaches the horizon `T`: `p` itself, or one of its
descendants, is alive at time `T`. -/
def LineageSurvives (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i₀ : Fin k) (ω : Noise) (T : ℝ)
    (p : Individual) : Prop :=
  ∃ q, p <:+ q ∧ IsAlive b d i₀ ω T q

/-- `W_i(t)`: the number of individuals of type `i` alive at time `t` that have a descendant
alive at the horizon `T`, themselves included; the reconstructed (ancestral) process, which
counts the individuals of the tree pruned of every lineage with no extant descendant (`0` if
infinitely many). -/
noncomputable def reconSize (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i₀ : Fin k) (T t : ℝ)
    (i : Fin k) (ω : Noise) : ℕ :=
  {p | IsAlive b d i₀ ω t p ∧ indType b d i₀ ω p = i ∧ LineageSurvives b d i₀ ω T p}.ncard

/-- `W(t)`: the state of the reconstructed process, its vector of counts by type. -/
noncomputable def reconState (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i₀ : Fin k) (T t : ℝ)
    (ω : Noise) : Fin k → ℕ :=
  fun i ↦ reconSize b d i₀ T t i ω

/-- `p_i(t, T)`: the probability that an individual of type `i` alive at time `t` has no
descendant alive at the horizon `T`, itself included. The process is time-homogeneous, so this
is the probability that the tree of one type-`i` founder is extinct at time `T - t`. -/
noncomputable def extinctionProb (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i : Fin k) (t T : ℝ) :
    ℝ :=
  noiseLaw.real {ω | ∀ p : Individual, ¬ IsAlive b d i ω (T - t) p}

/-- `q_i^{ij}(t) = b i j (1 - p_j(t, T))`: the rate at which an individual of type `i` of the
reconstructed process gives birth to an individual of type `j`, both lineages reaching `T`. -/
noncomputable def reconBirthRate (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i j : Fin k)
    (t T : ℝ) : ℝ :=
  b i j * (1 - extinctionProb b d j t T)

/-- `q_i^{j}(t) = b i j (1 - p_j(t, T)) p_i(t, T) / (1 - p_i(t, T))`: the rate at which an
individual of type `i` of the reconstructed process changes into a type `j ≠ i`, only the
newborn's lineage reaching `T`. -/
noncomputable def reconSwitchRate (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i j : Fin k)
    (t T : ℝ) : ℝ :=
  b i j * (1 - extinctionProb b d j t T) *
    (extinctionProb b d i t T / (1 - extinctionProb b d i t T))

/-- The probability that the reconstructed process is in the state `w'` at time `t'` given that
it is in the state `w` at time `t`. -/
noncomputable def reconTransition (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ) (i₀ : Fin k)
    (T t : ℝ) (w : Fin k → ℕ) (t' : ℝ) (w' : Fin k → ℕ) : ℝ :=
  (noiseLaw[|{ω | reconState b d i₀ T t ω = w}]).real {ω | reconState b d i₀ T t' ω = w'}

/-- **The reconstructed tree of a multi-type birth–death process.** Let `b i j ≥ 0` and
`d i ≥ 0` be the birth and death rates of a multi-type birth–death process on the types `Fin k`,
with total rates `Λ_i = d i + ∑ j, b i j`, started from one individual of type `i₀` at
time `0`, and let `T > 0` be the horizon. Write `W(t)` (`reconState`) for the reconstructed
process, which counts by type the individuals alive at time `t` with a descendant alive at `T`,
and `p_i(t, T)` (`extinctionProb`) for the probability that an individual of type `i` alive at
time `t` has no descendant alive at `T`. Then:

1. (Lemma 3.1.) `W` is a Markov process: for times `s 0 ≤ ⋯ ≤ s (n + 1)` in `[0, T]` and states
   `w`, the probabilities of `⋂_{m ≤ n + 1} {W(s m) = w m}` and of `{W(s n) = w n}` have the
   same product as those of `⋂_{m ≤ n} {W(s m) = w m}` and of
   `{W(s n) = w n} ∩ {W(s (n + 1)) = w (n + 1)}`, the product form, valid also when a
   conditioning event is null, of
   `P[W(s (n + 1)) = w (n + 1) | W(s m) = w m for all m ≤ n] =
   P[W(s (n + 1)) = w (n + 1) | W(s n) = w n]`.
2. (Proposition 3.2.) `W` is a time-inhomogeneous multi-type pure birth process with type
   changes along lineages: almost surely its total count never decreases on `[0, T]`, and from a
   state `w` at a time `t ∈ [0, T)` that has positive probability, the transition probability to
   `w + e_j` has right derivative `∑ i, w i q_i^{ij}(t)` at `0`, the one to
   `w + e_j - e_i`, for `i ≠ j` with `w i ≥ 1`, has right derivative `w i q_i^{j}(t)`, and the
   one to any other state has right derivative `0`, so that those are its only transitions,
   where
   `q_i^{ij}(t) = b i j (1 - p_j(t, T))` (`reconBirthRate`) is the rate at which an individual
   of type `i` gives birth to a type-`j` individual, both lineages reaching `T`, and
   `q_i^{j}(t) = b i j (1 - p_j(t, T)) p_i(t, T) / (1 - p_i(t, T))` (`reconSwitchRate`) is the
   rate at which it changes into a type `j ≠ i`, only the newborn's lineage reaching `T`.
3. The extinction probabilities satisfy `p_i(T, T) = 0` and, for `t ∈ [0, T]`,
   `-∂p_i(t, T)/∂t = d i - Λ_i p_i(t, T) + ∑ j, b i j p_i(t, T) p_j(t, T)`, the derivative taken
   within `(-∞, T]`, so that it is the left derivative at `T`, where it is `-d i`, and `p_i` is
   the solution of that equation on `[0, T]` with end value `0`.

The source prints the equation of clause 3 with the opposite sign on its left-hand side
(Remark 3.3): its right-hand side is the derivative of `p_i` in the remaining time `T - t`, not
in `t`. With the sign above, `p_i(t, T)` decreases to `0` as `t ↑ T`, as a pure death process
shows, for which `p(t, T) = 1 - e^{-d (T - t)}`. The source's displayed transition probability
(7) prints `w_j b i j` where the computation above it, and the per-individual rate (5) that it
realises, give `w_i b i j`: a change of type `i` into type `j` needs a type-`i` individual, so
its rate is proportional to `w i`, as clause 2 states. With one type, clause 2 has no type
changes and reduces to the classical fact that the reconstructed tree of a birth–death process
is a pure birth process with rate `b (1 - p(t, T))`.

Source: L. Popovic and M. Rivas, *Topology and inference for multi-type Yule trees*,
arXiv:1409.2957 (2014), Section 3: Lemma 3.1 (p. 16), Proposition 3.2 with its rates (5),
Remark 3.3 and the transition probability (6) (p. 19), and the transition probability (7)
(p. 20); published as
*Topology and inference for Yule trees with multiple states*, Journal of Mathematical Biology 73
(2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6. -/
public theorem_wanted reconState_markov_pureBirth (b : Fin k → Fin k → ℝ) (d : Fin k → ℝ)
    (hb : ∀ i j, 0 ≤ b i j) (hd : ∀ i, 0 ≤ d i) (i₀ : Fin k) (T : ℝ) (hT : 0 < T) :
    (∀ (n : ℕ) (s : ℕ → ℝ) (w : ℕ → Fin k → ℕ), (∀ m ≤ n, s m ≤ s (m + 1)) →
        (∀ m ≤ n + 1, s m ∈ Set.Icc 0 T) →
        noiseLaw {ω | ∀ m ≤ n + 1, reconState b d i₀ T (s m) ω = w m} *
            noiseLaw {ω | reconState b d i₀ T (s n) ω = w n} =
          noiseLaw {ω | ∀ m ≤ n, reconState b d i₀ T (s m) ω = w m} *
            noiseLaw {ω | reconState b d i₀ T (s n) ω = w n ∧
              reconState b d i₀ T (s (n + 1)) ω = w (n + 1)}) ∧
    (∀ᵐ ω ∂noiseLaw, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, t₁ ≤ t₂ →
        ∑ i, reconSize b d i₀ T t₁ i ω ≤ ∑ i, reconSize b d i₀ T t₂ i ω) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ w : Fin k → ℕ,
        0 < noiseLaw {ω | reconState b d i₀ T t ω = w} →
        (∀ j, Tendsto (fun h ↦ reconTransition b d i₀ T t w (t + h) (w + Pi.single j 1) / h)
            (𝓝[>] 0) (𝓝 (∑ i, (w i : ℝ) * reconBirthRate b d i j t T))) ∧
        (∀ i j, i ≠ j → 1 ≤ w i →
          Tendsto (fun h ↦ reconTransition b d i₀ T t w (t + h)
              (w + Pi.single j 1 - Pi.single i 1) / h)
            (𝓝[>] 0) (𝓝 ((w i : ℝ) * reconSwitchRate b d i j t T))) ∧
        (∀ w' : Fin k → ℕ, w' ≠ w → (∀ j, w' ≠ w + Pi.single j 1) →
          (∀ i j, i ≠ j → w' ≠ w + Pi.single j 1 - Pi.single i 1) →
          Tendsto (fun h ↦ reconTransition b d i₀ T t w (t + h) w' / h) (𝓝[>] 0) (𝓝 0))) ∧
    (∀ i : Fin k, extinctionProb b d i T T = 0) ∧
    (∀ i : Fin k, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun u ↦ extinctionProb b d i u T)
        (-(d i - totalRate b d i * extinctionProb b d i t T +
          ∑ j, b i j * extinctionProb b d i t T * extinctionProb b d j t T)) (Set.Iic T) t)

/-! ### Examples -/

-- A pure death process never gives birth: every coordinate `v < 1` ends the segment in a death.
example {d : ℝ} (hd : 0 < d) {v : ℝ} (hv : v < 1) :
    event (fun _ _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ d) 0 v = none := by
  have h : v * totalRate (fun _ _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ d) 0 < d := by
    simp only [totalRate, Finset.sum_const_zero, add_zero]
    nlinarith
  simp [event, h]

-- A type with no event at all, of total rate `0`, lives for ever: its founder's segment is
-- alive at every time, and it has no child.
example {ω : Noise} {t : ℝ} (ht : 0 ≤ t) :
    IsAlive (fun _ _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 ω t [] ∧
      event (fun _ _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 ((ω []).2 : ℝ) = none := by
  refine ⟨⟨trivial, ?_, Or.inl ?_⟩, ?_⟩
  · simpa [birthTime] using ht
  · simp [totalRate]
  · simp [event, totalRate, cumulativeRate]

end WantedExt.Biology.ReconstructedMultitypeBirthDeathWanted
