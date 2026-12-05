/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubset
public import MathlibExt.Probability.Distributions.PoissonBinomial
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rooted one-vertex extensions in a finite directed graph

An ordered site splits the vertices into a core and its complement. All induced graphs are
loopless; both the presence and the absence of every nonloop arc matter. Fixing the exact
labeled core leaves one disjoint block of incident arcs for each possible new vertex. A block
may realize several identifications with the pointed pattern; it still contributes at most one.

The local law below is a product on precisely the coordinates a site observes. It allows even
dependence *within* a candidate's block. Independent, heterogeneous arcs are the specialization
to `randomSubsetLaw` on each block. Conditioning instead on the union of isomorphic core states
can mix different acceptance sets and need not give independent hits.

Reference: E. Birmelé, *Detecting local network motifs*, Electron. J. Statist. 6 (2012),
908–933, Sections 2–3, https://doi.org/10.1214/12-EJS698.
-/

@[expose] public section

namespace ProbabilityTheory.RootedExtension

open MeasureTheory Finset
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped BigOperators unitInterval

/-- An exact labeled loopless core records one bit per ordered pair of distinct vertices. -/
abbrev Core (k : ℕ) := {e : Fin k × Fin k // e.1 ≠ e.2} → Bool

/-- Incident-arc bits for one candidate: `false` is core-to-candidate, `true` the reverse. -/
abbrev Profile (k : ℕ) := Bool × Fin k → Bool

/-- The internal and incident arcs seen at a position. `u` orders the core and enumerates every
outside vertex exactly once. Arcs entirely outside the core, including loops, are not inspected. -/
def readSite {V : Type*} {k m : ℕ} (u : (Fin k ⊕ Fin m) ≃ V) (D : V → V → Bool) :
    Core k × (Fin m → Profile k) :=
  (fun e => D (u (.inl e.val.1)) (u (.inl e.val.2)), fun v a =>
    if a.1 then D (u (.inr v)) (u (.inl a.2)) else D (u (.inl a.2)) (u (.inr v)))

/-- The directed arc from `a` to `b` in a labeled core: its stored bit for distinct labels,
and `false` on the diagonal because the graph has no loops. -/
def arc {k : ℕ} (H : Core k) (a b : Fin k) : Bool :=
  if h : a ≠ b then H ⟨(a, b), h⟩ else false

/-- Complete the observed coordinates to a loopless digraph, choosing the arcs between outside
vertices arbitrarily. In particular, sampling the two inputs of `z` from the block product law
really defines a random graph, not merely a family of abstract success indicators. -/
def realizeSite {k m : ℕ} (z : Core k × (Fin m → Profile k)) (outside : Fin m → Fin m → Bool) :
    Fin k ⊕ Fin m → Fin k ⊕ Fin m → Bool
  | .inl i, .inl j => arc z.1 i j
  | .inl i, .inr v => z.2 v (false, i)
  | .inr v, .inl i => z.2 v (true, i)
  | .inr v, .inr w => if v = w then false else outside v w

/-- Observing the completed graph recovers every sampled core and attachment coordinate,
regardless of how the exterior was filled. -/
theorem readSite_realizeSite {k m : ℕ} (z : Core k × (Fin m → Profile k))
    (outside : Fin m → Fin m → Bool) :
    readSite (Equiv.refl _) (realizeSite z outside) = z := by
  apply Prod.ext
  · funext e
    simp [readSite, realizeSite, arc, e.property]
  · funext v a
    rcases a with ⟨d, i⟩
    cases d <;> rfl

/-- All attachment profiles giving the pointed pattern `(H,q)` on the observed core `c`.
An injective self-map of the finite label type is a permutation. Its extension sends the new
vertex to the distinguished vertex; composing with a pattern automorphism gives exactly its
deletion orbit. The existential test counts vertices, not isomorphisms. -/
def rootedProfiles {k : ℕ} (c H : Core k) (q : Profile k) : Finset (Profile k) :=
  univ.filter fun b => ∃ f : Fin k → Fin k,
    (∀ i j, f i = f j → i = j) ∧
    (∀ e : {e : Fin k × Fin k // e.1 ≠ e.2}, c e = arc H (f e.val.1) (f e.val.2)) ∧
    ∀ d i, b (d, i) = q (d, f i)

/-- Number of outside vertices with an accepted incident-arc profile. A statistic using this
count at a specified core must also require that the core actually occurs. -/
def extensionCount {k m : ℕ} (B : Finset (Profile k)) (x : Fin m → Profile k) : ℕ :=
  ∑ v, if x v ∈ B then 1 else 0

/-- Under independent arc bits with potentially different rates, the probability of any accepted
profile is the sum of its atom probabilities, including factors for all required absences. -/
theorem profileProbability {k : ℕ} (r : Bool × Fin k → unitInterval) (B : Finset (Profile k)) :
    (randomSubsetLaw r).real (B : Set _) =
      ∑ b ∈ B, ∏ a, if b a then (r a : ℝ) else 1 - (r a : ℝ) := by
  rw [← sum_measureReal_singleton]
  exact sum_congr rfl fun b _ => randomSubsetLaw_real_singleton r b

variable {k m : ℕ} (ρ : Fin m → Measure (Profile k)) [∀ i, IsProbabilityMeasure (ρ i)]

/-- A hit is a function only of one block. Thus hits are mutually independent in the product
law; no independence of extension indicators is a hypothesis. -/
theorem independentHits (B : Finset (Profile k)) :
    iIndepFun (fun i (x : Fin m → Profile k) => if x i ∈ B then (1 : ℕ) else 0)
      (Measure.pi ρ) :=
  iIndepFun_pi (μ := ρ) (X := fun _ b => if b ∈ B then (1 : ℕ) else 0)
    (fun _ => Measurable.of_discrete.aemeasurable)

private lemma hitLaw {Y : Type*} [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (B : Set Y) [DecidablePred (· ∈ B)] :
    IsBernoulliRV (fun b => if b ∈ B then 1 else 0) ν (ν.real B) := by
  let p : unitInterval := ⟨ν.real B, measureReal_nonneg, measureReal_le_one⟩
  let f : Y → ℕ := fun b => if b ∈ B then 1 else 0
  have hf : Measurable f := Measurable.of_discrete
  refine ⟨p.property, hf.aemeasurable, ?_⟩
  change ν.map f = bernoulliMeasure (1 : ℕ) 0 p
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  let β := bernoulliMeasure (1 : ℕ) 0 p
  suffices h : ν.real (f ⁻¹' {n}) = β.real {n} by
    calc ν (f ⁻¹' {n}) = ENNReal.ofReal (ν.real (f ⁻¹' {n})) :=
            (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
      _ = ENNReal.ofReal (β.real {n}) := congrArg ENNReal.ofReal h
      _ = β {n} := ENNReal.ofReal_toReal (measure_ne_top β _)
  rcases n with _ | _ | n
  · have he : f ⁻¹' {0} = Bᶜ := by ext b; by_cases h : b ∈ B <;> simp [f, h]
    rw [he, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    exact (bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0)
      (by simp : (1 : ℕ) ∉ ({0} : Set ℕ)) (by simp)).symm
  · have he : f ⁻¹' {1} = B := by ext b; by_cases h : b ∈ B <;> simp [f, h]
    rw [he]
    exact (bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1)
      (by simp : (1 : ℕ) ∈ ({1} : Set ℕ)) (by simp : (0 : ℕ) ∉ ({1} : Set ℕ))).symm
  · have he : f ⁻¹' {n + 2} = ∅ := by ext b; by_cases h : b ∈ B <;> simp [f, h]
    rw [he, measureReal_empty, measureReal_def]
    change 0 = ((bernoulliMeasure (1 : ℕ) 0 p) {n + 2}).toReal
    rw [bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_singleton _)
      (by simp) (by simp), ENNReal.toReal_zero]

private lemma evalPreserves (i : Fin m) :
    MeasurePreserving (fun x : Fin m → Profile k => x i) (Measure.pi ρ) (ρ i) :=
  measurePreserving_eval ρ i

-- Fix the decision procedure when passing from finite-set membership to set membership.
-- Here Y and its equality test are abstract: comparing indicator functions need not unfold
-- the equality algorithm for a whole directed-arc profile.
private lemma finsetHitLaw {Y : Type*} [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [DecidableEq Y] (ν : Measure Y) [IsProbabilityMeasure ν] (B : Finset Y) :
    IsBernoulliRV (fun y => if y ∈ B then 1 else 0) ν (ν.real (B : Set Y)) := by
  let memB : DecidablePred (fun y : Y => y ∈ (B : Set Y)) :=
    fun y => (inferInstance : Decidable (y ∈ B))
  exact @hitLaw Y _ _ ν _ (B : Set Y) memB

-- Pull one Bernoulli law back along a measure-preserving map. Neither the sample type nor
-- the success function has to be reduced to compare the two pushforwards.
private lemma pullbackBernoulli {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure A} {ν : Measure Y} {g : A → Y} {f : Y → ℕ} {p : ℝ}
    (hg : MeasurePreserving g μ ν) (hf : Measurable f) (h : IsBernoulliRV f ν p) :
    IsBernoulliRV (f ∘ g) μ p := by
  obtain ⟨hp, hlaw⟩ := h
  refine ⟨hp, (hf.comp hg.measurable).aemeasurable, ?_⟩
  calc μ.map (f ∘ g) = (μ.map g).map f := (Measure.map_map hf hg.measurable).symm
    _ = ν.map f := congrArg (fun η : Measure Y => η.map f) hg.map_eq
    _ = _ := hlaw.map_eq

-- Apply the finite tail theorem to a sum in precisely its indicator form. The caller
-- supplies the block-independence proof; no graph-specific definition occurs here.
private lemma sumHitTail {Y : Type*} [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [DecidableEq Y] {n : ℕ} (ν : Fin n → Measure Y) [∀ i, IsProbabilityMeasure (ν i)]
    (B : Finset Y) (s : ℕ) (hi : iIndepFun
      (fun i (x : Fin n → Y) => if x i ∈ B then (1 : ℕ) else 0) (Measure.pi ν)) :
    ((Measure.pi ν) {x : Fin n → Y | s ≤ ∑ i, if x i ∈ B then 1 else 0}).toReal =
      poissonBinomialTail (fun i => (ν i).real (B : Set Y)) s := by
  let f : Y → ℕ := fun y => if y ∈ B then 1 else 0
  have hf : Measurable f := Measurable.of_discrete
  have proj (i : Fin n) : MeasurePreserving (fun x : Fin n → Y => x i) (Measure.pi ν) (ν i) :=
    measurePreserving_eval ν i
  have hb (i : Fin n) : IsBernoulliRV (fun x : Fin n → Y => f (x i)) (Measure.pi ν)
      ((ν i).real (B : Set Y)) :=
    pullbackBernoulli (proj i) hf (finsetHitLaw (ν i) B)
  exact measure_le_sum_eq_poissonBinomialTail (μ := Measure.pi ν)
    (X := fun (i : Fin n) (x : Fin n → Y) => f (x i))
    (p := fun i => (ν i).real (B : Set Y)) hb hi (fun i => hf.comp (proj i).measurable) s

/-- The actual tail of the number of successful blocks, with one Bernoulli parameter per
candidate. The assertion includes an empty complement and cutoffs above its size. -/
theorem countTail (B : Finset (Profile k)) (s : ℕ) :
    (Measure.pi ρ).real {x | s ≤ extensionCount B x} =
      poissonBinomialTail (fun i => (ρ i).real (B : Set _)) s := by
  calc _ = ((Measure.pi ρ) {x : Fin m → Profile k |
            s ≤ ∑ i, if x i ∈ B then 1 else 0}).toReal := rfl
    _ = _ := sumHitTail ρ B s (independentHits ρ B)

/-- The conditional (block-law) mean is the sum of the candidate acceptance probabilities. -/
theorem countMean (B : Finset (Profile k)) :
    (∫ x, (extensionCount B x : ℝ) ∂Measure.pi ρ) = ∑ i, (ρ i).real (B : Set _) := by
  let E (i : Fin m) : Set (Fin m → Profile k) := {x | x i ∈ B}
  have hm (i : Fin m) : MeasurableSet (E i) := (measurable_pi_apply i) B.measurableSet
  have he (x : Fin m → Profile k) : (extensionCount B x : ℝ) =
      ∑ i, (E i).indicator (fun _ => (1 : ℝ)) x := by
    unfold extensionCount
    push_cast
    exact sum_congr rfl fun i _ => by by_cases h : x i ∈ B <;> simp [E, Set.indicator, h]
  simp_rw [he]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    calc _ = (Measure.pi ρ).real (E i) := integral_indicator_one (hm i)
      _ = (ρ i).real (B : Set _) := by
        change (Measure.pi ρ).real ((fun x : Fin m → Profile k => x i) ⁻¹' (B : Set _)) = _
        rw [← map_measureReal_apply (evalPreserves ρ i).measurable B.measurableSet,
          (evalPreserves ρ i).map_eq]
  · exact fun i _ => (integrable_const (1 : ℝ)).indicator (hm i)

/-- Joint law of the exact labeled core and an outside event: fixing the core leaves the
*whole* vector of blocks under its product law. This also holds when the core has mass zero. -/
theorem coreJoint (ρ : Fin m → Measure (Profile k)) [∀ i, IsProbabilityMeasure (ρ i)]
    (ν : Measure (Core k)) [IsProbabilityMeasure ν] (c : Core k)
    (E : Set (Fin m → Profile k)) :
    (ν.prod (Measure.pi ρ)).real {z | z.1 = c ∧ z.2 ∈ E} =
      ν.real {c} * (Measure.pi ρ).real E := by
  change (ν.prod (Measure.pi ρ)).real (({c} : Set _) ×ˢ E) = _
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

/-- On a positive-mass exact core, division by its mass gives the conditional tail, *without*
an additional core factor. Joint probabilities instead have the factor in `coreJoint`. -/
theorem conditionalCountTail (ν : Measure (Core k)) [IsProbabilityMeasure ν] (c : Core k)
    (hc : 0 < ν.real {c}) (B : Finset (Profile k)) (s : ℕ) :
    (ν.prod (Measure.pi ρ)).real {z | z.1 = c ∧ s ≤ extensionCount B z.2} / ν.real {c} =
      poissonBinomialTail (fun i => (ρ i).real (B : Set _)) s := by
  calc _ = (ν.real {c} * (Measure.pi ρ).real {x | s ≤ extensionCount B x}) / ν.real {c} :=
          congrArg (fun r : ℝ => r / ν.real {c}) (coreJoint ρ ν c {x | s ≤ extensionCount B x})
    _ = _ := by
      rw [countTail, mul_comm (ν.real {c}), mul_div_assoc, div_self hc.ne', mul_one]

end ProbabilityTheory.RootedExtension
