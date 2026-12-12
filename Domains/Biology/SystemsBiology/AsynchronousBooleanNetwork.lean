/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.AttractorsReachability
public import MathlibExt.Combinatorics.Digraph.SecondNeighborhood
public import MathlibExt.Combinatorics.Digraph.TerminalComponent
public import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal
public import MathlibExt.Probability.MarkovChain.UniformHittingPath
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.FinCases

/-! # Asynchronous transition graph and stable states of a Boolean network

The synchronous map is `F : (Fin n → Bool) → (Fin n → Bool)`. Its value at the original state
supplies *all* the candidate updates. An asynchronous arc performs just one of the changes:
a coordinate already at its prescribed value does not contribute a self-loop.
-/

@[expose] public section

namespace AsynchronousBooleanNetwork

open Digraph.SecondNeighborhood Function Relation
open WantedExt.Biology.AttractorsReachabilityWanted (IsAttractor)

/-- For a Boolean network `F` on `n` bits, the asynchronous transition graph has all bit vectors
as vertices. From `x` there is one arc to `x` updated at `i` to `F(x)ᵢ` for each and only each
index `i` with `F(x)ᵢ ≠ xᵢ`. There is no prescribed order among enabled indices.

Sources:
L. Calzone et al., *Mathematical Modelling of Cell-Fate Decision in Response to Death Receptor
Engagement*, Methods, “Boolean formalism, synchronous vs. asynchronous strategy”, steps (1)–(3),
https://doi.org/10.1371/journal.pcbi.1000702. -/
def transitionGraph {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool)) : Digraph (Fin n → Bool) where
  Adj x y := ∃ i, F x i ≠ x i ∧ update x i (F x i) = y

/-- For any `n`-bit Boolean network `F`, an arc from `x` to `y` in its asynchronous graph is an
edge of the undirected `n`-cube: the two states differ in exactly one coordinate.

Sources:
L. Calzone et al., Methods, “Boolean formalism, synchronous vs. asynchronous strategy”,
https://doi.org/10.1371/journal.pcbi.1000702; cube inclusion derived from steps (2)–(3). -/
theorem hypercube_adj_of_transition {n : ℕ} {F : (Fin n → Bool) → (Fin n → Bool)}
    {x y : Fin n → Bool} (h : (transitionGraph F).Adj x y) :
    (SimpleGraph.hypercubeGraph n).Adj x y := by
  obtain ⟨i, hi, rfl⟩ := h
  apply (SimpleGraph.hypercubeGraph_adj ..).2
  refine ⟨i, by simpa only [update_self] using hi.symm, fun j hj => ?_⟩
  by_contra hji
  exact hj (update_of_ne hji _ _).symm

/-- For every `n`-bit Boolean network `F` and state `x`, the outdegree at `x` is exactly the
number of coordinates on which `F(x)` differs from `x` (including zero when `n = 0`).

Sources:
L. Calzone et al., Methods, “Boolean formalism, synchronous vs. asynchronous strategy”,
https://doi.org/10.1371/journal.pcbi.1000702; counting distinct successors is derived here. -/
theorem outDegree_eq {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool)) (x : Fin n → Bool) :
    outDegree (transitionGraph F) x = {i | F x i ≠ x i}.ncard := by
  change ((fun i => update x i (F x i)) '' {i | F x i ≠ x i}).ncard = _
  apply Set.InjOn.ncard_image
  intro i hi j _ hij
  by_contra hne
  apply hi
  simpa only [update_self, update_of_ne hne] using congrFun hij i

/-- For any Boolean network on `n` coordinates and state `x`, the asynchronous outdegree at `x`
is at most `n`.

Sources:
L. Calzone et al., Methods, “Boolean formalism, synchronous vs. asynchronous strategy”,
https://doi.org/10.1371/journal.pcbi.1000702; the bound is derived here. -/
theorem outDegree_le {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool)) (x : Fin n → Bool) :
    outDegree (transitionGraph F) x ≤ n := by
  rw [outDegree_eq]
  simpa using Set.ncard_le_card {i | F x i ≠ x i}

/-- For any Boolean network `F` on `n` bits, `x` is a synchronous fixed point (`F x = x`)
exactly when `x` is a sink: there is no asynchronous arc from `x` to any state, including itself.

Sources:
L. Calzone et al., Methods, “Boolean formalism, synchronous vs. asynchronous strategy” and
Results, “Identification of stable states”, https://doi.org/10.1371/journal.pcbi.1000702. -/
theorem fixedPoint_iff_sink {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool)) (x : Fin n → Bool) :
    IsFixedPt F x ↔ ∀ y, ¬ (transitionGraph F).Adj x y := by
  constructor
  · rintro h _ ⟨i, hi, -⟩
    exact hi (congrFun h i)
  · intro h
    funext i
    by_contra hi
    exact h _ ⟨i, hi, rfl⟩

/-- For any Boolean network `F` on `n` bits and state `x`, the asynchronous outdegree of `x` is
zero exactly when `F x = x`.

Sources:
L. Calzone et al., Methods, “Boolean formalism, synchronous vs. asynchronous strategy”,
https://doi.org/10.1371/journal.pcbi.1000702; numerical sink criterion derived here. -/
theorem outDegree_eq_zero_iff {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool)) (x : Fin n → Bool) :
    outDegree (transitionGraph F) x = 0 ↔ IsFixedPt F x := by
  rw [fixedPoint_iff_sink, outDegree, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rfl

/-- In the asynchronous graph of any `n`-bit network `F`, a set `A` is an attractor (nonempty,
and exactly the set reachable from each of its states by paths of length at least zero) if and
only if it is one whole strongly connected component with no outgoing arc.

Sources:
A. Garg et al., Definitions 3–5, https://doi.org/10.1093/bioinformatics/btn336; applied here to
L. Calzone et al.'s asynchronous rule, Methods, https://doi.org/10.1371/journal.pcbi.1000702. -/
theorem isAttractor_iff_terminalComponent {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool))
    (A : Set (Fin n → Bool)) :
    IsAttractor (transitionGraph F).Adj A ↔ (transitionGraph F).IsTerminalComponent A :=
  ((transitionGraph F).isTerminalComponent_iff A).symm

/-- For any `n`-bit network `F`, the singleton `{x}` is an asynchronous attractor if and only if
`x` is a fixed point. A singleton with an outgoing arc to a different vertex is not an attractor.

Sources:
L. Calzone et al., Results, “Identification of stable states”,
https://doi.org/10.1371/journal.pcbi.1000702; the singleton characterization is derived here. -/
theorem singleton_isAttractor_iff {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool))
    (x : Fin n → Bool) : IsAttractor (transitionGraph F).Adj {x} ↔ IsFixedPt F x := by
  rw [fixedPoint_iff_sink]
  constructor
  · intro h y e
    have hreach := h.2 x (Set.mem_singleton x)
    have hy : y ∈ ({x} : Set _) := by
      rw [← hreach]
      exact ReflTransGen.single e
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact (SimpleGraph.hypercubeGraph n).irrefl (hypercube_adj_of_transition e)
  · intro hs
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro _ rfl
    ext y
    constructor
    · intro h
      rcases ReflTransGen.cases_head h with hxy | ⟨z, e, -⟩
      · exact hxy.symm
      · exact (hs z e).elim
    · rintro rfl
      exact ReflTransGen.refl

/-- For every state `x` of any `n`-bit Boolean network `F`, some finite asynchronous path from
`x` reaches a state `y` in an attractor `A`; a path of length zero is allowed.

Sources:
L. Calzone et al., Methods and Results, https://doi.org/10.1371/journal.pcbi.1000702;
finite-graph reachability, as opposed to a claim about every trajectory, is derived here. -/
theorem exists_reachable_attractor {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool))
    (x : Fin n → Bool) : ∃ A, IsAttractor (transitionGraph F).Adj A ∧
      ∃ y ∈ A, ReflTransGen (transitionGraph F).Adj x y := by
  obtain ⟨A, hA, y, hy, hxy⟩ := (transitionGraph F).exists_reachable_terminalComponent x
  exact ⟨A, (isAttractor_iff_terminalComponent F A).2 hA, y, hy, hxy⟩

/-- If every attractor of an `n`-bit asynchronous Boolean network `F` is a singleton, each
starting state `x` has a finite, possibly empty path to some synchronous fixed point.

Sources:
L. Calzone et al., Results, “Identification of stable states”,
https://doi.org/10.1371/journal.pcbi.1000702; the conditional implication is derived here. -/
theorem exists_reachable_fixedPoint {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool))
    (h : ∀ A, IsAttractor (transitionGraph F).Adj A → ∃ z, A = {z}) (x : Fin n → Bool) :
    ∃ y, ReflTransGen (transitionGraph F).Adj x y ∧ IsFixedPt F y := by
  obtain ⟨A, hA, y, hy, hxy⟩ := exists_reachable_attractor F x
  obtain ⟨z, rfl⟩ := h A hA
  refine ⟨y, hxy, ?_⟩
  rw [Set.mem_singleton_iff.mp hy]
  exact (singleton_isAttractor_iff F z).1 hA

/-- For a network on `n` bits and starting state `x`, let the walk choose uniformly among all
asynchronous successors, stopping at sinks. The probability of having visited an attractor by
step `t` tends to one. Once an attractor is entered, every subsequent finite path stays in that
same attractor, not just in the union of the attractors.

Sources:
L. Calzone et al., Methods, “Boolean formalism, synchronous vs. asynchronous strategy”,
https://doi.org/10.1371/journal.pcbi.1000702 (uniform arc weights); convergence and closure
derived here for arbitrary finite Boolean networks. -/
theorem uniformWalk_hits_attractor {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool))
    (x : Fin n → Bool) :
    Filter.Tendsto (fun t => Finset.uniformHitBy
      (fun v => (Set.toFinite (outNeighborhood (transitionGraph F) v)).toFinset)
      {v | ∃ A, IsAttractor (transitionGraph F).Adj A ∧ v ∈ A} t x) Filter.atTop (nhds 1) ∧
    ∀ A, IsAttractor (transitionGraph F).Adj A → ∀ v ∈ A, ∀ w,
      ReflTransGen (transitionGraph F).Adj v w → w ∈ A := by
  constructor
  · apply Finset.tendsto_uniformHitBy_one
    intro v
    obtain ⟨A, hA, b, hb, path⟩ := exists_reachable_attractor F v
    refine ⟨b, ⟨A, hA, hb⟩, ReflTransGen.mono (fun a _ e => ?_) v b path⟩
    exact (Set.toFinite (outNeighborhood (transitionGraph F) a)).mem_toFinset.2 e
  · intro A hA v hv w path
    rw [← hA.2 v hv]
    exact path

open MeasureTheory
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)

/-- For an `n`-bit Boolean network `F` and initial state `x`, the law on infinite asynchronous
paths is the Markov chain started at `x` whose next state is uniform among the distinct
asynchronous successors of the current state, with a probability-one hold at a sink.
A holding step at a sink is not an arc of the asynchronous transition graph.

Sources:
L. Calzone et al., Methods, “Boolean formalism, synchronous vs. asynchronous strategy”,
https://doi.org/10.1371/journal.pcbi.1000702 (uniform outgoing arcs); holding convention above. -/
noncomputable def uniformWalkLaw {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool))
    (x : Fin n → Bool) : Measure (ℕ → (Fin n → Bool)) :=
  markovChainMeasure (Finset.uniformWalkKernel
    (fun v => (Set.toFinite (outNeighborhood (transitionGraph F) v)).toFinset)) (Measure.dirac x)

/-- For any `n`-bit Boolean network `F`, starting state `x` and deadline `t`, the probability
under the uniform walk (holding at sinks) that some `ω k`, `k ≤ t`, belongs to an asynchronous
attractor is exactly the first-step recursion `uniformHitBy` for the union of those attractors.

Sources:
L. Calzone et al., Methods, https://doi.org/10.1371/journal.pcbi.1000702 (uniform arc weights);
the finite-horizon path-event identity is derived here. -/
theorem measure_hitAttractorBy {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool))
    (x : Fin n → Bool) (t : ℕ) :
    (uniformWalkLaw F x).real {ω | ∃ k ≤ t, ∃ A, IsAttractor (transitionGraph F).Adj A ∧ ω k ∈ A} =
      Finset.uniformHitBy (fun v => (Set.toFinite (outNeighborhood (transitionGraph F) v)).toFinset)
        {v | ∃ A, IsAttractor (transitionGraph F).Adj A ∧ v ∈ A} t x :=
  Finset.measureReal_hitBy_uniformWalk
    (fun v : Fin n → Bool => (Set.toFinite (outNeighborhood (transitionGraph F) v)).toFinset)
    {v : Fin n → Bool | ∃ A, IsAttractor (transitionGraph F).Adj A ∧ v ∈ A} t x

/-- For every Boolean network `F` on `n` bits and every starting state `x`, almost every infinite
trajectory of the uniform asynchronous walk, holding at sinks, visits an attractor at some finite
time. Neither the entry time nor the attractor is required to be the same for all paths.

Sources:
L. Calzone et al., Methods, https://doi.org/10.1371/journal.pcbi.1000702 (uniform arc weights);
almost-sure entry derived here for arbitrary finite Boolean networks. -/
theorem ae_enters_attractor {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool)) (x : Fin n → Bool) :
    ∀ᵐ ω ∂uniformWalkLaw F x, ∃ k, ∃ A, IsAttractor (transitionGraph F).Adj A ∧ ω k ∈ A := by
  apply Finset.ae_hit_uniformWalk _ {v | ∃ A, IsAttractor (transitionGraph F).Adj A ∧ v ∈ A}
  intro v
  obtain ⟨A, hA, b, hb, path⟩ := exists_reachable_attractor F v
  refine ⟨b, ⟨A, hA, hb⟩, ReflTransGen.mono (fun a _ e => ?_) v b path⟩
  exact (Set.toFinite (outNeighborhood (transitionGraph F) a)).mem_toFinset.2 e

/-- There exists a two-bit Boolean network and an infinite sequence of states such that every
consecutive pair is joined by a genuine asynchronous arc and no state of the sequence belongs
to any asynchronous attractor. A path may repeatedly decline an available exit.

Sources:
L. Calzone et al., Methods, https://doi.org/10.1371/journal.pcbi.1000702 (update convention);
the two-bit counterexample is derived here. -/
theorem exists_trajectory_avoiding_attractors :
    ∃ F : (Fin 2 → Bool) → (Fin 2 → Bool), ∃ p : ℕ → (Fin 2 → Bool),
      (∀ t, (transitionGraph F).Adj (p t) (p (t + 1))) ∧
      ∀ t, ¬ ∃ A, IsAttractor (transitionGraph F).Adj A ∧ p t ∈ A := by
  let bits (a b : Bool) (i : Fin 2) := if i = 0 then a else b
  let F (x : Fin 2 → Bool) := bits (x 0 || x 1) (x 0 || !x 1)
  let u := bits false false
  let v := bits false true
  let z := bits true true
  have up : (transitionGraph F).Adj u v := by
    refine ⟨1, Bool.noConfusion, ?_⟩
    funext i; fin_cases i <;> rfl
  have down : (transitionGraph F).Adj v u := by
    refine ⟨1, Bool.noConfusion, ?_⟩
    funext i; fin_cases i <;> rfl
  have exitArc : (transitionGraph F).Adj v z := by
    refine ⟨0, Bool.noConfusion, ?_⟩
    funext i; fin_cases i <;> rfl
  have fixed : IsFixedPt F z := by funext i; fin_cases i <;> rfl
  have outside (w : Fin 2 → Bool) (hw : w 0 = false)
      (path : ReflTransGen (transitionGraph F).Adj w z) :
      ¬ ∃ A, IsAttractor (transitionGraph F).Adj A ∧ w ∈ A := by
    rintro ⟨A, hA, hwA⟩
    have hzA : z ∈ A := by rw [← hA.2 w hwA]; exact path
    have back : ReflTransGen (transitionGraph F).Adj z w := by
      change w ∈ WantedExt.Biology.AttractorsReachabilityWanted.forwardReachable _ _
      rwa [hA.2 _ hzA]
    rcases back.cases_head with he | ⟨w', e, -⟩
    · exact Bool.noConfusion ((congrFun he 0).trans hw)
    · exact (fixedPoint_iff_sink F z).1 fixed w' e
  let p (t : ℕ) := if t % 2 = 0 then u else v
  refine ⟨F, p, fun t => ?_, fun t => ?_⟩
  · by_cases h : t % 2 = 0
    · simpa [p, h, show (t + 1) % 2 ≠ 0 by omega] using up
    · simpa [p, h, show (t + 1) % 2 = 0 by omega] using down
  · by_cases h : t % 2 = 0
    · simpa [p, h] using outside u rfl ((ReflTransGen.single up).tail exitArc)
    · simpa [p, h] using outside v rfl (ReflTransGen.single exitArc)

end AsynchronousBooleanNetwork
