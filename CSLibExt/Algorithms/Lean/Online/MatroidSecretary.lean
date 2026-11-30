/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BipartiteMatching
public import CSLibExt.Algorithms.Lean.Online.CompetitiveFramework
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Data.Fintype.Perm
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation

/-!
# Matroid secretary problem

A matroid on a finite type specifies which sets may be accepted. A uniformly random order
reveals each element and its nonnegative weight, and an online strategy accepts or rejects it
using only the observed prefix. Feasibility requires independence at every prefix, for every
weight assignment and order. The expected weight of the accepted set is compared with the
maximum weight of any independent set, including the empty set. Well-behavedness is a separate
condition, allowing ties only at zero. We also specify the rank-one uniform, unit-capacity
partition and transversal cases by their independent sets.

## References

* Moshe Babaioff, Nicole Immorlica and Robert Kleinberg, *Matroids, Secretary Problems, and
  Online Mechanisms*, Proceedings of the 18th ACM-SIAM Symposium on Discrete Algorithms (SODA),
  2007, pp. 434–443, §2 (model, classical case and well-behaved inputs), §4 (transversal
  independence), and the opening of §6 (one element per partition block).
  <https://courses.cs.duke.edu/cps296.3/spring07/matroidSecretaries.pdf>
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal

namespace Cslib.Algorithms.Lean.Online.MatroidSecretary

open CompetitiveFramework (Strategy run)

/-- **Matroid secretary problem.** An instance on a finite type $E$ consists of a matroid $M$
with ground set all of $E$ and a nonnegative weight function $w : E \to \mathbb{R}_{\ge 0}$.
Each order of $E$ is equally likely. On arrival, the algorithm sees the element and its weight
and irrevocably accepts or rejects it with the accepted set independent at every prefix.
The objective is expected total accepted weight, compared with the maximum total weight of an
independent set. Well-behaved weights (distinct elements can tie only at zero) are not required
for an instance. Unlike the nonempty ground set in the source's §2, we allow $E$ empty: the only
order and accepted set are empty and both the expected weight and the optimum are zero.

Source: Moshe Babaioff, Nicole Immorlica and Robert Kleinberg, *Matroids, Secretary Problems,
and Online Mechanisms*, SODA 2007, §2. -/
structure Instance (E : Type*) [Fintype E] where
  /-- The matroid imposing feasibility. -/
  matroid : Matroid E
  /-- Every member of the finite type is an element of the ground set. -/
  ground_eq : matroid.E = Set.univ
  /-- The weights, revealed to the strategy one at a time. -/
  weight : E → ℝ≥0

variable {E : Type*} [Fintype E]

/-- **Arrival orders.** On a finite type $E$, an order is a bijection from the initial
segment of $|E|$ positions to $E$, so each element arrives exactly once. -/
abbrev ArrivalOrder (E : Type*) [Fintype E] := Fin (Fintype.card E) ≃ E

/-- **Uniform arrival law.** Give all orders of the finite ground type equal probability;
for the empty type there is one order, of mass one. -/
noncomputable def arrivalLaw (E : Type*) [Fintype E] : PMF (ArrivalOrder E) := by
  classical
  letI : Nonempty (ArrivalOrder E) := ⟨(Fintype.equivFin E).symm⟩
  exact PMF.uniformFintype (ArrivalOrder E)

/-- **Mass of an arrival order.** Every order of the finite ground type has probability
$1 / |E|!$, including the empty order when $|E| = 0$. -/
theorem arrivalLaw_apply (σ : ArrivalOrder E) :
    arrivalLaw E σ = (Nat.factorial (Fintype.card E) : ℝ≥0∞)⁻¹ := by
  classical
  have : Nonempty (ArrivalOrder E) := ⟨σ⟩
  rw [arrivalLaw, PMF.uniformFintype_apply, Fintype.card_equiv σ, Fintype.card_fin]

/-- **Weighted arrivals.** Reveal exactly the pairs of an element and its weight in the given
order of the finite ground type. The list is empty if the type is empty. -/
def Instance.arrivals (P : Instance E) (σ : ArrivalOrder E) : List (E × ℝ≥0) :=
  List.ofFn fun i ↦ (σ i, P.weight (σ i))

/-- **Accepted elements.** On a finite list of weighted arrivals, run the causal strategy `A`
with each observation prefix ending at the current arrival. Retain the elements answered
`true`; `false` rejects. On legal input there are no repetitions, and earlier decisions cannot
be changed by later arrivals. The empty prefix has no accepted elements. -/
noncomputable def accepted (A : Strategy (E × ℝ≥0) Bool) (xs : List (E × ℝ≥0)) : Finset E := by
  classical
  exact ((run A xs).filterMap fun (r, decision) ↦ if decision then some r.1 else none).toFinset

/-- **Feasible secretary strategy.** The matroid must have the whole finite type $E$ as
its ground set. The same causal strategy must keep its accepted set independent for every
nonnegative weight assignment, every order and every prefix, including the empty and full
prefix. The strategy can be chosen with knowledge of the matroid, not of the weight assignment.
For a policy with its own random seed this condition can be applied to each seed's strategy. -/
def Feasible (M : Matroid E) (A : Strategy (E × ℝ≥0) Bool) : Prop :=
  M.E = Set.univ ∧ ∀ (P : Instance E), P.matroid = M → ∀ (σ : ArrivalOrder E) (k : ℕ),
    M.Indep (accepted A ((P.arrivals σ).take k) : Set E)

/-- **Offline optimum.** For a finite matroid secretary instance, take the maximum of
$\sum_{e \in I} w(e)$ over the independent sets $I$. The family includes the empty set, with
weight zero, so in particular the optimum is zero when the ground type is empty. -/
noncomputable def Instance.opt (P : Instance E) : ℝ≥0 := by
  classical
  exact (Finset.univ.filter fun I : Finset E ↦ P.matroid.Indep (I : Set E)).sup
    (fun I ↦ ∑ e ∈ I, P.weight e)

/-- **Expected accepted weight.** For a finite matroid secretary instance and a causal strategy,
average the total weight it accepts over the uniform arrival law. Every subset of the order
space is measurable. The definition does not assume feasibility; for a feasible strategy the
resulting weight is the objective compared with `opt`. For an empty ground type the payoff is
zero. -/
noncomputable def Instance.expectedWeight (P : Instance E) (A : Strategy (E × ℝ≥0) Bool) : ℝ := by
  letI : MeasurableSpace (ArrivalOrder E) := ⊤
  letI : MeasurableSingletonClass (ArrivalOrder E) := ⟨fun _ ↦ trivial⟩
  exact (arrivalLaw E).expect fun σ ↦ ∑ e ∈ accepted A (P.arrivals σ), (P.weight e : ℝ)

/-- **Well-behaved weights.** The weights of a finite matroid secretary instance are
well behaved if any two distinct elements with the same weight both have weight zero. -/
def Instance.WellBehaved (P : Instance E) : Prop :=
  ∀ ⦃e f : E⦄, e ≠ f → P.weight e = P.weight f → P.weight e = 0

/-- **Classical secretary case.** A finite matroid secretary instance has a rank-one uniform
matroid if its ground type is nonempty and its independent sets have at most one element,
with every such set independent. -/
def Instance.IsRankOne (P : Instance E) : Prop :=
  Nonempty E ∧ ∀ I : Set E, P.matroid.Indep I ↔ I.Subsingleton

/-- **Unit-capacity partition case.** A finite matroid secretary instance with block labels
`block : E → B` is unit-capacity partition if its independent sets contain at most one element
of each block, and every such set is independent. Unused labels do not contribute blocks. -/
def Instance.IsUnitCapacityPartition {B : Type*} (P : Instance E) (block : E → B) : Prop :=
  ∀ I : Set E, P.matroid.Indep I ↔ Set.InjOn block I

/-- **Transversal case.** Given a finite bipartite graph with left vertices `Fin a`, right
vertices `Fin b` and adjacency lists `adj`, the independent sets of the instance on `Fin a`
are exactly the sets of left endpoints of matchings of this graph. No positive size or degree
assumption is made on either side. -/
def Instance.IsTransversal {a b : ℕ} (P : Instance (Fin a)) (adj : Fin a → List (Fin b)) : Prop :=
  ∀ I : Finset (Fin a), P.matroid.Indep (I : Set (Fin a)) ↔
    ∃ m : Finset (Fin a × Fin b),
      Cslib.Algorithms.Lean.BipartiteMatching.IsMatching adj m ∧ m.image Prod.fst = I

end Cslib.Algorithms.Lean.Online.MatroidSecretary
