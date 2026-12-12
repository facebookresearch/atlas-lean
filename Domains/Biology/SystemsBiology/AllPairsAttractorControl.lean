/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.AttractorsReachability
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Order.Minimal
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Decomposition of single-step all-pairs attractor control

Controls are sets of available coordinates, not perturbations that must all be applied.
The basin used on a block is the projection of the global strong basin: a local witness
need not extend compatibly with the witnesses chosen on other blocks.
-/

@[expose] public section

namespace BooleanNetworkControl

open WantedExt.Biology.AttractorsReachabilityWanted (IsAttractor forwardReachable)

/-- For a Boolean update map `f` on `n` bits, an asynchronous step chooses one coordinate
and replaces its bit by the corresponding output of `f` at the old state. A step that
leaves the state unchanged is allowed when a chosen coordinate is already stable.

Sources: A. Baudin, S. Paul, C. Su and J. Pang, *Controlling large Boolean networks with
single-step perturbations*, §2, https://doi.org/10.1093/bioinformatics/btz371. -/
def asyncStep {n : ℕ} (f : (Fin n → Bool) → Fin n → Bool) (s t : Fin n → Bool) : Prop :=
  ∃ i, Function.update s i (f s i) = t

/-- An attractor of an `n`-bit update map `f` is a nonempty set of states equal to the
forward reachable set of each of its members under asynchronous updates (a bottom strongly
connected component). Reachability includes the empty path.

Sources: Baudin, Paul, Su and Pang, §2, https://doi.org/10.1093/bioinformatics/btz371. -/
abbrev Attractor {n : ℕ} (f : (Fin n → Bool) → Fin n → Bool) :=
  {A : Set (Fin n → Bool) // IsAttractor (asyncStep f) A}

/-- For an attractor `A` of the asynchronous Boolean network `f`, its strong basin consists
of the states from which a state of `A` is reachable and no state of a different attractor
is reachable. In particular, the exclusivity test ranges over *all* attractors of `f`.

Sources: Baudin, Paul, Su and Pang, §2, https://doi.org/10.1093/bioinformatics/btz371. -/
def strongBasin {n : ℕ} {f : (Fin n → Bool) → Fin n → Bool} (A : Attractor f) :
    Set (Fin n → Bool) :=
  {s | (∃ t ∈ A.val, Relation.ReflTransGen (asyncStep f) s t) ∧
    ∀ B : Attractor f, (∃ t ∈ B.val, Relation.ReflTransGen (asyncStep f) s t) → B = A}

/-- The instantaneous perturbation of a Boolean state `s` by a set `D` of coordinates negates
exactly those bits in `D`, using the original state for all the flips.

Sources: Baudin, Paul, Su and Pang, §2, https://doi.org/10.1093/bioinformatics/btz371. -/
def flip {n : ℕ} (D : Finset (Fin n)) (s : Fin n → Bool) : Fin n → Bool :=
  D.piecewise (fun i => !(s i)) s

/-- For sets `sources` and `targets` of attractors of an asynchronous Boolean network `f`,
`C` is an all-pairs control if, for each distinct source-target pair and each state of the
source, some subset of `C` flips that state into the strong basin of the target.

Sources: Baudin, Paul, Su and Pang, §3, https://doi.org/10.1093/bioinformatics/btz371. -/
def IsAllPairsControl {n : ℕ} {f : (Fin n → Bool) → Fin n → Bool}
    (sources targets : Set (Attractor f)) (C : Finset (Fin n)) : Prop :=
  ∀ A ∈ sources, ∀ B ∈ targets, A ≠ B → ∀ s ∈ A.val,
    ∃ D ⊆ C, flip D s ∈ strongBasin B

/-- For source and target attractor families of `f`, a control `C` on a block `V` is a
subset of `V`. For each distinct pair of original attractors and each source state, some
subset of `C` flips that state to agree *on `V`* with a state of the target's strong basin.
This is membership in the projected basin, not in a basin computed from restricted dynamics.

Sources: Baudin, Paul, Su and Pang, §3.1, https://doi.org/10.1093/bioinformatics/btz371. -/
def IsBlockControl {n : ℕ} {f : (Fin n → Bool) → Fin n → Bool}
    (sources targets : Set (Attractor f)) (V C : Finset (Fin n)) : Prop :=
  C ⊆ V ∧ ∀ A ∈ sources, ∀ B ∈ targets, A ≠ B → ∀ s ∈ A.val,
    ∃ D ⊆ C, ∃ t ∈ strongBasin B, ∀ i ∈ V, flip D s i = t i

/-- For any Boolean network, source and target attractor families, and global all-pairs
control `C`, its intersection with any coordinate set `V` controls the projected problem
on `V`. Neither minimality of `C` nor a partition of the other coordinates is needed.

Sources: Baudin, Paul, Su and Pang, §3.1, proof of Proposition 1,
https://doi.org/10.1093/bioinformatics/btz371. -/
theorem IsAllPairsControl.onBlock {n : ℕ} {f : (Fin n → Bool) → Fin n → Bool}
    {sources targets : Set (Attractor f)} {C : Finset (Fin n)}
    (hC : IsAllPairsControl sources targets C) (V : Finset (Fin n)) :
    IsBlockControl sources targets V (C ∩ V) := by
  refine ⟨Finset.inter_subset_right, ?_⟩
  intro A hA B hB hne s hs
  obtain ⟨D, hD, ht⟩ := hC A hA B hB hne s hs
  refine ⟨D ∩ V, Finset.inter_subset_inter hD (Finset.Subset.refl _), flip D s, ht, ?_⟩
  intro i hi
  simp [flip, Finset.piecewise, hi]

/-- **Decomposition of minimum all-pairs attractor control.** For a nonempty finite Boolean
network, fix sets of source and target attractors, a minimum-cardinality global all-pairs
control `C`, and a partition of all coordinates into disjoint nonempty blocks. On each
block the restriction of `C` is a control, and the union of these restrictions is `C`.
For any choice of minimum-cardinality projected controls, their sizes sum to at most `|C|`.
Local minimality of the restrictions is not asserted: Example 2 distinguishes the two.

Sources: Baudin, Paul, Su and Pang, *Controlling large Boolean networks with single-step
perturbations*, Bioinformatics 35 (2019), §3.1, projection argument in Proposition 1,
Algorithm 1 and Example 2, https://doi.org/10.1093/bioinformatics/btz371. -/
theorem minimumControl_decomposition {n : ℕ} {f : (Fin (n + 1) → Bool) → Fin (n + 1) → Bool}
    {sources targets : Set (Attractor f)} {C : Finset (Fin (n + 1))}
    (hC : MinimalFor (IsAllPairsControl sources targets) Finset.card C)
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    (∀ V ∈ P.parts, IsBlockControl sources targets V (C ∩ V)) ∧
      C = P.parts.biUnion (fun V => C ∩ V) ∧
      ∀ L : Finset (Fin (n + 1)) → Finset (Fin (n + 1)),
        (∀ V ∈ P.parts, MinimalFor (IsBlockControl sources targets V) Finset.card (L V)) →
        ∑ V ∈ P.parts, (L V).card ≤ C.card := by
  have hU : P.parts.biUnion (fun V => C ∩ V) = C := by
    simpa only [id_eq, P.biUnion_parts, Finset.inter_univ] using
      (Finset.inter_biUnion C P.parts id).symm
  refine ⟨fun V _ => hC.prop.onBlock V, hU.symm, ?_⟩
  intro L hL
  have hd : (P.parts : Set _).PairwiseDisjoint (fun V => C ∩ V) :=
    fun _ hV _ hW hne => (P.disjoint hV hW hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  calc
    ∑ V ∈ P.parts, (L V).card ≤ ∑ V ∈ P.parts, (C ∩ V).card :=
      Finset.sum_le_sum fun V hV => (hL V hV).le (hC.prop.onBlock V)
    _ = C.card := (Finset.card_biUnion hd).symm.trans (congrArg Finset.card hU)

end BooleanNetworkControl
