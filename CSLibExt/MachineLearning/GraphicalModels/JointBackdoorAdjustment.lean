/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.DoCalculus
public import CSLibExt.MachineLearning.GraphicalModels.Identifiability
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FieldSimp

/-!
# Back-door adjustment for sets of treatments and outcomes

The back-door formula of Pearl for a set `A` of treatment nodes and a set `B` of outcome nodes, in
a causal Bayesian network (`BayesNet`) with a finite state space. If an adjustment set `Z`
satisfies the back-door criterion (`BayesNet.BackdoorCriterion`) for every pair of a treatment
and an outcome node, then

`P(B = b | do(A = a)) = ∑_z P(Z = z) P(B = b | A = a, Z = z)`,

summed over the strata with `P(Z = z) > 0`, assuming `P(A = a, Z = z) > 0` for them. The proof
follows Pearl's derivation by the do-calculus: the law of `Z` is unchanged by the intervention
(`BayesNet.marginal_mutilateSet_of_not_isDescendant`), and Rule 2 of the do-calculus
(`BayesNet.doCalculus_rule2`) exchanges the action `do(A = a)` for the observation `A = a`
once `B` and `A` are d-separated by `Z` in the graph with the arrows out of `A` removed
(`BayesNet.dSeparated_cutOut_of_backdoorCriterion`).

## Main results

* `BayesNet.dSeparated_cutOut_of_backdoorCriterion`: the pairwise back-door criterion gives the
  d-separation of `B` from `A` by `Z` in the graph with the arrows out of `A` removed.
* `BayesNet.backdoor_adjustment_finset`: the back-door formula in one stratum `Z = z`.

## References

* J. Pearl, *Causal diagrams for empirical research*, Biometrika 82(4) (1995), 669–688.
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels

open Finset Convexity MetaMathlibExt.FiniteWeight

namespace BayesNet

variable {α : Type*} {n : ℕ}

/-- Removing the arrows into the empty set and then the arrows out of `A` leaves the arrows of `b`
that do not leave `A`. -/
private lemma edge_cutOut_mutilateSet_empty (b : BayesNet α n) (A : Finset (Fin n))
    (w x : Fin n → α) {u v : Fin n} :
    ((b.mutilateSet ∅ w).cutOut A x).Edge u v ↔ b.Edge u v ∧ u ∉ A := by
  rw [edge_cutOut_iff, edge_mutilateSet_iff]
  simp

/-- A path from a node of `A` to a node `j ∉ A`, in a network `N` whose arrows are those of `b`
not leaving `A`, is blocked by `Z` when every path of `b` from a node of `A` to `j` that begins
with an arrow into that node is blocked by `Z`: the part of the path after its last node in `A`
is such a path of `b`. -/
private lemma pathBlocked_of_backdoor (b N : BayesNet α n) {A : Finset (Fin n)}
    {Z : Set (Fin n)} (hN : ∀ u v, N.Edge u v ↔ b.Edge u v ∧ u ∉ A) {j : Fin n} (hjA : j ∉ A)
    (hbd : ∀ i ∈ A, ∀ p, b.IsPath i j p → (∃ h : 1 < p.length, b.Edge p[1] i) →
      b.PathBlocked Z p)
    {i : Fin n} (hi : i ∈ A) {q : List (Fin n)} (hq : N.IsPath i j q) : N.PathBlocked Z q := by
  classical
  obtain ⟨hnd, hch, hhd, hlast⟩ := hq
  have hlen : 0 < q.length := by
    rcases q with _ | ⟨c, q⟩
    · simp at hhd
    · simp
  have hq0 : q[0] = i := by
    rcases q with _ | ⟨c, q⟩
    · simp at hhd
    · simpa using hhd
  have hqlast : q[q.length - 1] = j := by
    rw [List.getLast?_eq_getElem?] at hlast
    rw [List.getElem?_eq_getElem (by omega)] at hlast
    simpa using hlast
  -- the last position of a node of `A`
  set T := (range q.length).filter fun t => ∃ h : t < q.length, q[t] ∈ A with hT
  have hTne : T.Nonempty := ⟨0, mem_filter.2 ⟨mem_range.2 hlen, hlen, hq0 ▸ hi⟩⟩
  set t := T.max' hTne with ht
  have htT : t ∈ T := T.max'_mem hTne
  obtain ⟨htlen, htA⟩ := (mem_filter.1 htT).2
  have hmax : ∀ s (hs : s < q.length), t < s → q[s] ∉ A := fun s hs hts hsA =>
    absurd (T.le_max' s (mem_filter.2 ⟨mem_range.2 hs, hs, hsA⟩)) (by omega)
  have ht1 : t + 1 < q.length := by
    by_contra hcon
    have heq : t = q.length - 1 := by omega
    have : q[t] = j := by simp only [heq]; exact hqlast
    exact hjA (this ▸ htA)
  -- the part of the path from position `t` on
  set r := q.drop t with hr
  have hrlen : r.length = q.length - t := List.length_drop
  have hrget : ∀ s (hs : s < r.length), r[s] = q[t + s]'(by omega) := fun s hs =>
    List.getElem_drop
  have hN_b : ∀ u v, N.Edge u v → b.Edge u v := fun u v h => ((hN u v).1 h).1
  have hNadj : ∀ u v, N.Adj u v → b.Adj u v := fun u v h =>
    h.imp (hN_b u v) (hN_b v u)
  have hstep : N.Adj q[t] q[t + 1] := List.isChain_iff_getElem.1 hch t ht1
  have hinto : b.Edge q[t + 1] q[t] := by
    rcases hstep with h | h
    · exact absurd ((hN _ _).1 h).2 (not_not.2 htA)
    · exact hN_b _ _ h
  have hrpath : b.IsPath q[t] j r := by
    refine ⟨hnd.sublist (List.drop_sublist _ _), (hch.drop t).imp fun u v h => hNadj u v h, ?_,
      ?_⟩
    · rw [hr, List.head?_drop, List.getElem?_eq_getElem htlen]
    · rw [hr, List.getLast?_drop]
      simp [show ¬q.length ≤ t by omega, hlast]
  have hr1 : 1 < r.length := by omega
  have hrinto : b.Edge r[1] q[t] := by rw [hrget 1 hr1]; exact hinto
  obtain ⟨s, hs, hblk⟩ := hbd q[t] htA r hrpath ⟨hr1, hrinto⟩
  refine ⟨t + s, by omega, ?_⟩
  rw [hrget s (by omega), hrget (s + 1) (by omega), hrget (s + 2) (by omega)] at hblk
  have e1 : t + (s + 1) = t + s + 1 := by omega
  have e2 : t + (s + 2) = t + s + 2 := by omega
  simp only [e1, e2] at hblk
  rcases hblk with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨(hN _ _).2 ⟨h1, ?_⟩, (hN _ _).2 ⟨h2, hmax _ _ (by omega)⟩, fun d hd =>
      h3 d (Relation.ReflTransGen.mono (fun u v huv => hN_b u v huv) _ _ hd)⟩
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · subst hs0
      simp only [Nat.add_zero] at h1 ⊢
      exact absurd h1 fun h => lt_asymm h.1 hinto.1
    · exact hmax _ _ (by omega)
  · exact Or.inr ⟨fun h => h1 ⟨hN_b _ _ h.1, hN_b _ _ h.2⟩, h2⟩

/-- **The pairwise back-door criterion gives a d-separation.** Let `A`, `B` and `Z` be sets of
nodes with `A` and `B` disjoint. If `Z` satisfies the back-door criterion
(`BayesNet.BackdoorCriterion`) for every pair of a node `i ∈ A` and a node `j ∈ B`, then `B` and
`A` are d-separated by `Z` in the graph of `b` with the arrows out of `A` removed, written here as
`(b.mutilateSet ∅ w).cutOut A x`, the graph in the hypothesis of `BayesNet.doCalculus_rule2` with
no action `X`.

Source: J. Pearl, *Causal diagrams for empirical research*, Biometrika 82(4) (1995), 669–688,
§3.1, Definition 3 (the back-door criterion, and its extension to two sets of nodes), and §4.4,
the remark after equation (17) that this d-separation in the graph with the arrows out of the
treatment removed is another test for the back-door condition. -/
theorem dSeparated_cutOut_of_backdoorCriterion (b : BayesNet α n) {A B Z : Finset (Fin n)}
    (w x : Fin n → α) (hAB : Disjoint A B)
    (h : ∀ i ∈ A, ∀ j ∈ B, b.BackdoorCriterion i j Z) :
    ((b.mutilateSet ∅ w).cutOut A x).DSeparated ↑B ↑A ↑(∅ ∪ Z) := by
  intro j hj i hi p hp
  rw [Finset.empty_union]
  have hjA : j ∉ A := disjoint_right.1 hAB (mem_coe.1 hj)
  have hblk := pathBlocked_of_backdoor b _ (fun u v => b.edge_cutOut_mutilateSet_empty A w x)
    hjA (fun i' hi' p' hp' he => (h i' hi' j (mem_coe.1 hj)).2 p' hp' he) (mem_coe.1 hi)
    (BayesNet.isPath_reverse _ hp)
  simpa using BayesNet.pathBlocked_reverse _ hblk

/-- **The back-door formula in one stratum.** Let `b` be a causal Bayesian network with a finite
nonempty state space `α`, and let `A`, `B`, `Z` be pairwise disjoint sets of nodes with `B`
nonempty, such that `Z` satisfies the back-door criterion (`BayesNet.BackdoorCriterion`) for every
pair of a node of `A` and a node of `B`. Let `x` be an assignment, read as treatment values on `A`,
outcome values on `B` and stratum values on `Z`, and assume `P(A = a, Z = z) > 0` if
`P(Z = z) > 0`. Then, with `b.mutilateSet A x` the network of the intervention `do(A = a)`,

`P(B = b, Z = z | do(A = a)) = P(Z = z) · P(A = a, B = b, Z = z) / P(A = a, Z = z)`.

In a stratum with `P(Z = z) = 0` both sides are `0`. Summing over the values of `Z` gives the
back-door formula for sets.

Source: J. Pearl, *Causal diagrams for empirical research*, Biometrika 82(4) (1995), 669–688,
§3.1, Definition 3 (extension to sets), Theorem 1 and equation (6); §4.3, Theorem 3, Rule 2. -/
theorem backdoor_adjustment_finset [Fintype α] [Nonempty α] (b : BayesNet α n)
    {A B Z : Finset (Fin n)} (hAB : Disjoint A B) (hAZ : Disjoint A Z) (hBZ : Disjoint B Z)
    (hB : B.Nonempty) (h : ∀ i ∈ A, ∀ j ∈ B, b.BackdoorCriterion i j Z) (x : Fin n → α)
    (hpos : marginal b.joint ↑Z x ≠ 0 → marginal b.joint ↑(A ∪ Z) x ≠ 0) :
    marginal (b.mutilateSet A x).joint ↑(B ∪ Z) x =
      marginal b.joint ↑Z x *
        (marginal b.joint ↑(B ∪ A ∪ Z) x / marginal b.joint ↑(A ∪ Z) x) := by
  classical
  have hdesc : ∀ i ∈ Z, ∀ m ∈ A, ¬b.IsDescendant m i := fun i hi m hm =>
    (h m hm hB.choose hB.choose_spec).1 i hi
  have hZ := b.marginal_mutilateSet_of_not_isDescendant A x hdesc x
  have hQ0 : ∀ y, 0 ≤ (b.mutilateSet A x).joint y := fun y =>
    (b.mutilateSet A x).toChain.joint_nonneg n y
  by_cases hP0 : marginal b.joint ↑Z x = 0
  · have h1 : marginal (b.mutilateSet A x).joint ↑(B ∪ Z) x = 0 := by
      refine le_antisymm ?_ (marginal_nonneg hQ0 _ _)
      have := marginal_le_of_subset hQ0 (subset_union_right : Z ⊆ B ∪ Z) x
      rwa [hZ, hP0] at this
    rw [h1, hP0, zero_mul]
  · have hzw := hpos hP0
    have h2 := doCalculus_rule2 b (X := ∅) (Y := B) (Z := A) (W := Z) x
      (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _) hAB.symm hBZ hAZ
      (b.dSeparated_cutOut_of_backdoorCriterion x x hAB h)
      (by rw [empty_union, hZ]; exact hP0)
      (by rw [joint_mutilateSet_empty]; exact hzw)
    rw [empty_union, joint_mutilateSet_empty, hZ,
      div_eq_iff hP0] at h2
    rw [h2]
    ring

end BayesNet

end Cslib.MachineLearning.GraphicalModels
