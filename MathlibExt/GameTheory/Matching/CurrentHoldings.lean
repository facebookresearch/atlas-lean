/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.HousingMarket
public import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Trading current holdings versus reclaiming original houses

An allocation is a bijection. When a coalition permutes its current houses, outsiders can
keep theirs. This need not hold if the coalition instead claims the houses it originally owned.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §10.4, p. 186, and Exercise 10.15, p. 192. The exercise
asks for the implication and gives the two-agent common-favorite counterexample. The Pareto
and single-cycle characterizations and the common-order generalization are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.HousingMarket

open Finset Equiv.Perm

variable {A H : Type*} [Finite A] [Nonempty A] (M : HousingMarket A H)

/-- **A Pareto improvement of an allocation.**
In a finite nonempty housing market with distinct houses, strict total preferences and
bijective allocations, $y$ improves on $x$ when each agent either keeps the same house or
strictly prefers the house in $y$, and at least one agent strictly prefers the new house.
This comparison does not refer to original ownership.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §10.4, p. 186, permits unchanged members and requires
a change. This whole-population comparison for Exercise 10.15, p. 192, is defined here. -/
def ImprovesAllocation (x y : A ≃ H) : Prop :=
  (∀ i, y i = x i ∨ (M.pref i).lt (y i) (x i)) ∧ ∃ i, (M.pref i).lt (y i) (x i)

/-- **The same preferences with current ownership.**
In a finite nonempty housing market with strict total preferences, take a bijective current
assignment $x$. Keep every preference order but give agent $i$ ownership of $x(i)$ instead of
its original house. A coalition in this new market can trade only its members' current houses.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 10.15, p. 192, asks about trading assigned
rather than originally owned offices. This change of endowment is its representation here. -/
def atAllocation (x : A ≃ H) : HousingMarket A H := { M with endowment := x }

private lemma grand_of_improvement {x y : A ≃ H} (hy : M.ImprovesAllocation x y) :
    ∃ S, M.WeaklyBlocks x S := by
  classical
  let _ := Fintype.ofFinite A
  let U : Finset A := univ
  let e : U ≃ A := Equiv.subtypeUnivEquiv (by intro a; exact mem_univ a)
  let σ : Equiv.Perm U := (e.trans (y.trans M.endowment.symm)).trans e.symm
  have assign (i : U) : M.endowment (σ i) = y i := by
    change M.endowment (e (e.symm (M.endowment.symm (y i)))) = y i
    simp
  obtain ⟨i, hi⟩ := hy.2
  refine ⟨U, univ_nonempty, σ, fun j => ?_, ⟨i, mem_univ i⟩, ?_⟩
  · rw [assign]; exact hy.1 j
  · rw [assign]; exact hi

/-- **A current-house coalition can improve exactly without moving outsiders.**
Fix a bijective allocation $x$ and a set $S$ of agents in a finite nonempty strict housing
market. Members of $S$ can permute their houses under $x$, leaving every member weakly better
off and at least one strictly better off, exactly when some global bijective Pareto improvement
agrees with $x$ outside $S$. An empty coalition cannot satisfy either condition.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 10.15, p. 192, asks about redistributing current
offices. This equivalence for each specified coalition is proved here. -/
theorem current_block_iff_fixed_outside (x : A ≃ H) (S : Finset A) :
    (M.atAllocation x).WeaklyBlocks x S ↔
      ∃ y, M.ImprovesAllocation x y ∧ ∀ i ∉ S, y i = x i := by
  classical
  constructor
  · rintro ⟨_, σ, weak, i, strict⟩
    let f : Equiv.Perm A := Equiv.Perm.ofSubtype σ
    have outside (j : A) (hj : j ∉ S) : x (f j) = x j :=
      congrArg x (ofSubtype_apply_of_not_mem σ hj)
    refine ⟨f.trans x, ⟨fun j => ?_, i.val, ?_⟩, outside⟩
    · change x (f j) = x j ∨ (M.pref j).lt (x (f j)) (x j)
      by_cases hj : j ∈ S
      · rw [show f j = (σ ⟨j, hj⟩).val from ofSubtype_apply_of_mem σ hj]; exact weak ⟨j, hj⟩
      · exact .inl (outside j hj)
    · change (M.pref i).lt (x (f i)) (x i); rw [show f i = (σ i).val from ofSubtype_apply_coe σ i]
      exact strict
  · rintro ⟨y, ⟨weak, i, gain⟩, outside⟩
    let f : Equiv.Perm A := y.trans x.symm
    have value (j : A) : x (f j) = y j := x.apply_symm_apply _
    have fixed (j : A) (hj : j ∉ S) : f j = j := x.injective ((value j).trans (outside j hj))
    have closed (j : A) : f j ∈ S ↔ j ∈ S := by
      by_cases hj : j ∈ S
      · refine ⟨fun _ => hj, fun _ => ?_⟩
        by_contra h; exact h ((f.injective (fixed (f j) h)).symm ▸ hj)
      · rw [fixed j hj]
    have hi : i ∈ S := by
      by_contra hn; rw [outside i hn] at gain; exact (M.pref i).irrefl _ gain
    refine ⟨⟨i, hi⟩, f.subtypePerm closed, fun j => ?_, ⟨i, hi⟩, ?_⟩
    · change x (f j) = x j ∨ (M.pref j).lt (x (f j)) (x j)
      rw [value]; exact weak j
    · change (M.pref i).lt (x (f i)) (x i); rwa [value]

/-- **Current-house coalitions and Pareto improvements coincide.**
Fix any bijective allocation $x$ in a finite nonempty strict housing market. Some nonempty
coalition can permute its current houses so all members weakly gain and at least one strictly
gains if and only if some bijection on the entire population Pareto improves on $x$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 10.15, p. 192, asks for the current-holdings
implication. The equivalence with global bijective Pareto improvement is proved here. -/
theorem current_block_iff_improvement (x : A ≃ H) :
    (∃ S, (M.atAllocation x).WeaklyBlocks x S) ↔ ∃ y, M.ImprovesAllocation x y := by
  constructor
  · rintro ⟨S, h⟩; obtain ⟨y, hy, _⟩ := (M.current_block_iff_fixed_outside x S).mp h
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩; exact grand_of_improvement (M.atAllocation x) (x := x) (y := y) hy

/-- **Endowment stability implies Pareto efficiency of current holdings.**
In a finite nonempty strict housing market with bijective endowment and allocation $x$, assume
no nonempty coalition can permute its original endowments, leaving each member weakly better
off than at $x$ and some member strictly better off. Then neither a global Pareto improvement
nor a coalition improvement by redistributing only current holdings is possible. Members who
keep the same house are permitted in each weak block; strict gain by all is not assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §10.4, p. 186, defines original-endowment stability.
Exercise 10.15, p. 192, asks for the implication to the current-office test; it is proved here. -/
theorem strictCore_current_efficiency {x : A ≃ H} (hx : x ∈ M.strictCore) :
    (¬ ∃ y, M.ImprovesAllocation x y) ∧ x ∈ (M.atAllocation x).strictCore := by
  have no : ¬ ∃ y, M.ImprovesAllocation x y := by
    rintro ⟨y, hy⟩; obtain ⟨S, hS⟩ := grand_of_improvement M hy; exact hx S hS
  exact ⟨no, fun S h => no ((M.current_block_iff_improvement x).mp ⟨S, h⟩)⟩

/-- **Improving single-cycle criterion for current holdings.**
In a finite nonempty strict housing market let $x$ be any bijection of agents to houses. A
Pareto improvement exists exactly when a permutation with one nontrivial cycle, fixing all
other agents, makes every moved agent strictly prefer the current house of its successor to
its own. No price, top-choice condition or trading algorithm is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 10.15, p. 192, asks about trading current
offices. This characterization by a single improving exchange cycle is derived here. -/
theorem improvement_iff_single_cycle (x : A ≃ H) : (∃ y, M.ImprovesAllocation x y) ↔
    ∃ f : Equiv.Perm A, f.IsCycle ∧ ∀ j, f j ≠ j → (M.pref j).lt (x (f j)) (x j) := by
  classical
  constructor
  · rintro ⟨y, weak, i, gain⟩
    let f : Equiv.Perm A := y.trans x.symm
    have assign (j : A) : x (f j) = y j := x.apply_symm_apply _
    have moved : f i ≠ i := by intro e; rw [← assign, e] at gain; exact (M.pref i).irrefl _ gain
    refine ⟨f.cycleOf i, f.isCycle_cycleOf moved, fun j h => ?_⟩
    by_cases same : f.SameCycle i j
    · have eq : f.cycleOf i j = f j := by rw [cycleOf_apply, ite_eq_left same]
      rw [eq, assign]
      apply (weak j).resolve_left
      exact fun e => h (eq.trans (x.injective ((assign j).trans e)))
    · exact (h (cycleOf_apply_of_not_sameCycle same)).elim
  · rintro ⟨f, cycle, gain⟩
    have moved : ∃ i, f i ≠ i := by
      by_contra! h; exact cycle.ne_one (Equiv.ext h)
    obtain ⟨i, hi⟩ := moved
    refine ⟨f.trans x, fun j => ?_, i, gain i hi⟩
    by_cases fixed : f j = j
    · exact .inl (congrArg x fixed)
    · exact .inr (gain j fixed)

/-- **Unchanged coalition members can be dropped for current-house trades.**
For any bijective allocation in a finite nonempty strict housing market, the existence of a
nonempty current-house coalition making everyone weakly better off and someone strictly
better off is equivalent to the existence of a nonempty current-house coalition in which
*every* participant strictly improves. The two coalitions need not have the same membership.
This assertion concerns houses currently held, not the original-endowment comparison.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §10.4, p. 186, allows unchanged members. Exercise 10.15,
p. 192, asks about current offices. Their equivalence for current holdings is proved here. -/
theorem current_block_iff_all_strict (x : A ≃ H) :
    (∃ S, (M.atAllocation x).WeaklyBlocks x S) ↔ ∃ T, (M.atAllocation x).StrictlyBlocks x T := by
  classical
  let _ := Fintype.ofFinite A
  constructor
  · intro h; obtain ⟨f, cyc, improves⟩ := (M.improvement_iff_single_cycle x).mp
      ((M.current_block_iff_improvement x).mp h)
    have ne : f.support.Nonempty := by
      by_contra! he; apply cyc.ne_one; ext i
      by_contra hn
      have hm := Equiv.Perm.mem_support.mpr hn; exact (Finset.notMem_empty i) (he ▸ hm)
    refine ⟨f.support, ne, f.subtypePerm (fun i => f.apply_mem_support), fun i => ?_⟩
    exact improves i (Equiv.Perm.mem_support.mp i.property)
  · rintro ⟨T, ht⟩; exact ⟨T, ht.weaklyBlocks⟩

/-- **Common strict rankings separate the two notions on any finite market.**
For a finite nonempty set of agents with bijective endowments, suppose every agent strictly
prefers smaller values of the same injective natural rank of houses. Every bijective
allocation is Pareto efficient, but one is in the strict core for original endowments exactly
when it is the endowment itself. Hence any different assignment passes the current-house
improvement test while failing the original-house test. This includes the two-agent example.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 10.15, p. 192, itself gives the two-agent
common-favorite separation. Its extension to arbitrary finite common rank orders is proved here. -/
theorem common_order (rank : H → ℕ) (inj : Function.Injective rank)
    (agree : ∀ i h k, (M.pref i).lt h k ↔ rank h < rank k) (x : A ≃ H) :
    (¬ ∃ y, M.ImprovesAllocation x y) ∧ x ∈ (M.atAllocation x).strictCore ∧
      (x ∈ M.strictCore ↔ x = M.endowment) := by
  classical
  let _ := Fintype.ofFinite A
  let _ : Fintype H := Fintype.ofEquiv A M.endowment
  have efficient (z : A ≃ H) : ¬ ∃ y, M.ImprovesAllocation z y := by
    rintro ⟨y, weak, j, gain⟩
    have le (i : A) : rank (y i) ≤ rank (z i) :=
      (weak i).elim (fun e => (congrArg rank e).le) (fun h => ((agree ..).mp h).le)
    have lt := sum_lt_sum (s := (univ : Finset A)) (fun i _ => le i)
      ⟨j, mem_univ _, (agree ..).mp gain⟩
    rw [y.sum_comp rank, z.sum_comp rank] at lt; exact lt_irrefl _ lt
  have current (z : A ≃ H) : z ∈ (M.atAllocation z).strictCore :=
    fun S h => efficient z ((M.current_block_iff_improvement z).mp ⟨S, h⟩)
  refine ⟨efficient x, current x, ?_⟩
  constructor
  · intro hx
    have le (i : A) : rank (x i) ≤ rank (M.endowment i) := by
      apply le_of_not_gt; intro h
      exact M.not_prefers_endowment_of_mem_weakCore (M.strictCore_subset_weakCore hx) i
        ((agree ..).mpr h)
    have eq : ∑ i, rank (x i) = ∑ i, rank (M.endowment i) :=
      (x.sum_comp rank).trans (M.endowment.sum_comp rank).symm
    exact Equiv.ext fun i => inj ((sum_eq_sum_iff_of_le (fun j _ => le j)).mp eq i (mem_univ i))
  · rintro rfl; exact current M.endowment

/-- **Two agents suffice for a strict separation.**
With agents and houses labeled $0,1$, give each agent its own labeled house. Both strictly
prefer house zero. Swapping the houses leaves no Pareto improvement and no profitable trade of
current houses. Nevertheless agent zero alone can strictly gain by reclaiming its endowment;
the swapped allocation is outside the original strict core. The endowment is the only stable
allocation under original ownership.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 10.15, p. 192, gives this two-agent example
and its conclusions. The labels, explicit singleton block and formal verification are ours. -/
theorem two_agent_separation : ∃ M : HousingMarket (Fin 2) (Fin 2),
    M.endowment = Equiv.refl _ ∧ (∀ i, (M.pref i).lt 0 1) ∧
    (∀ x, x ∈ M.strictCore ↔ x = M.endowment) ∧
    (let x := Equiv.swap (0 : Fin 2) 1
     (¬ ∃ y, M.ImprovesAllocation x y) ∧ x ∈ (M.atAllocation x).strictCore ∧
       M.StrictlyBlocks x {0} ∧ x ∉ M.strictCore) := by
  let N : HousingMarket (Fin 2) (Fin 2) :=
    ⟨Equiv.refl _, fun _ => StableMechanism.rankOrder Fin.val Fin.val_injective⟩
  have h (x : Equiv.Perm (Fin 2)) := N.common_order Fin.val Fin.val_injective
    (fun _ _ _ => Iff.rfl) x
  let f := Equiv.swap (0 : Fin 2) 1
  have block : N.StrictlyBlocks f {0} := (N.strictlyBlocks_singleton_iff f 0).mpr (by decide)
  exact ⟨N, rfl, fun _ => (by decide : (0 : ℕ) < 1), fun x => (h x).2.2, (h f).1, (h f).2.1, block,
    fun core => core {0} block.weaklyBlocks⟩

end MathlibExt.GameTheory.Matching.HousingMarket
