/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Relation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Return bottlenecks in stationary flows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition rows and stationary laws, pp. 35–37; §4.1.3, edge boundaries, pp. 88–89. Vadhan
describes stationary walks and edge expansion. This quantitative directed return-path certificate
is derived from circulation balance, not a spectral expansion hypothesis.
-/

@[expose] public section
namespace MathlibExt.Probability.StationaryFlowReturnBottleneck
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Flow leaving a set.** Count directed mass from a chosen set to its complement,
not including flow between two vertices on the same side. For a stationary walk the flow
on an ordered pair is the stationary mass at its start times its transition probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition rows and stationary laws, pp. 35–37; §4.1.3, edge boundaries, pp. 88–89.
Vadhan counts directed edge boundaries. Here the weights may be arbitrary nonnegative balanced
flows. -/
noncomputable def outflow (F : V → V → ℝ) (S : Finset V) := ∑ i ∈ S,∑ j ∈ Sᶜ,F i j

/-- **A balanced directed table has equal cut flows.** Over a finite vertex set, if
each row total equals the same vertex's column total, the outgoing and incoming flows of
every cut agree. No symmetry of individual edges is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition rows and stationary laws, pp. 35–37; §4.1.3, edge boundaries, pp. 88–89. The
source describes regular digraphs and stationary rows. The weighted cut identity is used here to
quantify a return route. -/
theorem cut (F : V → V → ℝ) (bal : ∀ i, (∑ j, F i j) = ∑ j, F j i) (S : Finset V) :
    outflow F S=outflow F Sᶜ := by
  have e := sum_congr (s₁ := S) rfl (fun i _ ↦ bal i)
  simp_rw [← sum_add_sum_compl S (fun j ↦ F _ j)] at e
  have split i : (∑ j,F j i)=(∑ j ∈ S,F j i)+(∑ j ∈ Sᶜ,F j i) := (sum_add_sum_compl ..).symm
  simp_rw [split,sum_add_distrib] at e
  rw [sum_comm (s := S) (t := S) (f := fun i j ↦ F j i)] at e
  unfold outflow; rw [compl_compl,sum_comm (s := Sᶜ) (t := S)]; linarith

/-- **Quantitative return path.** In a finite nonnegative circulation with a positive
edge $u\to v$, take a threshold $t$. For each cut separating $v$ from $u$, assume its
number of ordered outward vertex pairs times $t$ is at most the flow on $u\to v$. Then $v$
can return to $u$ using only edges at least the threshold. For instance, on $N$ vertices
one can take the edge mass divided by $N^2$. Intermediate vertices need not have positive
mass outside the reached component. The reflexive case also permits a zero-step return.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition rows and stationary laws, pp. 35–37; §4.1.3, edge boundaries, pp. 88–89.
Vadhan treats stationary walks and directed edge boundaries. The bottleneck certificate is
derived without a mixing or irreducibility hypothesis. -/
theorem returnPath (F : V → V → ℝ) (nn : ∀ i j, 0 ≤ F i j)
    (bal : ∀ i, (∑ j, F i j) = ∑ j, F j i) (u v : V) (t : ℝ)
    (cap : ∀ S : Finset V,v ∈ S → u ∉ S → (S.card:ℝ)*Sᶜ.card*t ≤ F u v) :
    Relation.ReflTransGen (fun i j ↦ t ≤ F i j) v u := by
  classical
  by_contra no
  let S := univ.filter (fun i ↦ Relation.ReflTransGen (fun i j ↦ t ≤ F i j) v i)
  have sv : v ∈ S := mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩
  have su : u ∉ S := fun m ↦ no (mem_filter.mp m).2
  have ne : Sᶜ.Nonempty := ⟨u,mem_compl.mpr su⟩
  have bound i (hi : i ∈ S) : (∑ j ∈ Sᶜ,F i j)<∑ _j ∈ Sᶜ,t := by
    apply sum_lt_sum_of_nonempty ne; intro j hj; apply lt_of_not_ge; intro heavy
    exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.tail heavy⟩)
  have strict := sum_lt_sum_of_nonempty (show S.Nonempty from ⟨v,sv⟩) bound
  have incoming : F u v ≤ outflow F Sᶜ := by
    unfold outflow; rw [compl_compl]; apply le_trans _ (single_le_sum (f := fun i ↦ ∑ j ∈ S,F i j)
      (fun i _ ↦ sum_nonneg (fun j _ ↦ nn i j)) (mem_compl.mpr su))
    exact single_le_sum (fun j _ ↦ nn u j) sv
  rw [← cut F bal] at incoming
  simp only [sum_const,nsmul_eq_mul] at strict
  change F u v ≤ ∑ i ∈ S,∑ j ∈ Sᶜ,F i j at incoming
  nlinarith [cap S sv su]

end MathlibExt.Probability.StationaryFlowReturnBottleneck
