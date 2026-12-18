/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Order.SplitInterval.Records
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-!
# The ordered compact line of cut records
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace unitInterval
open scoped Topology
namespace Topology.SplitInterval

local notation "O" => Set.Ioo (0 : ℝ) 1
local notation "R(" S ")" => {p // p ∈ records S}

variable {S : Set O}

lemma base_lt {p q : R(S)} (h : base p < base q) : p < q := by
  apply lt_of_le_of_ne _ (fun e => h.ne (congrArg base e))
  refine ⟨h.le, fun s => ?_⟩
  by_cases l : base p < level s
  · rw [show p.val.2 s = false from bit_before l]; exact Bool.false_le _
  · rw [show q.val.2 s = true from bit_after ((le_of_not_gt l).trans_lt h)]; exact Bool.le_true _

lemma mark_mono (S : Set O) (x : I) : mark S x false ≤ mark S x true := by
  refine ⟨le_rfl, fun s => ?_⟩
  by_cases e : x = level s
  · subst x; change bit (mark S (level s) false) s ≤ bit (mark S (level s) true) s
    simp only [own_bit]; decide
  · exact (equal_off (p := mark S x false) (q := mark S x true) rfl s e).le

lemma compare (p q : R(S)) : p ≤ q ∨ q ≤ p := by
  obtain h | h | h := lt_trichotomy (base p) (base q)
  · exact Or.inl (base_lt h).le
  · obtain ⟨a, ha⟩ := mark_cases p; obtain ⟨b, hb⟩ := mark_cases q; rw [h] at ha
    conv_lhs => rw [ha, hb]
    conv_rhs => rw [ha, hb]
    cases a <;> cases b <;>
      first | exact Or.inl le_rfl | exact Or.inl (mark_mono ..) | exact Or.inr (mark_mono ..)
  · exact Or.inr (base_lt h).le

/-- **The order of a partially split interval.** The linear order on the records of the $S$-split
interval given by coordinatewise comparison: $(x,\beta)\le(y,\gamma)$ when $x\le y$ and
$\beta_s\le\gamma_s$ for every $s\in S$, with $0<1$. This is the product order of
$[0,1]\times\{0,1\}^S$ restricted to records, where any two records are comparable.

Source: introduced here, for the partially split intervals of this module. -/
@[implicit_reducible]
def splitOrder (S : Set O) : LinearOrder (R(S)) := by
  classical
  apply IsChain.linearOrder
  rintro a ha b hb different
  rcases compare (⟨a, ha⟩ : R(S)) (⟨b, hb⟩ : R(S)) with h | h
  · exact Or.inl (lt_of_le_of_ne h different)
  · exact Or.inr (lt_of_le_of_ne h different.symm)

attribute [local instance] splitOrder

lemma ordered_topology (S : Set O) : OrderTopology (R(S)) := by
  have : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩
  let t : TopologicalSpace (R(S)) := inferInstance
  have le : t ≤ Preorder.topology (R(S)) := by
    apply le_generateFrom; rintro _ ⟨v, rfl | rfl⟩
    · have cl : IsClosed[t] (Iic v) :=
        (isClosed_Iic (a := v.val)).preimage continuous_subtype_val
      rw [← compl_Iic]; exact cl.isOpen_compl
    · have cl : IsClosed[t] (Ici v) :=
        (isClosed_Ici (a := v.val)).preimage continuous_subtype_val
      rw [← compl_Ici]; exact cl.isOpen_compl
  have ut2 : @T2Space (R(S)) (Preorder.topology (R(S))) := by
    let : TopologicalSpace (R(S)) := Preorder.topology (R(S))
    have : OrderTopology (R(S)) := ⟨rfl⟩
    infer_instance
  have quot := @Topology.IsQuotientMap.of_surjective_continuous (R(S)) (R(S)) t
    (Preorder.topology (R(S))) (compactSpace S) ut2 id surjective_id (continuous_id_of_le le)
  obtain ⟨⟨eq⟩, _⟩ := quot
  exact ⟨(show t.coinduced id = t from @coinduced_id _ t).symm.trans eq.symm⟩

/-- **The cut-record topology is the compact order topology of the partially split interval.**
For $S\subseteq(0,1)$, give the $S$-split interval, the compatible cut records with the subspace
topology of $[0,1]\times\{0,1\}^S$ ($\{0,1\}$ discrete), the linear order of coordinatewise
comparison of records. Then this space is compact and its topology is the order topology. A
record with smaller base coordinate comes strictly first, and over every $x\in[0,1]$ the lower
mark is at most the upper mark.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§7′7, 7.P and 7.12, printed p. 39, for context on the order topology only.
The result for partially split intervals is derived here. -/
theorem compact_order (S : Set O) : CompactSpace (R(S)) ∧ OrderTopology (R(S)) ∧
    (∀ p q : R(S), base p < base q → p < q) ∧ ∀ x, mark S x false ≤ mark S x true :=
  ⟨compactSpace S, ordered_topology S, fun _ _ h => base_lt h, mark_mono S⟩

end Topology.SplitInterval
