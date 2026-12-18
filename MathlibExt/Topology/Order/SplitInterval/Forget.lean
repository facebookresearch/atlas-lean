/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Order.SplitInterval.Records
public import Mathlib.Topology.Maps.Basic
import Mathlib.Tactic

/-!
# Collapsing an arbitrary family of twins
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace unitInterval
open scoped Topology
namespace Topology.SplitInterval

local notation "O" => Set.Ioo (0 : ℝ) 1
local notation "R(" S ")" => {p // p ∈ records S}

variable {S T : Set O}

/-- **Forgetting splits.** For $T\subseteq S\subseteq(0,1)$, the continuous map from the $S$-split
interval to the $T$-split interval that keeps the base and restricts the bits to $T$:
$(x,\beta)\mapsto(x,\beta|_T)$.

Source: introduced here, for the partially split intervals of this module. -/
@[expose]
def forget (h : T ⊆ S) : C(R(S), R(T)) where
  toFun p := ⟨(base p, fun s : T => bit p ⟨s.val, h s.property⟩),
    fun s : T => p.property ⟨s.val, h s.property⟩⟩
  continuous_toFun := (base_cont.prodMk (continuous_pi fun (s : T) =>
    bit_cont (⟨s.val, h s.property⟩ : S))).subtype_mk _

lemma forget_mark (h : T ⊆ S) (x : I) (b : Bool) : forget h (mark S x b) = mark T x b := by
  apply eq_record (p := forget h (mark S x b)) (q := mark T x b) rfl
  intro s; rfl

lemma onto (h : T ⊆ S) : Surjective (forget h) := by
  intro q; obtain ⟨b, e⟩ := mark_cases q
  exact ⟨mark S (base q) b, (forget_mark h _ _).trans e.symm⟩

lemma erase_quotient (h : T ⊆ S) : IsQuotientMap (forget h) :=
  (forget h).continuous.isClosedMap.isQuotientMap (forget h).continuous (onto h)

lemma mark_eq_of_absent {x : I} (miss : ¬ ∃ t : T, x = level t) :
    mark T x false = mark T x true := not_not.mp (mt ((marked_fibers T x).2).mp miss)

lemma twin_eq_iff (h : T ⊆ S) (s : S) :
    forget h (mark S (level s) false) = forget h (mark S (level s) true) ↔ s.val ∉ T := by
  rw [forget_mark, forget_mark, ← not_iff_not]; simp only [not_not]
  change mark T (level s) false ≠ mark T (level s) true ↔ s.val ∈ T
  refine ((marked_fibers T _).2).trans ?_
  exact ⟨fun ⟨t, e⟩ => (level_injective e).symm ▸ t.property,
    fun hs => ⟨⟨s.val, hs⟩, rfl⟩⟩

/-- **Forgetting splits is a quotient map that collapses precisely the discarded twin pairs.**
For $T\subseteq S$, restriction of the cut coordinates gives a quotient map from the
$S$-split interval to the $T$-split interval. Both marks over each coordinate go to their
corresponding marks; at a point split in $S$, they acquire equal images exactly outside $T$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§7′7, 7.P and 7.12, printed p. 39, for context on the order topology only.
The result for partially split intervals is derived here. -/
theorem collapse_marks (h : T ⊆ S) : IsQuotientMap (forget h) ∧
    (∀ x b, forget h (mark S x b) = mark T x b) ∧
    ∀ s : S, forget h (mark S (level s) false) = forget h (mark S (level s) true) ↔ s.val ∉ T :=
  ⟨erase_quotient h, forget_mark h, twin_eq_iff h⟩

end Topology.SplitInterval
