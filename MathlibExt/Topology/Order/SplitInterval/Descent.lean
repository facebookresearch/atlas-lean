/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Order.SplitInterval.JumpSets
public import MathlibExt.Topology.Order.SplitInterval.Forget
import Mathlib.Tactic

/-!
# The least retained set for a continuous map
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace unitInterval
open scoped Topology
namespace Topology.SplitInterval

local notation "O" => Set.Ioo (0 : ℝ) 1
local notation "R(" S ")" => {p // p ∈ records S}

variable {S T : Set O} {Y : Type*} [TopologicalSpace Y]

private lemma through {f : C(R(S), Y)} (h : T ⊆ S) (cover : jumps f ⊆ T) :
    Function.FactorsThrough f (forget h) := by
  intro p q eq; have baseEq : base p = base q := congrArg (base (S := T)) eq
  by_contra diff
  have big : ∃ t : S, bit p t ≠ bit q t := by
    by_contra! all; exact diff (congrArg f (eq_record baseEq all))
  obtain ⟨t, ht⟩ := big
  have lv : base p = level t := by_contra fun ne => ht (equal_off baseEq t ne)
  have pEq := at_cut p t lv; have qEq := at_cut q t (baseEq.symm.trans lv)
  have j : t.val ∈ jumps f := by
    rw [pEq, qEq] at diff
    cases l : bit p t <;> cases m : bit q t <;> simp [l, m] at ht diff ⊢ <;> tauto
  have tt : t.val ∈ T := cover j
  exact ht (congrArg (fun a => bit a (⟨t.val, tt⟩ : T)) eq)

/-- **A map descends uniquely through precisely the partial splits retaining its jumps.**
For $T\subseteq S$, a continuous map on the $S$-split interval admits a unique continuous
factor on the $T$-split interval, with equality after the marked collapse, if and only if
$T$ contains every coordinate at which the images of the two marks differ. This criterion
requires no separation hypothesis on the target.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§7′7, 7.P and 7.12, printed p. 39, for context on the order topology only.
The result for partially split intervals is derived here. -/
theorem descend_iff (h : T ⊆ S) (f : C(R(S), Y)) :
    (∃! g : C(R(T), Y), g.comp (forget h) = f) ↔ jumps f ⊆ T := by
  constructor
  · rintro ⟨g, e, _⟩ s js; by_contra miss
    let t : S := ⟨s, jumps_subset f js⟩
    have eq := (twin_eq_iff h t).mpr miss
    apply js; rw [← e]; exact congrArg g eq
  · intro ok; let hq := erase_quotient h
    refine ⟨hq.lift f (through h ok), hq.lift_comp .., ?_⟩
    intro g eg; ext y; obtain ⟨p, rfl⟩ := onto h y
    exact (congrArg (fun k : C(R(S), Y) => k p) eg).trans
      (congrArg (fun k : C(R(S), Y) => k p) (hq.lift_comp f (through h ok))).symm

lemma least_factor {M : Type*} [MetricSpace M] (f : C(R(S), M)) :
    (jumps f).Countable ∧ ∃! g : C(R(jumps f), M), g.comp (forget (jumps_subset f)) = f :=
  ⟨(countable_jumps f).1, (descend_iff _ f).mpr Subset.rfl⟩

end Topology.SplitInterval
