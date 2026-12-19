/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Order.SplitInterval.Metrization
import MathlibExt.Topology.Order.SplitInterval.OrderedQuotient
import Mathlib.Tactic

open Set Function Topology TopologicalSpace unitInterval Topology.SplitInterval
open scoped Topology

namespace SplitIntervalTest

local notation "O" => Set.Ioo (0 : ℝ) 1
local notation "R(" S ")" => {p // p ∈ records S}
local notation "U" => (Set.univ : Set O)
local notation "K" => Icc (toLex ((0 : ℝ), true)) (toLex ((1 : ℝ), false))

variable {S T : Set O} {M : Type*} [MetricSpace M]

example : IsClosed (records S) := records_closed S

example : CompactSpace R(S) := compactSpace S

example (x : I) (b : Bool) : base (mark S x b) = x := mark_base x b

example (s : S) (b : Bool) : bit (mark S (level s) b) s = b := own_bit s b

example (s : S) : mark S (level s) false ≠ mark S (level s) true :=
  (marked_fibers S _).2.mpr ⟨s, rfl⟩

example : mark S 0 false = mark S 0 true := by
  apply mark_eq_of_absent; rintro ⟨s, e⟩
  exact s.val.property.1.ne' (congrArg (fun x : I => x.val) e.symm)

example : mark S 1 false = mark S 1 true := by
  apply mark_eq_of_absent; rintro ⟨s, e⟩
  exact s.val.property.2.ne (congrArg (fun x : I => x.val) e.symm)

example (h : T ⊆ S) : IsQuotientMap (forget h) := (collapse_marks h).1

example (h : T ⊆ S) (s : S) :
    forget h (mark S (level s) false) = forget h (mark S (level s) true) ↔ s.val ∉ T :=
  twin_eq_iff h s

example (z : K) : fullChart z = mark U (coord z) (ofLex z.val).2 := full_read z

example : ∃ f : C(K, R(S)), IsQuotientMap f ∧ ∀ z, f z = mark S (coord z) (ofLex z.val).2 :=
  (native_quotient S).1

example (f : C(R(S), M)) (n : ℕ) : (large f (1 / ((n : ℝ) + 1))).Finite :=
  finite_large f (by positivity)

example (f : C(R(S), M)) : (jumps f).Countable := (countable_jumps f).1

example (f : C(R(S), M)) : jumps f ⊆ S := jumps_subset f

example (h : T ⊆ S) (f : C(R(S), M)) (keep : jumps f ⊆ T) :
    ∃! g : C(R(T), M), g.comp (forget h) = f := (descend_iff h f).mpr keep

example (f : C(R(S), M)) : MetrizableSpace R(jumps f) := (least_metric_factor f).1

example (h : T ⊆ S) (ct : T.Countable) : ∃ f : C(R(S), ℝ), jumps f = T :=
  (real_support_iff S T).mpr ⟨ct, h⟩

example (ct : S.Countable) : MetrizableSpace R(S) := (metric_criterion S).1.mpr ct

example (s : O) : MetrizableSpace R({s}) := countable_model (countable_singleton s)

example : MetrizableSpace R(∅) := countable_model countable_empty

example (h : ¬ S.Countable) : ¬ ∃ f : C(R(S), ℝ), jumps f = S := mt (metric_criterion S).2.mp h

end SplitIntervalTest
