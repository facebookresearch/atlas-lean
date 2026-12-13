/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.OffsetComponents.Links
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Attainment of positive linkage thresholds on compact center spaces
-/

public noncomputable section
open Set Metric Relation MathlibExt.Topology.TDA
namespace Topology.OffsetComponents

variable {M : Type*} [PseudoMetricSpace M] {t : ℝ}

lemma weak_clopen (ht : 0 < t) (a : M) : IsClopen {b | SLEquiv dist t a b} := by
  have step {b c : M} (d : dist c b < t) : SLEquiv dist t b c :=
    EqvGen.rel _ _ ((dist_comm c b) ▸ d.le)
  constructor
  · apply isOpen_compl_iff.mp; apply Metric.isOpen_iff.mpr; intro b hb
    exact ⟨t, ht, fun c hc h => hb (EqvGen.trans _ _ _ h (EqvGen.symm _ _ (step hc)))⟩
  · apply Metric.isOpen_iff.mpr; intro b hb
    exact ⟨t, ht, fun c hc => EqvGen.trans _ _ _ hb (step hc)⟩

lemma cut_invariant {P : Set M} {s : ℝ}
    (gap : ∀ x ∈ P, ∀ y ∉ P, s < dist x y) {x y : M} (h : SLEquiv dist s x y) :
    x ∈ P ↔ y ∈ P := by
  induction h with
  | rel x y d =>
    constructor
    · intro hx; by_contra hy; exact d.not_gt (gap x hx y hy)
    · intro hy; by_contra hx; exact d.not_gt (dist_comm y x ▸ gap y hy x hx)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- **On compact center spaces, positive weak single-linkage thresholds are attained.**
In a compact pseudometric space, at any strictly positive threshold $t$, two points are linked
by a finite chain of steps of length at most $t$ exactly when their single-linkage distance is
at most $t$. The space need not be finite; the assertion is not made at zero threshold.

Source: Derived here for closed offsets in connection with O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. For finite labels the threshold criterion already follows
from ATLAS `MathlibExt.Topology.TDA.slEquiv_iff_slDist_le`, also at zero. -/
theorem weak_attainment [CompactSpace M] (ht : 0 < t) (a b : M) :
    SLEquiv dist t a b ↔ slDist dist a b ≤ t := by
  refine ⟨slDist_le_of_slEquiv ht.le, ?_⟩; intro h; by_contra miss
  let P := {x | SLEquiv dist t a x}
  have cl := weak_clopen ht a
  have ha : a ∈ P := EqvGen.refl a
  have hb : b ∈ Pᶜ := miss
  have K : IsCompact (P ×ˢ Pᶜ) := cl.isClosed.isCompact.prod cl.compl.isClosed.isCompact
  obtain ⟨⟨u, v⟩, mem, best⟩ := K.exists_isMinOn ⟨(a, b), ha, hb⟩
    (continuous_fst.dist continuous_snd).continuousOn
  have sep : t < dist u v := by
    by_contra! d; exact mem.2 (EqvGen.trans _ _ _ mem.1 (EqvGen.rel _ _ d))
  obtain ⟨s, ⟨_, chain⟩, hs⟩ :=
    exists_lt_of_csInf_lt (slDist_set_nonempty dist a b) (h.trans_lt sep)
  have gap (x : M) (hx : x ∈ P) (y : M) (hy : y ∉ P) : s < dist x y :=
    hs.trans_le (best (show (x, y) ∈ P ×ˢ Pᶜ from ⟨hx, hy⟩))
  exact miss ((cut_invariant gap chain).mp ha)

end Topology.OffsetComponents
