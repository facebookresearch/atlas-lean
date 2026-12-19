/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ScheduleChoiceOrder
public import Mathlib.Order.Sublattice
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Finset.Lattice.Fold

/-! # Attainment of schedule closures on bounded boxes

For real offers, a continuous choice map has a compact fiber. Maximize
one coordinate at a time and take the finite join of the maximizing offers.
For integer offers the fiber is finite and one can take the finite join directly.
Neither argument assumes the choice map is monotone for the ambient order.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, Lemma 3.
-/

@[expose] public section

open Set

namespace MathlibExt.GameTheory.Matching.ScheduleChoice

/-- The nonnegative offers bounded componentwise by `b` form a sublattice.
The two source domains have coordinates in `ℝ` and `ℤ`, respectively.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2. -/
def offerBox {ι G : Type*} [Lattice G] [Zero G] (b : ι → G) : Sublattice (ι → G) where
  carrier := Icc 0 b
  supClosed' := fun _ hx _ hy => ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩
  infClosed' := fun _ hx _ hy => ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩

namespace Choice

/-- Finite offer lattices have attained closures for every consistent and
persistent choice map. A nonempty fiber is finite and closed under joins.

Derived here by joining all the offers in a fiber.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, closure. -/
theorem hasClosures_of_finite {α : Type*} [DistribLattice α] [Finite α] (C : Choice α) :
    C.HasClosures := by
  classical
  let := Fintype.ofFinite α
  intro x
  let F := Finset.univ.filter (fun y : α => y ∈ fiber x)
  have hF : x.schedule ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.fixed⟩
  let y := F.sup' ⟨x.schedule, hF⟩ id
  refine ⟨y, Finset.sup'_mem (fiber x) (supClosed_fiber x) F _ id (fun z hz => ?_), ?_⟩
  · exact (Finset.mem_filter.mp hz).2
  · intro z hz
    exact Finset.le_sup' id (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)

/-- The integer schedule box has finitely many offers, since its coordinates
belong to finite integer intervals. No continuity premise is needed.

Derived here by embedding the box into the product of its coordinate intervals.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2–2.1. -/
theorem integer_hasClosures {ι : Type*} [Finite ι] (b : ι → ℤ) (C : Choice (offerBox b)) :
    C.HasClosures := by
  classical
  let f (u : offerBox b) (i : ι) : Icc (0 : ℤ) (b i) :=
    ⟨(u : ι → ℤ) i, u.property.1 i, u.property.2 i⟩
  let : Finite (offerBox b) := Finite.of_injective f (by
    intro u v h
    apply Subtype.ext
    funext i
    exact congrArg (fun z => (z i : ℤ)) h)
  exact C.hasClosures_of_finite

/-- On the real box a continuous choice map has attained closures. The
fiber of an acceptable schedule is closed in a compact box; each coordinate
attains its maximum there. Their finite join is still in the fiber and
attains all maxima simultaneously, including the empty-coordinate case.

Derived here to justify the continuity step before Lemma 3 without assuming
that an arbitrary supremum of offers is already in the choice fiber.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, before Lemma 3. -/
theorem real_hasClosures {ι : Type*} [Finite ι] (b : ι → ℝ) (C : Choice (offerBox b))
    (hC : Continuous C.choose) : C.HasClosures := by
  classical
  let := Fintype.ofFinite ι
  let : CompactSpace (offerBox b) := by
    change CompactSpace (Icc (0 : ι → ℝ) b)
    infer_instance
  intro x
  let S := fiber x
  have hx : x.schedule ∈ S := x.fixed
  have hc : IsClosed S := isClosed_eq hC continuous_const
  have hm (i : ι) : ∃ y ∈ S, ∀ z ∈ S, (z : ι → ℝ) i ≤ (y : ι → ℝ) i := by
    have hf : Continuous (fun z : offerBox b => (z : ι → ℝ) i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact hc.isCompact.exists_isMaxOn ⟨x.schedule, hx⟩ hf.continuousOn
  choose M hMS hM using hm
  let F := insert x.schedule (Finset.univ.image M)
  have hF : x.schedule ∈ F := Finset.mem_insert_self _ _
  let y := F.sup' ⟨x.schedule, hF⟩ id
  have hy : y ∈ S := Finset.sup'_mem S (supClosed_fiber x) F _ id (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hh
    · exact hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
      exact hMS i)
  refine ⟨y, hy, ?_⟩
  intro z hz i
  have hMi : M i ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hMy : M i ≤ y := Finset.le_sup' id hMi
  exact (hM i z hz).trans (hMy i)

/-- The chosen closure also realizes the ambient coordinate supremum:
its underlying vector is the least upper bound of all offers in the fiber.

Derived here by transporting the greatest-element certificate along the box inclusion.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, closure. -/
theorem closure_isLUB_ambient {ι G : Type*} [DistribLattice G] [Zero G] {b : ι → G}
    {C : Choice (offerBox b)} (h : C.HasClosures) (x : Acceptable C) :
    IsLUB (Subtype.val '' fiber x) ((closure h x : offerBox b) : ι → G) := by
  have hm := closure_isGreatest h x
  have hg : IsGreatest (Subtype.val '' fiber x) ((closure h x : offerBox b) : ι → G) := by
    refine ⟨⟨_, hm.1, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hm.2 hz
  exact hg.isLUB

/-- The real nonnegative schedule box has the revealed-preference lattice
from Lemma 3 for every consistent, persistent and continuous choice map.
The `inf` operation is choice from the componentwise meet of the closures.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, Lemma 3. -/
@[instance_reducible]
noncomputable def realRevealedLattice {ι : Type*} [Finite ι] (b : ι → ℝ)
    (C : Choice (offerBox b)) (hC : Continuous C.choose) : Lattice (Acceptable C) :=
  revealedLattice (C.real_hasClosures b hC)

/-- The integer schedule box has the same revealed-preference lattice and
closure-meet formula, without needing topological assumptions.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, Lemma 3. -/
@[instance_reducible]
noncomputable def integerRevealedLattice {ι : Type*} [Finite ι] (b : ι → ℤ)
    (C : Choice (offerBox b)) : Lattice (Acceptable C) :=
  revealedLattice (C.integer_hasClosures b)

end Choice

end MathlibExt.GameTheory.Matching.ScheduleChoice
