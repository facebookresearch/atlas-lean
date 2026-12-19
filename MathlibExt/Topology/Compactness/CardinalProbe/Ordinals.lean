/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactness.CardinalProbe.Detection
public import MathlibExt.Topology.Compactness.CardinalProbe.OrderThreshold
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.Tactic

/-!
# Closed projection from an ordinal segment
-/

public noncomputable section
open Set Function Filter Topology TopologicalSpace Cardinal
open scoped Cardinal
namespace Topology.CardinalProbe

universe u v w

attribute [local instance] tailTopology

private lemma transport {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B)
    {κ : Cardinal.{u}} (h : Initial κ (Set.univ : Set A)) : Initial κ (Set.univ : Set B) := by
  intro J sm U op cover
  obtain ⟨F, hF⟩ := h J sm (fun j => e ⁻¹' U j) (fun j => (op j).preimage e.continuous) (by
    intro a _; obtain ⟨j, hj⟩ := mem_iUnion.mp (cover (mem_univ (e a)))
    exact mem_iUnion.mpr ⟨j, hj⟩)
  refine ⟨F, ?_⟩; intro b _; obtain ⟨a, rfl⟩ := e.surjective b
  obtain ⟨j, hj, mem⟩ := mem_iUnion₂.mp (hF (mem_univ a)); exact mem_iUnion₂.mpr ⟨j, hj, mem⟩

lemma segment_compact {o : Ordinal.{u}} (a : Iio o) : IsCompact (Iic a) := by
  apply Subtype.isCompact_iff.mpr
  have e : Subtype.val '' (Iic a) = Icc 0 a.val := by
    ext x; constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨bot_le, hb⟩
    · rintro ⟨_, hx⟩; exact ⟨⟨x, hx.trans_lt a.property⟩, hx, rfl⟩
  rw [e]; exact isCompact_Icc

lemma ordinal_cover (o : Ordinal.{u}) (lim : Order.IsSuccLimit o) (κ : Cardinal.{u}) (hi : ℵ₀ ≤ κ) :
    Initial κ (Set.univ : Set (Iio o)) ↔ κ < o.cof := by
  let t : TopologicalSpace o.ToType := Preorder.topology _
  have : OrderTopology o.ToType := ⟨rfl⟩
  have : Nonempty o.ToType := Ordinal.nonempty_toType_iff.mpr lim.bot_lt.ne'
  have : NoMaxOrder o.ToType :=
    Ordinal.isSuccPrelimit_type_lt_iff.mp (by simpa using lim.isSuccPrelimit)
  let e : Iio o ≃o o.ToType := Ordinal.ToType.mk
  have segments (b : o.ToType) : IsCompact (Iic b) := by
    have image := (segment_compact (e.symm b)).image e.toHomeomorph.continuous
    simpa [e.image_Iic] using image
  have eq := order_threshold κ hi segments
  rw [Ordinal.cof_toType] at eq
  exact (show Initial κ (Set.univ : Set (Iio o)) ↔ Initial κ (Set.univ : Set o.ToType) from
    ⟨transport e.toHomeomorph, transport e.toHomeomorph.symm⟩).trans eq

/-- **The ordinal projection passes the finite-tag test exactly below the ordinal's cofinality.**
Here $P_I$ is the set of finite subsets of $I$ together with one extra point $\infty$; every
finite subset is an isolated point, and the neighborhoods of $\infty$ are exactly the sets
that contain $\infty$ and, for some finite $F\subseteq I$, every finite $G\supseteq F$.
Give $[0, \lambda)$ its ordinal order topology, with $\lambda$ a nonzero limit ordinal. For
an infinite set $I$ (in the universe of $\lambda$), the projection
$[0,\lambda)\times P_I\to P_I$ is closed precisely when $|I|<\mathrm{cf}(\lambda)$. It fails
at equality as well as above.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, 20.18–20.19, printed p. 109, for context on closed projections with a compact factor.
The cardinal test here is derived. -/
theorem ordinal_projection (I : Type u) [Infinite I] (o : Ordinal.{u}) (lim : Order.IsSuccLimit o) :
    IsClosedMap (Prod.snd : Iio o × Option (Finset I) → _) ↔ #I < o.cof :=
  (projection_iff I _).trans (ordinal_cover o lim _ (aleph0_le_mk I))

end Topology.CardinalProbe
