/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactness.CardinalProbe.Covers
public import Mathlib.SetTheory.Cardinal.Cofinality.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Cofinality determines the first size of a failing cover
-/

public noncomputable section
open Set Function Filter Topology TopologicalSpace Cardinal
open scoped Cardinal
namespace Topology.CardinalProbe

universe u v w

variable {O : Type u} [LinearOrder O] [TopologicalSpace O]
  [OrderTopology O] [Nonempty O] [NoMaxOrder O]

omit [OrderTopology O] [Nonempty O] [NoMaxOrder O] in
private lemma below_cofinality {κ : Cardinal.{u}} (hi : ℵ₀ ≤ κ) (small : κ < Order.cof O)
    (segments : ∀ b : O, IsCompact (Iic b)) : Initial κ (Set.univ : Set O) := by
  classical
  intro J hJ U op cover; by_contra no
  have pick (F : Finset J) : ∃ x : O, x ∉ ⋃ i ∈ F, U i := by
    have fail : ¬ Set.univ ⊆ ⋃ i ∈ F, U i := fun h => no ⟨F, h⟩
    obtain ⟨x, _, hx⟩ := not_subset.mp fail; exact ⟨x, hx⟩
  choose x miss using pick
  have card : #(Finset J) ≤ κ := by
    cases finite_or_infinite J with
    | inl h => exact (Cardinal.mk_le_aleph0 (α := Finset J)).trans hi
    | inr h => rwa [Cardinal.mk_finset_of_infinite]
  have low : ¬ IsCofinal (range x) := fun cof =>
    small.not_ge ((Order.cof_le cof).trans (mk_range_le.trans card))
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp low
  obtain ⟨F, hF⟩ := (segments b).elim_finite_subcover U op (fun a _ => cover (mem_univ a))
  exact miss F (hF (hb (x F) (mem_range_self _)).le)

private lemma at_cofinality {κ : Cardinal.{u}} (large : Order.cof O ≤ κ) :
    ¬ Initial κ (Set.univ : Set O) := by
  classical
  obtain ⟨S, cof, size⟩ := Order.exists_cof_eq O
  intro h; let U (s : S) := Iio s.val
  have cov : Set.univ ⊆ ⋃ s, U s := by
    intro x _; obtain ⟨z, xz⟩ := exists_gt x; obtain ⟨y, hy, zy⟩ := cof z
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, xz.trans_le zy⟩
  obtain ⟨F, hF⟩ := h S (size.le.trans large) U (fun _ => isOpen_Iio) cov
  obtain ⟨b, hb⟩ := (F.finite_toSet.image (Subtype.val : S → O)).bddAbove
  obtain ⟨i, hi, lt⟩ := mem_iUnion₂.mp (hF (mem_univ b))
  exact (not_lt_of_ge (hb (mem_image_of_mem _ hi))) lt

/-- **For an order with compact initial intervals, cofinality is the threshold for bounded covers.**
In the order topology of a nonempty linear order without a largest element, assume each
closed initial interval is compact. For every infinite cardinal $\kappa$, every open cover
of size at most $\kappa$ has a finite subcover if and only if $\kappa$ is strictly below the
cofinality of the order. Equality already fails.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, 20.18–20.19, printed p. 109, for context on closed projections with a compact factor.
The cardinal test here is derived. -/
theorem order_threshold (κ : Cardinal.{u}) (hi : ℵ₀ ≤ κ) (segments : ∀ b : O, IsCompact (Iic b)) :
    Initial κ (Set.univ : Set O) ↔ κ < Order.cof O := by
  exact ⟨fun h => lt_of_not_ge fun large => at_cofinality large h,
    fun low => below_cofinality hi low segments⟩

end Topology.CardinalProbe
