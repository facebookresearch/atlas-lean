/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Tactic

/-!
# Open covers of bounded size
-/

public noncomputable section
open Set Function Filter Topology TopologicalSpace Cardinal
open scoped Cardinal
namespace Topology.CardinalProbe

universe u v w

variable {I : Type*} {X : Type*} [TopologicalSpace X]

abbrev FiniteSelection (A : Set X) (U : I → Set X) := ∃ F : Finset I, A ⊆ ⋃ i ∈ F, U i

@[expose]
def Initial (κ : Cardinal.{u}) (A : Set X) : Prop :=
  ∀ (J : Type u), #J ≤ κ → ∀ U : J → Set X, (∀ i, IsOpen (U i)) → A ⊆ ⋃ i, U i → FiniteSelection A U

@[expose]
def LocalSize (κ : Cardinal.{u}) (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ z : Z, ∃ J : Type u, #J ≤ κ ∧ ∃ B : J → Set Z, (𝓝 z).HasBasis (fun _ => True) B

lemma small_mono {κ μ : Cardinal.{u}} {A : Set X} (h : κ ≤ μ) (b : Initial μ A) : Initial κ A :=
  fun J hj => b J (hj.trans h)

/-- **One index set suffices to check all open covers of at most its cardinality.**
A subset has a finite subcover for every open cover of size at most $|I|$ exactly when it has
one for every open cover indexed by $I$. Sets in the cover need not be distinct or nonempty.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, 20.18–20.19, printed p. 109, for context on closed projections with a compact factor.
The cardinal test here is derived. -/
theorem single_index (I : Type u) (A : Set X) : Initial (#I) A ↔
    ∀ U : I → Set X, (∀ i, IsOpen (U i)) → A ⊆ ⋃ i, U i → FiniteSelection A U := by
  classical
  refine ⟨fun h => h I le_rfl, ?_⟩; intro h J le U op cov
  cases isEmpty_or_nonempty J with
  | inl empty => exact ⟨∅, fun x hx => by simpa using cov hx⟩
  | inr ne =>
    obtain ⟨e⟩ : Nonempty (J ↪ I) := le
    let r := invFun e; have undo := leftInverse_invFun e.injective
    obtain ⟨F, hF⟩ := h (fun i => U (r i)) (fun i => op _) (by
      intro x hx; obtain ⟨j, hj⟩ := mem_iUnion.mp (cov hx)
      exact mem_iUnion.mpr ⟨e j, by simpa only [r, undo j] using hj⟩)
    refine ⟨F.image r, ?_⟩; intro x hx; obtain ⟨i, hi, hu⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion₂.mpr ⟨r i, Finset.mem_image_of_mem _ hi, hu⟩

lemma initial_subspace {κ : Cardinal.{u}} (A : Set X) :
    Initial κ A ↔ Initial κ (Set.univ : Set A) := by
  classical
  constructor
  · intro h J sm V op cov
    choose U hU eq using fun j => isOpen_induced_iff.mp (op j)
    obtain ⟨F, hF⟩ := h J sm U hU (by
      intro x hx; obtain ⟨j, hj⟩ := mem_iUnion.mp (cov (mem_univ (⟨x, hx⟩ : A)))
      exact mem_iUnion.mpr ⟨j, show (⟨x, hx⟩ : A) ∈ Subtype.val ⁻¹' U j by rwa [eq]⟩)
    refine ⟨F, ?_⟩; intro x _; obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hF x.property)
    exact mem_iUnion₂.mpr ⟨j, hj, by rw [← eq]; exact hx⟩
  · intro h J sm U op cov
    obtain ⟨F, hF⟩ := h J sm (fun j => Subtype.val ⁻¹' U j)
      (fun j => (op j).preimage continuous_subtype_val) (by
        intro x _; obtain ⟨j, hj⟩ := mem_iUnion.mp (cov x.property); exact mem_iUnion.mpr ⟨j, hj⟩)
    exact ⟨F, fun x hx => by
      obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hF (mem_univ (⟨x, hx⟩ : A)))
      exact mem_iUnion₂.mpr ⟨j, hj, hx⟩⟩

lemma compact_initial {κ : Cardinal.{u}} {A : Set X} (h : IsCompact A) : Initial κ A :=
  fun _ _ U op cov => h.elim_finite_subcover U op cov

lemma countable_level (A : Set X) : Initial (ℵ₀ : Cardinal.{0}) A ↔ IsCountablyCompact A := by
  rw [← mk_nat, single_index, isCountablyCompact_iff_countable_open_cover]

end Topology.CardinalProbe
