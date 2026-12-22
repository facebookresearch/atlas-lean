/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Order.Zorn

/-! # Hereditary Lindelöfness and minimal members of closed families -/

public section
open Set Topology TopologicalSpace
namespace ClosedFamilyReduction
variable {X ι : Type*}

/-- **Remainders after countably many members of a family have been removed.**
For a family $(U_i)_{i\in I}$ of subsets of $X$, its remainders are all sets of the form
$X\setminus\bigcup_{i\in J}U_i$ with $J\subseteq I$ countable, including $J=\varnothing$.

Source: Derived here, in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§16, Problem 16.11, p. 88. -/
@[expose]
def remainders (U : ι → Set X) : Set (Set X) :=
  {C | ∃ J : Set ι, J.Countable ∧ C = (⋃ i ∈ J, U i)ᶜ}

lemma univ_mem (U : ι → Set X) : univ ∈ remainders U := ⟨∅, countable_empty, by simp⟩

lemma inter_mem {U : ι → Set X} {C : ℕ → Set X} (h : ∀ n, C n ∈ remainders U) :
    ⋂ n, C n ∈ remainders U := by
  choose J hJ eq using h
  refine ⟨⋃ n, J n, countable_iUnion hJ, ?_⟩
  ext x; simp [eq]; tauto

variable [TopologicalSpace X]

lemma closed_of_mem {U : ι → Set X} (op : ∀ i, IsOpen (U i)) {C : Set X}
    (h : C ∈ remainders U) : IsClosed C := by
  obtain ⟨J, _, rfl⟩ := h; exact (isOpen_iUnion fun i => isOpen_iUnion fun _ => op i).isClosed_compl

omit [TopologicalSpace X] in
private lemma subcover_of_minimal {U : ι → Set X} {M : Set X} (h : Minimal (· ∈ remainders U) M) :
    ∃ J : Set ι, J.Countable ∧ ⋃ i, U i ⊆ ⋃ i ∈ J, U i := by
  obtain ⟨J, hJ, eq⟩ := h.1
  refine ⟨J, hJ, ?_⟩; intro x hx; obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  by_contra miss
  have small : M ∩ (U i)ᶜ ∈ remainders U := by
    refine ⟨insert i J, hJ.insert i, ?_⟩; rw [eq]; ext y; simp; tauto
  have hm : x ∈ M := eq ▸ miss
  exact (h.2 small inter_subset_left hm).2 hi

private lemma below [HereditarilyLindelofSpace X] {F : Set (Set X)}
    (closed : ∀ S ∈ F, IsClosed S)
    (seq : ∀ C : ℕ → Set X, Antitone C → (∀ n, C n ∈ F) → ⋂ n, C n ∈ F)
    {A : Set X} (ha : A ∈ F) : ∃ M, M ⊆ A ∧ Minimal (· ∈ F) M := by
  classical
  apply zorn_superset_nonempty F _ A ha
  intro c sub chain ne
  have : Nonempty c := ne.to_subtype
  obtain ⟨u, hu⟩ := eq_closed_inter_nat (fun S : c => S.val) (fun S => closed _ (sub S.property))
  let t : ℕ → Set X := fun n => Nat.rec (u 0).val (fun j B => B ∩ (u (j + 1)).val) n
  have step (n : ℕ) : t (n + 1) = t n ∩ (u (n + 1)).val := rfl
  have mem (n : ℕ) : t n ∈ c := by
    induction n with
    | zero => exact (u 0).property
    | succ n ih =>
      rw [step]; rcases chain.total ih (u (n + 1)).property with h | h
      · rwa [inter_eq_left.mpr h]
      · rw [inter_eq_right.mpr h]; exact (u (n + 1)).property
  have anti : Antitone t := antitone_nat_of_succ_le fun _ => inter_subset_left
  have le (n : ℕ) : t n ⊆ (u n).val := by
    cases n <;> first | exact Subset.rfl | exact inter_subset_right
  refine ⟨⋂ n, t n, seq t anti (fun n => sub (mem n)), fun S hS => ?_⟩
  exact (iInter_mono le).trans (hu ▸ iInter_subset (fun S : c => S.val) ⟨S, hS⟩)

/-- **Hereditary Lindelöfness is equivalent to the minimal-member principle for closed families.**
For a topological space $X$, every subspace is Lindelöf if and only if the following holds.
Every nonempty family of closed subsets of $X$ which contains the intersection of each
decreasing sequence of its members has an inclusion-minimal member. The family may contain
the empty set, and a minimal member need not be a least member. There is no separation assumption.

Source: Derived here, in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§16, Problem 16.11, p. 88, which assumes second countability and does not state a converse. -/
theorem hereditary_iff : HereditarilyLindelofSpace X ↔
    ∀ F : Set (Set X), F.Nonempty → (∀ S ∈ F, IsClosed S) →
      (∀ C : ℕ → Set X, Antitone C → (∀ n, C n ∈ F) → ⋂ n, C n ∈ F) →
      ∃ M, Minimal (· ∈ F) M := by
  constructor
  · rintro H F ⟨A, ha⟩ closed seq; obtain ⟨M, _, hm⟩ := below closed seq ha; exact ⟨M, hm⟩
  · intro reduce
    refine ⟨fun S _ => isLindelof_of_countable_subcover fun U op cover => ?_⟩
    obtain ⟨M, hM⟩ := reduce (remainders U) ⟨univ, univ_mem U⟩
      (fun _ h => closed_of_mem op h) (fun _ _ h => inter_mem h)
    obtain ⟨J, count, sub⟩ := subcover_of_minimal hM
    exact ⟨J, count, cover.trans sub⟩

/-- **A compact Hausdorff space can fail the closed-family minimal-member principle.**
Let $X$ be the one-point compactification of an uncountable discrete space $D$. Take all subsets
of $X$ obtained by removing at most countably many points of $D$, never the added point. This
nonempty family consists of closed sets, is closed under countable intersections, and has no
inclusion-minimal member.

Source: Derived here, in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§16, Problem 16.11, p. 88. Compactness alone is not the hereditary condition. -/
theorem compact_counterfamily (D : Type*) [TopologicalSpace D] [DiscreteTopology D]
    [Uncountable D] :
    let F := remainders (fun i : D => ({(i : OnePoint D)} : Set (OnePoint D)))
    CompactSpace (OnePoint D) ∧ T2Space (OnePoint D) ∧ F.Nonempty ∧
      (∀ S ∈ F, IsClosed S) ∧ (∀ C : ℕ → Set (OnePoint D), (∀ n, C n ∈ F) → ⋂ n, C n ∈ F) ∧
      ¬ ∃ M, Minimal (· ∈ F) M := by
  intro F
  have : WeaklyLocallyCompactSpace D :=
    ⟨fun x => ⟨{x}, isCompact_singleton, (isOpen_discrete _).mem_nhds rfl⟩⟩
  refine ⟨inferInstance, inferInstance, ⟨univ, univ_mem _⟩, ?_, fun _ h => inter_mem h, ?_⟩
  · intro S h; apply closed_of_mem _ h; intro i
    simpa using OnePoint.isOpenMap_coe _ (isOpen_discrete ({i} : Set D))
  · rintro ⟨M, hm⟩; obtain ⟨J, hJ, sub⟩ := subcover_of_minimal hm
    have whole : J = univ := eq_univ_of_forall fun x => by
      have hx := sub (mem_iUnion.mpr ⟨x, (rfl : (x : OnePoint D) = x)⟩)
      obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp hx
      exact (OnePoint.coe_injective he) ▸ hi
    exact not_countable (countable_univ_iff.mp (whole ▸ hJ))

end ClosedFamilyReduction
