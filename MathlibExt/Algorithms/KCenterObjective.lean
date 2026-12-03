/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.WithBot

@[expose] public section

/-!
# The finite k-center objective

Demand points and admissible centers belong to the same finite set `V`. Distances are arbitrary
nonnegative real costs; the radius and optimization results do not require any metric laws.
An empty demand set has radius zero, and a nonempty demand set with no centers has radius `⊤`.
These conventions let the definitions also handle a zero center budget.
-/

open scoped NNReal

namespace MathlibExt.KCenterObjective

variable {α : Type*}

/-- The largest nearest-center distance among the demand points `V`. In `WithTop ℝ≥0`, the finite
maximum of no demands is zero and the finite minimum over no centers is `⊤`. -/
noncomputable def radius (d : α → α → ℝ≥0) (V S : Finset α) : WithTop ℝ≥0 :=
  V.sup fun v => S.inf fun c => (d v c : WithTop ℝ≥0)

/-- The radius is the finite supremum over demands of the finite infimum over centers. -/
theorem radius_eq (d : α → α → ℝ≥0) (V S : Finset α) :
    radius d V S = V.sup (fun v => S.inf fun c => (d v c : WithTop ℝ≥0)) := rfl

/-- A finite radius bound holds exactly when each demand point is within that bound of some
center. -/
theorem radius_le_iff {d : α → α → ℝ≥0} {V S : Finset α} {R : ℝ≥0} :
    radius d V S ≤ (R : WithTop ℝ≥0) ↔ ∀ v ∈ V, ∃ c ∈ S, d v c ≤ R := by
  rw [radius_eq, Finset.sup_le_iff]
  simp only [Finset.inf_le_iff (WithTop.coe_lt_top R), WithTop.coe_le_coe]

/-- With no demands the covering radius is zero, even if the center set is empty. -/
@[simp] theorem radius_empty_demands (d : α → α → ℝ≥0) (S : Finset α) :
    radius d ∅ S = (⊥ : WithTop ℝ≥0) := by
  rw [radius_eq, Finset.sup_empty]

/-- With at least one demand point and no centers, the covering radius is infinite. -/
theorem radius_empty_centers {V : Finset α} (hV : V.Nonempty) (d : α → α → ℝ≥0) :
    radius d V ∅ = ⊤ := by
  simp only [radius_eq, Finset.inf_empty, Finset.sup_const hV]

/-- The admissible center sets are all subsets of `V` of size at most `k`. -/
def candidates (V : Finset α) (k : ℕ) : Finset (Finset α) :=
  V.powerset.filter fun S => S.card ≤ k

/-- A center set is admissible exactly when it is a subset of `V` and meets the cardinality
bound. -/
@[simp] theorem mem_candidates_iff {V S : Finset α} {k : ℕ} :
    S ∈ candidates V k ↔ S ⊆ V ∧ S.card ≤ k := by
  simp only [candidates, Finset.mem_filter, Finset.mem_powerset]

/-- The optimal k-center radius is the minimum radius among the center sets in `V` of size at
most `k`. The empty set is admissible. -/
noncomputable def optimum (d : α → α → ℝ≥0) (V : Finset α) (k : ℕ) : WithTop ℝ≥0 :=
  (candidates V k).inf (radius d V)

/-- The optimum is the finite infimum of the radii over all admissible center sets. -/
theorem optimum_eq (d : α → α → ℝ≥0) (V : Finset α) (k : ℕ) :
    optimum d V k = (candidates V k).inf (radius d V) := rfl

/-- The optimal radius is at most the radius of any subset of `V` within the center budget. -/
theorem optimum_le_radius {d : α → α → ℝ≥0} {V S : Finset α} {k : ℕ}
    (hSV : S ⊆ V) (hS : S.card ≤ k) : optimum d V k ≤ radius d V S := by
  rw [optimum_eq]
  exact Finset.inf_le (mem_candidates_iff.mpr ⟨hSV, hS⟩)

/-- Some subset of `V` of size at most `k` attains the optimal radius, including at budget zero. -/
theorem exists_optimal_centers (d : α → α → ℝ≥0) (V : Finset α) (k : ℕ) :
    ∃ S : Finset α, S ⊆ V ∧ S.card ≤ k ∧ radius d V S = optimum d V k := by
  have h : (candidates V k).Nonempty := ⟨∅, mem_candidates_iff.mpr (by simp)⟩
  obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_inf (candidates V k) h (radius d V)
  obtain ⟨hSV, hcard⟩ := mem_candidates_iff.mp hS
  exact ⟨S, hSV, hcard, heq.symm⟩

/-- The optimal radius is at most a finite `R` exactly when some admissible center set covers
all demands within distance `R`. -/
theorem optimum_le_iff {d : α → α → ℝ≥0} {V : Finset α} {k : ℕ} {R : ℝ≥0} :
    optimum d V k ≤ (R : WithTop ℝ≥0) ↔
      ∃ S : Finset α, S ⊆ V ∧ S.card ≤ k ∧ ∀ v ∈ V, ∃ c ∈ S, d v c ≤ R := by
  constructor
  · intro h
    obtain ⟨S, hSV, hcard, heq⟩ := exists_optimal_centers d V k
    exact ⟨S, hSV, hcard, radius_le_iff.mp (heq.symm ▸ h)⟩
  · rintro ⟨S, hSV, hcard, hcov⟩
    exact (optimum_le_radius hSV hcard).trans (radius_le_iff.mpr hcov)

/-- Increasing the center budget cannot increase the optimal radius. -/
theorem optimum_antitone (d : α → α → ℝ≥0) (V : Finset α) : Antitone (optimum d V) := by
  intro k l hkl
  obtain ⟨S, hSV, hcard, heq⟩ := exists_optimal_centers d V k
  rw [← heq]
  exact optimum_le_radius hSV (hcard.trans hkl)

/-- With a positive center budget the optimal radius is finite: if there are demand points, a
single demand point can serve as a center. -/
theorem optimum_lt_top {k : ℕ} (hk : 0 < k) (d : α → α → ℝ≥0) (V : Finset α) :
    optimum d V k < ⊤ := by
  classical
  obtain hV | ⟨v, hv⟩ := V.eq_empty_or_nonempty
  · have h : optimum d V k ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) :=
      optimum_le_iff.mpr ⟨∅, Finset.empty_subset _, by simp, by simp [hV]⟩
    exact h.trans_lt (WithTop.coe_lt_top 0)
  · let R := V.sup fun x => d x v
    apply lt_of_le_of_lt (optimum_le_iff (R := R) |>.mpr ?_) (WithTop.coe_lt_top R)
    refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_, ?_⟩
    · simpa only [Finset.card_singleton] using (Nat.succ_le_of_lt hk)
    · intro x hx
      exact ⟨v, Finset.mem_singleton_self v, Finset.le_sup (f := fun y => d y v) hx⟩

/-- The distance laws on `V` listed for the metric k-center objective: zero on the diagonal,
symmetry and the triangle inequality. These are pseudometric laws; they do not require positive
distance between distinct points. -/
def HasPseudometricLaws (d : α → α → ℝ≥0) (V : Finset α) : Prop :=
  (∀ v ∈ V, d v v = 0) ∧
    (∀ v ∈ V, ∀ w ∈ V, d v w = d w v) ∧
    ∀ v ∈ V, ∀ w ∈ V, ∀ u ∈ V, d v u ≤ d v w + d w u

/-- The listed pseudometric laws are exactly zero diagonal, symmetry and the triangle inequality
on the demand set. -/
theorem hasPseudometricLaws_iff {d : α → α → ℝ≥0} {V : Finset α} :
    HasPseudometricLaws d V ↔ (∀ v ∈ V, d v v = 0) ∧
      (∀ v ∈ V, ∀ w ∈ V, d v w = d w v) ∧
      ∀ v ∈ V, ∀ w ∈ V, ∀ u ∈ V, d v u ≤ d v w + d w u := Iff.rfl

end MathlibExt.KCenterObjective
