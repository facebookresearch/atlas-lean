/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.Arrow
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Order

/-! # Ultrafilter aggregation of strict preferences

A social comparison holds when its supporting coalition belongs to an ultrafilter. This
always gives a strict total order, respects unanimous comparisons, and depends only on each
voter's comparison of the pair in question. For at least two alternatives the result is
projection to a voter exactly when the ultrafilter is principal at that voter. A cofinite
extension on an infinite electorate is therefore nondictatorial.

## References

* P. C. Fishburn, "Arrow's Impossibility Theorem: Concise Proof and Infinite Voters",
  *Journal of Economic Theory* 2 (1970), 103–106.
* B. Eastaugh, "Arrow's theorem, ultrafilters, and reverse mathematics",
  arXiv:2306.06471v2, §1, Theorems 1.2–1.4. We use strict rather than weak preferences
  and prove the construction, not the characterization of all Arrovian rules.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.UltrafilterAggregation

open ArrowWanted Filter

variable {A V : Type*}

/-- The social strict order prefers `a` to `b` exactly when the voters who prefer `a`
to `b` form a member of the ultrafilter `u`. -/
def aggregate (u : Ultrafilter V) : SocialWelfareFunction A V := fun p =>
  { lt := fun a b => {v | (p v).lt a b} ∈ u
    irrefl := by
      intro a h
      obtain ⟨v, hv⟩ := Ultrafilter.nonempty_of_mem h
      exact (p v).irrefl a hv
    trans := by
      intro a b c hab hbc
      exact Filter.mem_of_superset (Filter.inter_mem hab hbc) fun v hv =>
        (p v).trans hv.1 hv.2
    total := by
      intro a b hab
      rcases u.mem_or_compl_mem {v | (p v).lt a b} with h | h
      · exact Or.inl h
      · exact Or.inr (Filter.mem_of_superset h fun v hv => ((p v).total hab).resolve_left hv) }

/-- Ultrafilter aggregation preserves a strict comparison supported by every voter. -/
theorem isPareto_aggregate (u : Ultrafilter V) : IsPareto (aggregate (A := A) u) := by
  intro p a b h
  exact Filter.mem_of_superset Filter.univ_mem fun v _ => h v

/-- Ultrafilter aggregation depends on a pair only through its supporting coalition. -/
theorem isIIA_aggregate (u : Ultrafilter V) : IsIIA (aggregate (A := A) u) := by
  intro p q a b h
  change {v | (p v).lt a b} ∈ u ↔ {v | (q v).lt a b} ∈ u
  rw [show {v | (p v).lt a b} = {v | (q v).lt a b} from Set.ext h]

/-- The principal ultrafilter at `v` returns `v`'s strict preference order. -/
@[simp] theorem aggregate_pure (v : V) (p : Profile A V) :
    aggregate (pure v) p = p v := by
  apply MathlibExt.Order.StrictTotalOrder.ext
  funext a b
  exact propext Ultrafilter.mem_pure

private noncomputable def witnessOrder (A : Type*) : StrictTotalOrder A := by
  classical
  letI : LinearOrder A := linearOrderOfSTO (WellOrderingRel : A → A → Prop)
  exact ⟨(· < ·), lt_irrefl, fun h₁ h₂ => lt_trans h₁ h₂, fun h => lt_or_gt_of_ne h⟩

private def reverseOrder (r : StrictTotalOrder A) : StrictTotalOrder A where
  lt a b := r.lt b a
  irrefl := r.irrefl
  trans hab hbc := r.trans hbc hab
  total h := r.total h.symm

/-- On unrestricted strict profiles with at least two alternatives, `v` is a dictator of
ultrafilter aggregation exactly when the ultrafilter is principal at `v`. -/
theorem isDictator_aggregate_iff [Nontrivial A] (u : Ultrafilter V) (v : V) :
    IsDictator (aggregate (A := A) u) v ↔ u = pure v := by
  classical
  constructor
  · intro h
    let r := witnessOrder A
    obtain ⟨a, b, hab⟩ : ∃ a b : A, r.lt a b := by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne A
      exact (r.total hxy).elim (fun h => ⟨x, y, h⟩) (fun h => ⟨y, x, h⟩)
    have hba : ¬ r.lt b a := fun h => r.irrefl a (r.trans hab h)
    let p : Profile A V := fun i => if i = v then r else reverseOrder r
    have hp : (p v).lt a b := by simpa only [p, ite_eq_left rfl] using hab
    have hset : {i | (p i).lt a b} = ({v} : Set V) := by
      ext i
      change (p i).lt a b ↔ i = v
      by_cases hi : i = v
      · subst i
        exact ⟨fun _ => rfl, fun _ => hp⟩
      · change (if i = v then r else reverseOrder r).lt a b ↔ i = v
        rw [ite_eq_right hi]
        exact iff_of_false hba hi
    have hu : {i | (p i).lt a b} ∈ u := h p a b hp
    rw [hset] at hu
    exact Ultrafilter.eq_of_le (by rwa [Ultrafilter.coe_pure, Filter.le_pure_iff])
  · rintro rfl p a b hp
    simpa only [aggregate_pure] using hp

/-- Ultrafilter aggregation on at least two alternatives is dictatorial exactly when the
ultrafilter is principal. -/
theorem isDictatorial_aggregate_iff [Nontrivial A] (u : Ultrafilter V) :
    IsDictatorial (aggregate (A := A) u) ↔ ∃ v, u = pure v :=
  exists_congr fun v => isDictator_aggregate_iff u v

/-- For an infinite electorate and at least two alternatives there is a social welfare
function on unrestricted strict profiles satisfying Pareto and independence of irrelevant
alternatives but not dictatorship. The ultrafilter used extends the cofinite filter. -/
theorem exists_nondictatorial [Infinite V] [Nontrivial A] :
    ∃ f : SocialWelfareFunction A V, IsPareto f ∧ IsIIA f ∧ ¬ IsDictatorial f := by
  refine ⟨aggregate (hyperfilter V), isPareto_aggregate _, isIIA_aggregate _, ?_⟩
  rw [isDictatorial_aggregate_iff]
  rintro ⟨v, hv⟩
  apply (Set.finite_singleton v).notMem_hyperfilter
  rw [hv]
  exact Ultrafilter.mem_pure.mpr (Set.mem_singleton v)

end MathlibExt.GameTheory.SocialChoice.UltrafilterAggregation
