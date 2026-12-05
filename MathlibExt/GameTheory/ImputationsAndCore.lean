/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BondarevaShapley
public import MathlibExt.GameTheory.Nucleolus
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# When imputations exist, and the shape of the core

In a normalized transferable-utility game on a finite set `N` of players, an imputation is an
efficient payoff profile that gives every player at least its standalone worth. Imputations exist
exactly when the standalone worths add up to at most `v(N)`. Writing
`σ = v(N) - ∑ᵢ v({i})` for the surplus, the imputations are the profiles `v({i}) + σ tᵢ` with
`t` in the standard simplex when `σ > 0`, and the single profile `i ↦ v({i})` when `σ = 0`.
Worths may be negative and the game need not be cohesive or superadditive. With no players the
condition holds, `v(N) = v(∅) = 0`, and the empty profile is the only imputation.

The core, the set of `IsCoreAllocation` profiles, is the intersection of the hyperplane
`∑ᵢ xᵢ = v(N)` with one closed half-space `v(S) ≤ ∑_{i ∈ S} xᵢ` for each of the finitely many
coalitions `S`. It is therefore a closed convex subset of `N → ℝ`, possibly empty.

## Main results

* `Nucleolus.imputations_nonempty_iff`: imputations exist iff `∑ᵢ v({i}) ≤ v(N)`.
* `Nucleolus.imputations_eq_image_of_pos`: for a positive surplus, the imputations are the image
  of the standard simplex under `t ↦ (v({i}) + σ tᵢ)ᵢ`.
* `Nucleolus.imputations_eq_singleton`: for zero surplus, the only imputation is `i ↦ v({i})`.
* `BondarevaShapleyWanted.setOf_isCoreAllocation_eq`: the core as one hyperplane and finitely many
  half-spaces.
* `BondarevaShapleyWanted.convex_setOf_isCoreAllocation`,
  `BondarevaShapleyWanted.isClosed_setOf_isCoreAllocation`: the core is convex and closed.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press (1994), §14.2, p. 278
  (imputations); Definition 258.2 and the paragraph after it, pp. 258–259 (the core as the
  feasible payoff profiles `x` with `x(S) ≥ v(S)` for every coalition `S`).
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Finset ShapleyValue

variable {Player : Type*} [Fintype Player]

namespace Nucleolus

/-- **Imputations exist exactly when the standalone worths fit into the grand coalition's worth**
(Osborne and Rubinstein 1994, §14.2, p. 278). In a game on a finite player type, the set of
efficient, individually rational payoff profiles is nonempty iff `∑ᵢ v({i}) ≤ v(N)`. No sign,
monotonicity or cohesion assumption is made. When there are no players both sides are `0` and the
empty profile is an imputation. -/
theorem imputations_nonempty_iff (v : CoopGame Player) :
    (imputations v).Nonempty ↔ ∑ i, v.charFun {i} ≤ v.charFun Set.univ := by
  classical
  constructor
  · rintro ⟨x, hx, hxi⟩
    rw [← (show ∑ i, x i = v.charFun Set.univ from hx)]
    exact Finset.sum_le_sum fun i _ => hxi i
  · intro h
    rcases isEmpty_or_nonempty Player with hP | ⟨⟨k⟩⟩
    · refine ⟨fun _ => 0, ?_, fun i => isEmptyElim i⟩
      change ∑ i, (0 : ℝ) = v.charFun Set.univ
      rw [Set.univ_eq_empty_iff.mpr hP, v.empty, Finset.sum_const_zero]
    · let σ := v.charFun Set.univ - ∑ i, v.charFun {i}
      refine ⟨fun i => v.charFun {i} + if i = k then σ else 0, ?_, fun i => ?_⟩
      · change ∑ i, (v.charFun {i} + if i = k then σ else 0) = v.charFun Set.univ
        simp [Finset.sum_add_distrib, σ]
      · have : 0 ≤ σ := sub_nonneg.mpr h
        simp only
        split_ifs <;> linarith

/-- **Imputations for a positive surplus** (Osborne and Rubinstein 1994, §14.2, p. 278). If the
surplus `σ = v(N) - ∑ᵢ v({i})` is positive, the imputations are exactly the profiles
`i ↦ v({i}) + σ tᵢ` with `tᵢ ≥ 0` and `∑ᵢ tᵢ = 1`: each player receives its standalone worth and a
share `tᵢ` of the surplus. A positive surplus forces a nonempty player type, since with no players
the surplus is `0`. -/
theorem imputations_eq_image_of_pos (v : CoopGame Player)
    (hσ : 0 < v.charFun Set.univ - ∑ i, v.charFun {i}) :
    imputations v =
      (fun t i => v.charFun {i} + (v.charFun Set.univ - ∑ j, v.charFun {j}) * t i) ''
        {t : Player → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
  set σ := v.charFun Set.univ - ∑ j, v.charFun {j} with hσdef
  ext x
  constructor
  · rintro ⟨hx, hxi⟩
    have hx' : ∑ i, x i = v.charFun Set.univ := hx
    refine ⟨fun i => (x i - v.charFun {i}) / σ, ⟨fun i => ?_, ?_⟩, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr (hxi i)) hσ.le
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, hx', ← hσdef, div_self hσ.ne']
    · funext i
      simp only
      rw [mul_div_cancel₀ _ hσ.ne']
      ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨?_, fun i => ?_⟩
    · change ∑ i, (v.charFun {i} + σ * t i) = v.charFun Set.univ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ht1, hσdef]
      ring
    · exact le_add_of_nonneg_right (mul_nonneg hσ.le (ht0 i))

/-- **The imputation for zero surplus** (Osborne and Rubinstein 1994, §14.2, p. 278). If the
standalone worths add up to exactly `v(N)`, the only imputation gives every player its standalone
worth. This includes the game with no players, whose only imputation is the empty profile. -/
theorem imputations_eq_singleton (v : CoopGame Player)
    (hσ : ∑ i, v.charFun {i} = v.charFun Set.univ) :
    imputations v = {fun i => v.charFun {i}} := by
  ext x
  constructor
  · rintro ⟨hx, hxi⟩
    have hx' : ∑ i, x i = ∑ i, v.charFun {i} := (hx : ∑ i, x i = _).trans hσ.symm
    funext i
    exact ((Finset.sum_eq_sum_iff_of_le fun j _ => hxi j).mp hx'.symm i (Finset.mem_univ i)).symm
  · rintro rfl
    exact ⟨hσ, fun i => le_rfl⟩

end Nucleolus

namespace BondarevaShapleyWanted

/-- **The core is one hyperplane cut by finitely many half-spaces.** By the description of the
core after Definition 258.2 of Osborne and Rubinstein (1994, pp. 258–259), the core allocations
of a game on a finite player type are the profiles on the hyperplane `∑ᵢ xᵢ = v(N)` that lie in
the half-space `v(S) ≤ ∑_{i ∈ S} xᵢ` of every coalition `S`. There is one half-space for each of
the finitely many coalitions; the empty coalition's is all of `N → ℝ`. -/
theorem setOf_isCoreAllocation_eq (v : CoopGame Player) :
    {x | IsCoreAllocation v x} =
      {x : Player → ℝ | ∑ i, x i = v.charFun Set.univ} ∩
        ⋂ S : Finset Player, {x | v.charFun (S : Set Player) ≤ ∑ i ∈ S, x i} := by
  ext x
  simp [IsCoreAllocation]

/-- **The core is convex.** Every constraint is linear in the
payoff profile, so a convex combination of core allocations is a core allocation. -/
theorem convex_setOf_isCoreAllocation (v : CoopGame Player) :
    Convex ℝ {x | IsCoreAllocation v x} := by
  rintro x ⟨hx, hxS⟩ y ⟨hy, hyS⟩ a b ha hb hab
  refine ⟨?_, fun S => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx, hy]
    rw [← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hv : v.charFun (S : Set Player) = a * v.charFun S + b * v.charFun S := by
      rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hxS S) ha, mul_le_mul_of_nonneg_left (hyS S) hb]

/-- **The core is closed.** It is cut out by finitely many
non-strict inequalities and one equation between continuous functions of the payoff profile. -/
theorem isClosed_setOf_isCoreAllocation (v : CoopGame Player) :
    IsClosed {x | IsCoreAllocation v x} := by
  rw [setOf_isCoreAllocation_eq]
  refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_iInter fun S => ?_)
  · exact continuous_finsetSum _ fun i _ => continuous_apply i
  · exact isClosed_le continuous_const (continuous_finsetSum _ fun i _ => continuous_apply i)

end BondarevaShapleyWanted

end MathlibExt.GameTheory
