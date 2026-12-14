/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OrdinalTail.Alternation
import Mathlib.Tactic

/-!
# Exactly when capping the ordinal gives the Stone–Čech compactification
-/

public noncomputable section

open Set Function Filter Ordinal Order Topology Cardinal
open scoped Topology Cardinal Ordinal
namespace Topology.OrdinalTail

universe u v w
variable {o : Ordinal.{u}}

variable (o) (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K]

lemma homeo_above (cof : ℵ₀ < o.cof) : IsHomeomorph (comparison o K) :=
  isHomeomorph_iff_continuous_bijective.mpr ⟨cmp_cont, cmp_inj cof,
    cmp_onto (one_lt_cof_iff.mp (one_lt_aleph0.trans cof))⟩

/-- **The Stone–Čech comparison for an ordinal segment with compact parameter.**
Let $\lambda$ be a nonzero limit ordinal and $K$ compact Hausdorff. The canonical continuous
map from $\beta([0, \lambda)\times K)$ to $[0, \lambda]\times K$ is a homeomorphism exactly
when $K$ is empty or $\lambda$ has uncountable cofinality. It takes each original point to
that same point in the capped product.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Kx, printed p. 102, for context on compactifications only.
The ordinal statement here is derived. -/
theorem comparison_iff (lim : IsSuccLimit o) :
    (IsHomeomorph (comparison o K) ↔ IsEmpty K ∨ ℵ₀ < o.cof) ∧
    ∀ p : Iio o × K, comparison o K (stoneCechUnit p) = includeFace p := by
  refine ⟨⟨?_, ?_⟩, cmp_unit⟩
  · intro H; cases isEmpty_or_nonempty K with
    | inl empty => exact Or.inl empty
    | inr ne =>
      refine Or.inr (lt_of_le_of_ne (aleph0_le_cof_iff.mpr (one_lt_cof_iff.mpr lim)) ?_)
      exact fun eq => cmp_not_homeo eq.symm H
  · rintro (empty | large)
    · exact isHomeomorph_iff_continuous_bijective.mpr ⟨cmp_cont, fun x _ _ =>
        isEmptyElim (comparison o K x).2, fun x => isEmptyElim x.2⟩
    · exact homeo_above o K large

/-- **The marked ordinal-product homeomorphism takes precisely the remainder to the terminal face.**
For uncountable cofinality and compact Hausdorff $K$ there is a homeomorphism from the
Stone–Čech compactification onto the capped ordinal product. It fixes the included points;
a point is outside the image of the original product exactly when its image has ordinal
coordinate equal to the endpoint.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Kx, printed p. 102, for context on compactifications only.
The ordinal statement here is derived. -/
theorem marked_cap (cof : ℵ₀ < o.cof) : ∃ e : StoneCech (Iio o × K) ≃ₜ Iic o × K,
    (∀ p, e (stoneCechUnit p) = includeFace p) ∧
    ∀ z, z ∉ range stoneCechUnit ↔ (e z).1 = tip o := by
  let e := (homeo_above o K cof).homeomorph
  refine ⟨e, cmp_unit, ?_⟩; intro z; constructor
  · intro outside; apply Subtype.ext; by_contra ne
    let q := e z
    have lt : q.1.val < o := lt_of_le_of_ne q.1.property ne
    let p : Iio o × K := (⟨q.1.val, lt⟩, q.2)
    exact outside ⟨p, e.injective ((cmp_unit p).trans (Prod.ext (Subtype.ext rfl) rfl))⟩
  · rintro top ⟨p, rfl⟩; change (comparison o K (stoneCechUnit p)).1 = tip o at top
    rw [cmp_unit] at top; exact p.1.property.ne (congrArg Subtype.val top)

end Topology.OrdinalTail
