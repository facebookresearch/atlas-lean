/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RationalQuotientTor.Elements
import Mathlib.Tactic

/-!
# Rational residues as both Tor inputs
-/

@[expose] public noncomputable section
open CategoryTheory
namespace ModuleCat.RationalQuotientTor

private lemma residue_order (r : ℚ) : addOrderOf (r : AddCircle (1 : ℚ)) = r.den := by
  simpa using (AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := r))

/-- **The boundary computes first Tor of rational residues with themselves.** With both
arguments equal to $\mathbb Q/\mathbb Z$, the boundary is an additive isomorphism to
$\mathbb Q/\mathbb Z$. The inverse image of a rational residue has additive order equal
to its reduced denominator, including order one for the zero residue.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 2, printed p. 267, for the general torsion identification. The self-coefficient
case and denominator readout are derived here. -/
def self : ((Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).obj
    (ModuleCat.of ℤ (AddCircle (1 : ℚ))) ≃+ AddCircle (1 : ℚ) :=
  AddEquiv.ofBijective (boundary (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom.toAddMonoidHom
    ⟨boundary_injective _, fun a => by
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) a
      have h : IsOfFinAddOrder (r : AddCircle (1 : ℚ)) := addOrderOf_pos_iff.mp
        ((residue_order r).symm ▸ r.pos)
      exact ((existsUnique_class _).mpr h).exists⟩

lemma self_read (x) : self x = boundary (ModuleCat.of ℤ (AddCircle (1 : ℚ))) x := rfl
lemma denominator (r : ℚ) : addOrderOf (self.symm (r : AddCircle (1 : ℚ))) = r.den :=
  (self.symm.addOrderOf_eq _).trans (residue_order r)

end ModuleCat.RationalQuotientTor
