/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.HSpaceTranslation.Units
public import MathlibExt.Topology.Homotopy.HSpaceTranslation.Fibers

/-!
# Component translations for topological monoids
-/

public noncomputable section
open ContinuousMap
open scoped HSpaces
namespace HSpace.Translation
variable {M : Type*} [TopologicalSpace M] [Monoid M] [ContinuousMul M]

section
attribute [local instance] IsTopologicalGroup.toHSpace

lemma associativeMonoid : Associative M := by
  have e : bracketLeft M = bracketRight M := by ext x; exact mul_assoc ..
  unfold Associative; rw [e]

/-- **A unit of a topological monoid translates the unit path component.**
If $u$ is an algebraic unit, multiplication on the left by $u$ carries the unit path
component homotopy equivalently to the path component of $u$. Its inverse is multiplication
by $u^{-1}$. Other elements of the monoid need not be invertible.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 3, printed p. 291, for grouplike H-spaces. This specialization to a single
unit in a monoid is derived here. -/
def unitComponent (u : Mˣ) : pathComponent (1 : M) ≃ₕ pathComponent (u : M) :=
  fromUnitLeft associativeMonoid (u : M) (↑u⁻¹ : M)
    (by change Joined (u.val * u.inv) 1; rw [u.val_inv])
    (by change Joined (u.inv * u.val) 1; rw [u.inv_val])

lemma unitComponent_apply (u : Mˣ) (x) : (unitComponent u x).val = u.val * x.val := by
  exact fromUnitLeft_apply ..

/-- **For a discrete monoid a translation is a homotopy equivalence exactly at a unit.**
With discrete topology, left multiplication by $a$ is a homotopy equivalence of the monoid
precisely when $a$ is an algebraic unit. This is a condition on the specified translation,
not merely on the homotopy types of the (singleton) path components.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 3, printed p. 291, for grouplike H-spaces. The discrete criterion is derived here. -/
lemma discrete_left [DiscreteTopology M] (a : M) :
    (∃ E : M ≃ₕ M, E.toFun = left a) ↔ IsUnit a := by
  let _ := componentMonoid (associativeMonoid (M := M))
  rw [leftEquiv_iff_unit associativeMonoid, isUnit_iff_exists, isUnit_iff_exists]
  constructor
  · rintro ⟨c, p, q⟩; obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective c
    have eq_one {t : M} (ht : Joined t 1) : t = 1 := by
      have e := pathComponent_subset_component (1 : M) ht.symm
      simpa using e
    exact ⟨b, eq_one (Quotient.exact p), eq_one (Quotient.exact q)⟩
  · rintro ⟨b, p, q⟩
    exact ⟨.mk b, congrArg ZerothHomotopy.mk p, congrArg ZerothHomotopy.mk q⟩

end
end HSpace.Translation
