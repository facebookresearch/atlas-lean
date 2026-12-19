/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.HSpaceTranslation.Maps

/-!
# Detecting invertible components from the homotopy type of a translation
-/

public noncomputable section
open ContinuousMap
open scoped HSpaces
namespace HSpace.Translation
variable {X : Type*} [TopologicalSpace X] [HSpace X]

private lemma cancel_joined {a : X} {v : C(X, X)}
    (l : (v.comp (left a)).Homotopic (.id X)) {b c : X} (p : Joined (a⋀b) (a⋀c)) : Joined b c :=
  (Joined.symm ⟨l.some.evalAt b⟩).trans ((p.map v.continuous).trans ⟨l.some.evalAt c⟩)

/-- **Left translation is a homotopy equivalence exactly at invertible components.**
For a homotopy-associative H-space, left multiplication by $a$ has a homotopy inverse
if and only if the path component of $a$ is a unit in the component monoid. The inverse
map in the hypothesis need not be a translation. This test applies to one component
even when the full monoid of components is not a group.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 3, printed p. 291, for the grouplike component equivalences.
The individual criterion and converse are derived here. -/
lemma leftEquiv_iff_unit (h : Associative X) (a : X) : letI := componentMonoid h
    (∃ E : X ≃ₕ X, E.toFun = left a) ↔ IsUnit (ZerothHomotopy.mk a) := by
  let _ := componentMonoid h
  rw [isUnit_iff_exists]; constructor
  · rintro ⟨⟨f, v, l, r⟩, rfl⟩
    let b := v HSpace.e
    have p : Joined (a⋀b) HSpace.e := ⟨r.some.evalAt HSpace.e⟩
    have q : Joined (a⋀(b⋀a)) (a⋀HSpace.e) := (assoc_join h a b a).symm.trans
      ((joined_mul p (Joined.refl a)).trans ((left_unit a).trans (right_unit a).symm))
    exact ⟨.mk b, Quotient.sound p, Quotient.sound (cancel_joined l q)⟩
  · rintro ⟨c, p, q⟩; obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective c
    exact ⟨leftEquiv h a b (Quotient.exact p) (Quotient.exact q), rfl⟩

/-- **A grouplike H-space is detected by all its left translations.**
For a homotopy-associative H-space, its path-component monoid is a group exactly when
every left translation of the whole space can be equipped with a homotopy inverse.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 3, printed p. 291, for the grouplike component equivalences.
This characterization by whole-space maps is derived here. -/
lemma grouplike_iff_leftEquivs (h : Associative X) :
    Grouplike X ↔ ∀ a : X, ∃ E : X ≃ₕ X, E.toFun = left a := by
  let _ := componentMonoid h
  rw [grouplike_iff_units h]; constructor
  · intro H a; exact (leftEquiv_iff_unit h a).mpr (H _)
  · intro H c; obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective c
    exact (leftEquiv_iff_unit h a).mp (H a)

@[instance_reducible] def componentGroup (h : Associative X) (hg : Grouplike X) :
    Group (ZerothHomotopy X) :=
  letI := componentMonoid h
  groupOfIsUnit ((grouplike_iff_units h).mp hg)

end HSpace.Translation
