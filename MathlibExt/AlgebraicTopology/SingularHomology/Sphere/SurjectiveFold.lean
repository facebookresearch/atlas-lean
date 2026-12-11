/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sphere.EquatorialFold
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Degree

/-!
# Surjections of degree zero on the standard spheres

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  p. 134 (degree) and Exercise 4, p. 155. Page numbers refer to that edition.
-/

public noncomputable section

open CategoryTheory Limits Metric

namespace AlgebraicTopology.SphereFold

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin ((m + 1) + 1))
private abbrev S (m : ℕ) := sphere (0 : E m) 1
private lemma rank (m : ℕ) : 1 < Module.finrank ℝ (E m) := by simp [E]

/-- **The equatorial fold on the standard positive-dimensional sphere.** Choose the last
coordinate axis as normal and its positive pole as target. Project onto the equatorial
disk and collapse its rim. The identification with the target sphere uses a chosen
continuous linear equivalence of the equatorial hyperplane with itself; the rim goes to
the positive pole.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 8, for the disk quotient, and §2.2, Exercise 4, p. 155, for
the problem. The specified fold is derived here. -/
def standard (m : ℕ) : TopCat.sphere.{0} (m + 1) ⟶ TopCat.sphere.{0} (m + 1) :=
  TopCat.ofHom ((ContinuousMap.uliftEquiv _ _).symm
    (fold (northPt (m + 1)) (northPt (m + 1)) (rank m)))

lemma standard_apply (m : ℕ) (x : TopCat.sphere.{0} (m + 1)) : standard m x =
    ULift.up (fold (northPt (m + 1)) (northPt (m + 1)) (by simp) x.down) := by
  unfold standard; rfl

private lemma standard_null (m : ℕ) : (standard m).hom.Nullhomotopic := by
  let f := fold (northPt (m + 1)) (northPt (m + 1)) (rank m)
  let down : C(TopCat.sphere.{0} (m + 1), S m) := ⟨ULift.down, continuous_uliftDown⟩
  let up : C(S m, TopCat.sphere.{0} (m + 1)) := ⟨ULift.up, continuous_uliftUp⟩
  exact ((fold_nullhomotopic _ _ (rank m) : f.Nullhomotopic).comp_left down).comp_right up

/-- **A surjective self-map of degree zero in every positive dimension.** On the standard
sphere of dimension $m+1$, the equatorial fold is a continuous surjection homotopic to a
constant. Its degree endomorphism on top reduced singular homology is zero for every
abelian coefficient group, in particular for the integers.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 4, p. 155, for integer degree. The assertion for every abelian coefficient
group and the specified nullhomotopic witness are derived here. -/
theorem standard_surjective_degree_zero (m : ℕ) : Function.Surjective (standard m) ∧
    (standard m).hom.Nullhomotopic ∧ ∀ R : AddCommGrpCat.{0},
      reducedSphereDegreeEndomorphism R (m + 1) (standard m) = 0 := by
  refine ⟨?_, standard_null m, ?_⟩
  · rintro ⟨y⟩
    obtain ⟨x, hx⟩ := fold_surjective (northPt (m + 1)) (northPt (m + 1)) (rank m) y
    exact ⟨ULift.up x, (standard_apply m _).trans (congrArg ULift.up hx)⟩
  · intro R
    obtain ⟨c, ⟨H⟩⟩ := standard_null m
    let k : TopCat.sphere.{0} (m + 1) ⟶ TopCat.sphere.{0} (m + 1) :=
      TopCat.ofHom (ContinuousMap.const _ c)
    rw [reducedSphereDegreeEndomorphism_eq_of_homotopy R (m + 1) (g := k) H]
    apply reducedSphereDegreeEndomorphism_eq_zero_of_factorization R _
      (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
      (TopCat.ofHom (ContinuousMap.const PUnit c)) rfl
    exact isZero_reducedSingularHomology_of_contractible AddCommGrpCat R _ PUnit

/-- **Surjectivity of the fold does not give a homotopy right inverse.** No continuous
sphere self-map followed by the equatorial fold in positive dimension can be homotopic
to the identity map.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 134, for homotopy invariance and multiplicativity of integer degree.
The obstruction for the surjection requested in Exercise 4, p. 155, is derived here. -/
theorem no_homotopy_section (m : ℕ) (g : TopCat.sphere.{0} (m + 1) ⟶ TopCat.sphere.{0} (m + 1)) :
    ¬ Nonempty (TopCat.Homotopy (g ≫ standard m) (𝟙 _)) := by
  rintro ⟨H⟩
  let Z := AddCommGrpCat.of ℤ
  have e := reducedSphereDegreeEndomorphism_eq_of_homotopy Z _ H
  rw [reducedSphereDegreeEndomorphism_comp, (standard_surjective_degree_zero m).2.2 Z,
    comp_zero, reducedSphereDegreeEndomorphism_id] at e
  exact (by decide : (0 : ℤ) ≠ 1) (ConcreteCategory.congr_hom e (1 : ℤ))

/-- **A surjective integer-degree-zero sphere self-map exists exactly in positive dimension.**
For a standard sphere of dimension $n\ge0$, a continuous self-map that is onto and acts
by zero on top reduced integral homology exists if and only if $n>0$.

Source: Posed for $n\ge1$ in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 4, p. 155. The exclusion of dimension zero is derived here. -/
theorem exists_surjective_degree_zero_iff (n : ℕ) :
    (∃ f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n, Function.Surjective f ∧
      reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) n f = 0) ↔ 0 < n := by
  cases n with
  | succ m => exact ⟨fun _ => Nat.succ_pos _, fun _ => ⟨standard m,
      (standard_surjective_degree_zero m).1, (standard_surjective_degree_zero m).2.2 _⟩⟩
  | zero =>
    refine ⟨?_, by omega⟩
    rintro ⟨f, hf, hz⟩
    let : Finite (TopCat.sphere.{0} 0) := Finite.of_equiv Bool sphereZeroHomeoBool.symm.toEquiv
    let : DiscreteTopology (TopCat.sphere.{0} 0) := sphereZeroHomeoBool.symm.discreteTopology
    have : IsIso f := TopCat.isIso_of_bijective_of_isOpenMap f hf.bijective_of_finite
      (fun _ _ => isOpen_discrete _)
    let Z := AddCommGrpCat.of ℤ
    have h := reducedSphereDegreeEndomorphism_comp Z 0 (inv f) f
    rw [IsIso.inv_hom_id, reducedSphereDegreeEndomorphism_id, hz, comp_zero] at h
    exact False.elim ((by decide : (1 : ℤ) ≠ 0) (ConcreteCategory.congr_hom h (1 : ℤ)))

end AlgebraicTopology.SphereFold
