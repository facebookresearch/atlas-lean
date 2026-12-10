/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.DegreeSuspension
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Degrees of sphere maps that miss a point or have no fixed point

A normalized straight-line homotopy compares two sphere maps whenever their values are never
antipodal. Applied to a map and a suitable constant, this gives degree zero for a nonsurjective
map. Applied to a fixed-point-free map and the antipodal map, it gives degree $(-1)^{n+1}$.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  property (b), p. 134, and property (g), pp. 134–135. Page numbers here are those of that edition.
-/

public section

open CategoryTheory NormedSpace unitInterval

namespace AlgebraicTopology

private noncomputable def sphereHomotopyOfNotAntipodal {n : ℕ} {X : TopCat.{0}}
    (f g : X ⟶ TopCat.sphere.{0} n) (h : ∀ x, f x ≠ sphereAntipodalMap n (g x)) :
    TopCat.Homotopy f g := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let a (x : X) : E := (f x).down.val
  let b (x : X) : E := (g x).down.val
  let v (p : I × X) : E := (1 - (p.1 : ℝ)) • a p.2 + (p.1 : ℝ) • b p.2
  have ha (x : X) : ‖a x‖ = 1 := norm_eq_of_mem_sphere (f x).down
  have hb (x : X) : ‖b x‖ = 1 := norm_eq_of_mem_sphere (g x).down
  have hne (p : I × X) : v p ≠ 0 := by
    intro hz
    have hseg : (0 : E) ∈ segment ℝ (a p.2) (b p.2) :=
      ⟨1 - (p.1 : ℝ), (p.1 : ℝ), sub_nonneg.mpr p.1.2.2, p.1.2.1, sub_add_cancel _ _, hz⟩
    have hr : SameRay ℝ (-a p.2) (b p.2) := by simpa using sameRay_of_mem_segment hseg
    have he := hr.eq_of_norm_eq (by rw [norm_neg, ha, hb])
    apply h p.2
    apply ULift.down_injective
    exact Subtype.ext (neg_eq_iff_eq_neg.mp he)
  have ca : Continuous a := continuous_subtype_val.comp (continuous_uliftDown.comp f.hom.continuous)
  have cb : Continuous b := continuous_subtype_val.comp (continuous_uliftDown.comp g.hom.continuous)
  have cv : Continuous v := by dsimp only [v]; fun_prop
  refine { toFun := fun p => ULift.up ⟨normalize (v p), ?_⟩
           continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }
  · exact mem_sphere_zero_iff_norm.mpr (norm_normalize (hne p))
  · exact continuous_uliftUp.comp (((cv.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hne p))).smul
      cv).subtype_mk _)
  · intro x
    apply ULift.down_injective
    apply Subtype.ext
    change normalize (v (0, x)) = a x
    simp [v, normalize_eq_self_of_norm_eq_one (ha x)]
  · intro x
    apply ULift.down_injective
    apply Subtype.ext
    change normalize (v (1, x)) = b x
    simp [v, normalize_eq_self_of_norm_eq_one (hb x)]

/-- **Normalized straight-line homotopy to the antipodal map.** For $n \ge 0$ and a continuous
fixed-point-free map $f:S^n\to S^n$, the homotopy at time $t\in[0,1]$ sends $x$ to the unit
vector in the direction of $(1-t)f(x)-tx$. Its endpoints are $f$ and $x\mapsto -x$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, proof of property (g), pp. 134–135, for $n>0$. -/
noncomputable def sphereHomotopyAntipodalOfNoFixedPoint {n : ℕ}
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) (h : ∀ x, f x ≠ x) :
    TopCat.Homotopy f (sphereAntipodalMap n) :=
  sphereHomotopyOfNotAntipodal f _ fun x => by
    change f x ≠ sphereAntipodalHomeo n (sphereAntipodalHomeo n x)
    simpa only [sphereAntipodalHomeo_apply_apply] using h x

/-- **A sphere map without fixed points has the degree of the antipodal map.** If the continuous
map $f:S^n\to S^n$ has no fixed point, its action on $\widetilde H_n(S^n;R)\cong R$ is
multiplication by $(-1)^{n+1}$ for every abelian coefficient group $R$ and every $n\ge 0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, property (g), pp. 134–135, for integral degree in positive dimensions. -/
theorem reducedSphereDegreeEndomorphism_of_noFixedPoint (R : AddCommGrpCat.{0}) (n : ℕ)
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) (h : ∀ x, f x ≠ x) :
    reducedSphereDegreeEndomorphism R n f = (-1 : ℤ) ^ (n + 1) • 𝟙 R :=
  (reducedSphereDegreeEndomorphism_eq_of_homotopy R n
    (sphereHomotopyAntipodalOfNoFixedPoint f h)).trans
    (reducedSphereDegreeEndomorphism_sphereAntipodalMap R n)

/-- **A nonsurjective sphere map has degree zero.** For a continuous map $f:S^n\to S^n$ that
omits a point, its action on $\widetilde H_n(S^n;R)\cong R$ is zero, for any abelian group
$R$ of coefficients and every $n\ge 0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, property (b), p. 134, for integral degree in positive dimensions. -/
theorem reducedSphereDegreeEndomorphism_of_not_surjective (R : AddCommGrpCat.{0}) (n : ℕ)
    (f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) (h : ¬ Function.Surjective f) :
    reducedSphereDegreeEndomorphism R n f = 0 := by
  obtain ⟨y, hy⟩ := not_forall.mp h
  have hy' (x) : f x ≠ y := fun he => hy ⟨x, he⟩
  let c : TopCat.of PUnit ⟶ TopCat.sphere n := TopCat.ofHom
    (ContinuousMap.const PUnit (sphereAntipodalMap n y))
  let p := TopCat.isTerminalPUnit.from (TopCat.sphere.{0} n)
  have H : TopCat.Homotopy f (p ≫ c) := sphereHomotopyOfNotAntipodal f _ fun x => by
    change f x ≠ sphereAntipodalHomeo n (sphereAntipodalHomeo n y)
    simpa only [sphereAntipodalHomeo_apply_apply] using hy' x
  exact (reducedSphereDegreeEndomorphism_eq_of_homotopy R n H).trans
    (reducedSphereDegreeEndomorphism_eq_zero_of_factorization R n p c rfl
      (isZero_reducedSingularHomology_punit _ R n))

end AlgebraicTopology
