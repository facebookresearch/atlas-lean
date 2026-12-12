/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.FreeGroupCohomology.Cocycles
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-!
# An integer coordinate on lines of the marked generator
-/

@[expose] public noncomputable section
open MonoidAlgebra
namespace FreeRegularCohomology
variable {S : Type} (s : S)

-- Counting all letters with sign has value one on the marked generator.
def heightHom : FreeGroup S →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd 1
abbrev height (g : FreeGroup S) : ℤ := (heightHom g).toAdd
lemma height_gen : height (FreeGroup.of s) = 1 := by simp [height, heightHom]
lemma height_mul (g h : FreeGroup S) : height (g * h) = height g + height h :=
  by rw [height, map_mul]; rfl
lemma height_pow (n : ℤ) : height (FreeGroup.of s ^ n) = n := by
  change (heightHom (FreeGroup.of s ^ n)).toAdd = n
  rw [map_zpow]; change n • (heightHom (FreeGroup.of s)).toAdd = n
  rw [show (heightHom (FreeGroup.of s)).toAdd = 1 from height_gen s]; simp
abbrev Base (S : Type) := {g : FreeGroup S // height g = 0}

def foot (g : FreeGroup S) : Base S :=
  ⟨FreeGroup.of s ^ (-height g) * g, by rw [height_mul, height_pow]; omega⟩
def atHeight (b : Base S) (n : ℤ) : FreeGroup S := FreeGroup.of s ^ n * b.1
lemma level_at (b : Base S) (n : ℤ) : height (atHeight s b n) = n := by
  rw [atHeight, height_mul, height_pow, b.2, add_zero]
lemma at_foot (g : FreeGroup S) : atHeight s (foot s g) (height g) = g := by
  change FreeGroup.of s ^ height g * (FreeGroup.of s ^ (-height g) * g) = g;
  rw [← mul_assoc, ← zpow_add]; simp
lemma foot_at (b : Base S) (n : ℤ) : foot s (atHeight s b n) = b := by
  apply Subtype.ext;
  change FreeGroup.of s ^ (-height (atHeight s b n)) * (FreeGroup.of s ^ n * b.1) = b.1
  rw [level_at, ← mul_assoc, ← zpow_add]; simp
lemma step_at (b : Base S) (n : ℤ) : FreeGroup.of s * atHeight s b n = atHeight s b (n + 1) := by
  change _ * (_ ^ n * _) = _ ^ (n + 1) * _; rw [← mul_assoc, add_comm n 1, zpow_add, zpow_one]

/-- **Integer height cuts every line of a marked free generator exactly once.**
Give every generator height one, counting inverse letters negatively. Every group element
is uniquely $s^k b$ for a height-zero element $b$ and an integer $k$. Thus height-zero
elements label the orbits under left multiplication by the marked generator $s$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336, for regular cohomology of finite graphs. The transversal
and integer height coordinates used in the computation are derived here. -/
def lineCoordinates : FreeGroup S ≃ Base S × ℤ where
  toFun g := (foot s g, height g)
  invFun p := atHeight s p.1 p.2
  left_inv := at_foot s
  right_inv p := Prod.ext (foot_at s p.1 p.2) (level_at s p.1 p.2)

abbrev point (g : FreeGroup S) : ℤ[FreeGroup S] := MonoidAlgebra.single g 1
abbrev D : ℤ[FreeGroup S] →+ ℤ[FreeGroup S] :=
  ((Rep.leftRegular ℤ (FreeGroup S)).ρ (FreeGroup.of s)).toAddMonoidHom - AddMonoidHom.id _
lemma D_point (g : FreeGroup S) : D s (point g) = point (FreeGroup.of s * g) - point g := by
  change Representation.ofMulAction ℤ (FreeGroup S) (FreeGroup S) (FreeGroup.of s) _ - _ = _
  rw [Representation.ofMulAction_single]; rfl

def extend {B : Type} [AddCommGroup B] (v : FreeGroup S → B) : ℤ[FreeGroup S] →+ B :=
  (Finsupp.linearCombination ℤ v).toAddMonoidHom.comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom
lemma extend_point {B : Type} [AddCommGroup B] (v : FreeGroup S → B) (g : FreeGroup S) :
    extend v (point g) = v g := by
  change Finsupp.linearCombination ℤ v (Finsupp.single g 1) = _; simp
lemma point_ext {B : Type} [AddCommGroup B] {u v : ℤ[FreeGroup S] →+ B} (h : ∀ g, u (point g)
    = v (point g)) :
    u = v := by
  let e : Rep.leftRegular ℤ (FreeGroup S) ≃+ (FreeGroup S →₀ ℤ) := MonoidAlgebra.coeffAddEquiv
  suffices u.comp e.symm.toAddMonoidHom = v.comp e.symm.toAddMonoidHom by
    apply AddMonoidHom.ext; intro x
    simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      using DFunLike.congr_fun this (e x)
  apply Finsupp.addHom_ext; intro g n
  change u (MonoidAlgebra.single g n) = v (MonoidAlgebra.single g n)
  have eq : (MonoidAlgebra.single g n : ℤ[FreeGroup S]) = n • point g := by
    rw [point, MonoidAlgebra.smul_single]; simp
  rw [eq, map_zsmul, map_zsmul, h]

end FreeRegularCohomology
