/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CrosscapPolygon.Cohomology
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# The mod-two cup pairing on the crosscap polygon

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  Example 3.8, p. 208. Page numbers here are those of that edition.
-/

public noncomputable section

namespace AlgebraicTopology.CrosscapPolygon

variable (g : ℕ) [NeZero g]

@[expose] def triangleCup (u v : Edge g → F) (t : Triangle g) : F :=
  u (face (n := 1) 2 t) * v (face (n := 1) 0 t)

private lemma cup_total (u v : Cocycles g) :
    orientationCoordinate g (classTwo g (triangleCup g u.val v.val)) =
      ∑ j, firstCoordinate g (classOne g u) j * firstCoordinate g (classOne g v) j := by
  rw [firstCoordinate_class, firstCoordinate_class, orientationCoordinate_class,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  change u.val (.ray j true) * v.val (.rim j) + u.val (.ray j false) * v.val (.rim j) = _
  rw [← add_mul, (cocycle_on_pair g u j).1, add_right_comm, CharTwo.add_self_eq_zero, zero_add]

/-- **Mod-two cup product in the crosscap polygon.** Let the boundary sides of a coned polygon
of genus $g\geq1$ be identified in like-oriented pairs. On each ordered triangle, multiply the
first cocycle's value on its front radial edge by the second cocycle's value on its back rim
edge. The resulting degree-two cohomology class depends only on the degree-one classes of the
two inputs, with coefficients in $\mathbb Z/2$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, pp. 206–208, Example 3.8. -/
def cup (a b : HOne g) : HTwo g :=
  Quotient.liftOn₂' a b (fun u v : Cocycles g => classTwo g (triangleCup g u.val v.val)) (by
    intro u v u' v' hu hv
    have eu := congrArg (firstCoordinate g)
      (show classOne g u = classOne g u' from Quotient.sound' hu)
    have ev := congrArg (firstCoordinate g)
      (show classOne g v = classOne g v' from Quotient.sound' hv)
    apply (orientationCoordinate g).injective
    refine (cup_total g u v).trans <|
      (Finset.sum_congr rfl (fun j _ => ?_)).trans (cup_total g u' v').symm
    exact congrArg₂ (· * ·) (congrFun eu j) (congrFun ev j))

lemma cup_class (u v : Cocycles g) :
    cup g (classOne g u) (classOne g v) = classTwo g (triangleCup g u.val v.val) := by rfl

lemma cup_coordinate (a b : HOne g) : orientationCoordinate g (cup g a b) =
    ∑ j, firstCoordinate g a j * firstCoordinate g b j := by
  refine Quotient.inductionOn₂' a b (fun u v => ?_)
  change orientationCoordinate g (cup g (classOne g u) (classOne g v)) =
    ∑ j, firstCoordinate g (classOne g u) j * firstCoordinate g (classOne g v) j
  exact cup_total g u v

abbrev alpha (i : Fin g) := (firstCoordinate g).symm (Pi.single i 1)
abbrev fundamentalCoclass := (orientationCoordinate g).symm 1

/-- **Cup-product table for the nonorientable surface polygon.**
Let $\alpha_i$ be the mod-two first cohomology class dual to rim loop $a_i$ in the positive-genus
crosscap polygon, and let $\gamma$ be the degree-two class with total triangle value one. Then
$\alpha_i\smile\alpha_i=\gamma\ne0$, while $\alpha_i\smile\alpha_j=0$ for $i\ne j$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.8, p. 208. -/
theorem cup_basis (i j : Fin g) :
    cup g (alpha g i) (alpha g j) = (if i = j then fundamentalCoclass g else 0) ∧
      fundamentalCoclass g ≠ 0 := by
  classical
  constructor
  · apply (orientationCoordinate g).injective
    split_ifs with h
    · subst j; simp [cup_coordinate, alpha, fundamentalCoclass, Pi.single_apply]
    · simp [cup_coordinate, alpha, Pi.single_apply, Ne.symm h]
  · intro h
    have he := congrArg (orientationCoordinate g) h
    rw [fundamentalCoclass, AddEquiv.apply_symm_apply, map_zero] at he
    exact (by decide : (1 : F) ≠ 0) he

/-- **Parity of a cup square in the nonorientable surface polygon.**
In the genus-$g$ crosscap polygon, the square of a mod-two degree-one class is nonzero exactly
when the number of rim loops on which it has period one is odd.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.8, p. 208, for the diagonal basis pairing. The parity criterion
is its consequence for arbitrary classes. -/
theorem cup_square_ne_zero_iff (a : HOne g) :
    cup g a a ≠ 0 ↔ Odd ((Finset.univ.filter (fun j => firstCoordinate g a j = 1)).card) := by
  classical
  have ht := cup_coordinate g a a
  let S := Finset.univ.filter (fun j => firstCoordinate g a j = 1)
  have hsum : (∑ j, firstCoordinate g a j * firstCoordinate g a j) = (S.card : F) := by
    calc _ = ∑ j : Fin g, if firstCoordinate g a j = 1 then (1 : F) else 0 := by
           apply Finset.sum_congr rfl
           intro j _
           exact (by decide : ∀ x : F, x * x = if x = 1 then 1 else 0) _
         _ = _ := by simp [S]
  have e : cup g a a = 0 ↔ (S.card : F) = 0 := by
    rw [← (orientationCoordinate g).injective.eq_iff, map_zero, ht, hsum]
  exact e.not.trans (by rw [ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd])

end AlgebraicTopology.CrosscapPolygon
