/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.DegreeProperties
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Analysis.Normed.Module.Ball.Action

/-!
# Free actions on even-dimensional spheres

The integral degree of a fixed-point-free self-map of an even sphere is $-1$. Two such maps
compose to a map of degree $1$, so their composite has a fixed point. For a free group action
this forces the product of any two nonidentity elements to be the identity. Conversely, the
antipodal involution realizes the order-two action in every dimension.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  property (g) and Proposition 2.29, pp. 134–135. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicTopology

/-- **Composing two fixed-point-free self-maps of an even sphere gives a fixed point.**
Let $n\ge0$ be even and let $f,g:S^n\to S^n$ be continuous maps with no fixed points.
Then $g\circ f$ fixes at least one point of $S^n$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, properties (d) and (g), pp. 134–135, and the degree argument in
Proposition 2.29, p. 135. The composition statement is derived here. -/
theorem exists_fixedPoint_comp_of_even_sphere {n : ℕ} (hn : Even n)
    (f g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) (hf : ∀ x, f x ≠ x) (hg : ∀ x, g x ≠ x) :
    ∃ x, g (f x) = x := by
  by_contra h
  let Z := AddCommGrpCat.of ℤ
  have negDeg (k : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) (hk : ∀ x, k x ≠ x) :
      reducedSphereDegreeEndomorphism Z n k = -𝟙 Z := by
    rw [reducedSphereDegreeEndomorphism_of_noFixedPoint Z n k hk, pow_succ, hn.neg_one_pow,
      one_mul, neg_one_zsmul]
  have e : -𝟙 Z = 𝟙 Z := by
    calc
      -𝟙 Z = reducedSphereDegreeEndomorphism Z n (f ≫ g) :=
        (negDeg _ fun x hx => h ⟨x, hx⟩).symm
      _ = reducedSphereDegreeEndomorphism Z n f ≫ reducedSphereDegreeEndomorphism Z n g :=
        reducedSphereDegreeEndomorphism_comp Z n f g
      _ = 𝟙 Z := by rw [negDeg f hf, negDeg g hg, Preadditive.neg_comp, Category.id_comp, neg_neg]
  have bad : (-1 : ℤ) = 1 := ConcreteCategory.congr_hom e (1 : ℤ)
  omega

/-- **The order-two group acts on every sphere by the antipodal involution.** For every integer
$n\ge0$, there is an action of the cyclic group $\mathbb Z/2$ on $S^n$ by homeomorphisms in
which the nonidentity element sends $x$ to $-x$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Proposition 2.29, p. 135 (antipodal action). -/
@[expose] def sphereAntipodalAction (n : ℕ) :
    Multiplicative (ZMod 2) →* (↥(TopCat.sphere.{0} n) ≃ₜ ↥(TopCat.sphere.{0} n)) where
  toFun a := if a = 1 then 1 else sphereAntipodalHomeo n
  map_one' := ite_eq_left rfl
  map_mul' a b := by
    let s := Multiplicative.ofAdd (1 : ZMod 2)
    have cases₂ : ∀ c : Multiplicative (ZMod 2), c = 1 ∨ c = s := by decide
    have hs : s * s = 1 := by decide
    have hs' : s ≠ 1 := by decide
    have square : sphereAntipodalHomeo.{0} n * sphereAntipodalHomeo n = 1 :=
      Homeomorph.ext (sphereAntipodalHomeo_apply_apply n)
    rcases cases₂ a with rfl | rfl <;> rcases cases₂ b with rfl | rfl <;> simp [hs, hs', square]

theorem sphereAntipodalAction_free (n : ℕ) {a : Multiplicative (ZMod 2)} (ha : a ≠ 1)
    (x : TopCat.sphere.{0} n) : sphereAntipodalAction n a x ≠ x := by
  change (if a = 1 then 1 else sphereAntipodalHomeo n) x ≠ x
  rw [ite_eq_right ha]
  exact fun h => (ne_neg_of_mem_unit_sphere ℝ x.down) (congrArg ULift.down h).symm

variable {G : Type u} [Group G]

/-- **A nontrivial group acting freely on an even sphere has order two.** Let $G$ be a
nontrivial group acting on $S^n$ by homeomorphisms, with $n\ge0$ even. If every nonidentity
element acts without a fixed point, then $G$ has exactly two elements. No finiteness assumption
on $G$ is needed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Proposition 2.29, p. 135. -/
theorem card_eq_two_of_free_even_sphere_action [Nontrivial G] {n : ℕ} (hn : Even n)
    (ρ : G →* (↥(TopCat.sphere.{0} n) ≃ₜ ↥(TopCat.sphere.{0} n)))
    (free : ∀ a : G, a ≠ 1 → ∀ x, ρ a x ≠ x) : Nat.card G = 2 := by
  have cancel (a b : G) (ha : a ≠ 1) (hb : b ≠ 1) : a * b = 1 := by
    let f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n := (TopCat.isoOfHomeo (ρ b)).hom
    let g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n := (TopCat.isoOfHomeo (ρ a)).hom
    obtain ⟨x, hx⟩ := exists_fixedPoint_comp_of_even_sphere hn f g (free b hb) (free a ha)
    by_contra hab
    apply free (a * b) hab x
    rw [map_mul]
    exact hx
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  exact (Nat.card_eq_two_iff' 1).mpr ⟨a, ha, fun b hb =>
    mul_left_cancel ((cancel a b ha hb).trans (cancel a a ha ha).symm)⟩

/-- **Classification of groups admitting free actions on an even-dimensional sphere.**
Let $n\ge0$ be even and let $G$ be a nontrivial group. There is a free action of $G$ on $S^n$
by homeomorphisms if and only if $G$ is isomorphic to the cyclic group $\mathbb Z/2$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Proposition 2.29, p. 135. -/
theorem exists_free_even_sphere_action_iff [Nontrivial G] {n : ℕ} (hn : Even n) :
    (∃ ρ : G →* (↥(TopCat.sphere.{0} n) ≃ₜ ↥(TopCat.sphere.{0} n)),
      ∀ a : G, a ≠ 1 → ∀ x, ρ a x ≠ x) ↔ Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  constructor
  · rintro ⟨ρ, hρ⟩
    have h₂ : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
    exact ⟨mulEquivOfPrimeCardEq (card_eq_two_of_free_even_sphere_action hn ρ hρ) h₂⟩
  · rintro ⟨e⟩
    refine ⟨(sphereAntipodalAction n).comp e.toMonoidHom, fun a ha x => ?_⟩
    exact sphereAntipodalAction_free n (fun he => ha ((map_eq_one_iff e e.injective).mp he)) x

end AlgebraicTopology
