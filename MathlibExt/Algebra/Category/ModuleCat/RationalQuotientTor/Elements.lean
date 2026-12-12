/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RationalQuotientTor.Cyclic
import Mathlib.Tactic

/-!
# Finite-order elements and marked lifts
-/

@[expose] public noncomputable section
open CategoryTheory
namespace ModuleCat.RationalQuotientTor
variable {G : Type} [AddCommGroup G]

-- The same boundary with the usual additive torsion subgroup as its codomain.
def additiveTorsion (G : Type) [AddCommGroup G] :
    ((Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ G)).obj (ModuleCat.of ℤ (AddCircle (1 : ℚ))) ≃+
      AddCommGroup.torsion G :=
  (torsionEquiv (ModuleCat.of ℤ G)).trans (AddEquiv.addSubgroupCongr Submodule.torsion_int)

lemma additiveTorsion_val (x) : (additiveTorsion G x).val = boundary (ModuleCat.of ℤ G) x :=
  torsionEquiv_val ..

/-- **The inverse Tor comparison lifts each element of finite additive order uniquely.**
In an abelian group $A$, an element is the boundary of a unique class in first Tor with
$\mathbb Q/\mathbb Z$ exactly when it has finite additive order. In particular this tests
membership in the ordinary torsion subgroup of $A$, not in the subgroup killed by any
single prescribed integer.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 2, printed p. 267. The unique-lift statement uses the coefficient boundary. -/
lemma existsUnique_class (a : G) :
    (∃! x, boundary (ModuleCat.of ℤ G) x = a) ↔ IsOfFinAddOrder a := by
  have h : a ∈ Submodule.torsion ℤ G ↔ IsOfFinAddOrder a := by
    change a ∈ (Submodule.torsion ℤ G).toAddSubgroup ↔ _; rw [Submodule.torsion_int]; rfl
  rw [← h, ← show (boundary (ModuleCat.of ℤ G)).hom.range = Submodule.torsion ℤ G from
    range_boundary _]
  constructor
  · rintro ⟨x, hx, _⟩; exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩; exact ⟨x, hx, fun y hy => boundary_injective _ (hy.trans hx.symm)⟩

private def onGenerator (a : G) (n : ℕ) (ha : n • a = 0) :
    ModuleCat.of ℤ (ZMod n) ⟶ ModuleCat.of ℤ G :=
  ModuleCat.ofHom (ZMod.lift n
    ⟨zmultiplesHom G a, by simpa [zmultiplesHom_apply] using ha⟩).toIntLinearMap

private lemma onGenerator_one (a : G) (n : ℕ) (ha : n • a = 0) : onGenerator a n ha 1 = a := by
  let f : {f : ℤ →+ G // f n = 0} := ⟨zmultiplesHom G a, by simpa [zmultiplesHom_apply] using ha⟩
  have h := ZMod.lift_coe n f 1
  change (ZMod.lift n f) (1 : ZMod n) = a
  simpa only [Int.cast_one, zmultiplesHom_apply, one_zsmul, f] using h

/-- **Each rational quotient Tor class is induced by a marked cyclic class of its order.**
For a first Tor class with $\mathbb Q/\mathbb Z$ coefficients, let $a$ be its boundary.
There is a positive integer $n$, equal to the additive order of $a$, and a map from
$\mathbb Z/n$ sending $1$ to $a$ that sends the marked cyclic Tor class to the original
class. The coefficient argument stays fixed under this map.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 2, printed p. 267, for the torsion identification. The cyclic lifting statement
is derived here. -/
lemma cyclic_source (x) :
    ∃ (n : ℕ) (hn : NeZero n) (f : ModuleCat.of ℤ (ZMod n) ⟶ ModuleCat.of ℤ G),
    n = addOrderOf (boundary (ModuleCat.of ℤ G) x) ∧ f 1 = boundary (ModuleCat.of ℤ G) x ∧
    ((Tor (ModuleCat.{0} ℤ) 1).map f).app (ModuleCat.of ℤ (AddCircle (1 : ℚ)))
        (@generator n hn) = x := by
  let a := boundary (ModuleCat.of ℤ G) x
  have ha : IsOfFinAddOrder a :=
    (existsUnique_class a).mp ⟨x, rfl, fun _ h => boundary_injective _ h⟩
  have hn : NeZero (addOrderOf a) := ⟨ha.addOrderOf_pos.ne'⟩
  let f := onGenerator a (addOrderOf a) (addOrderOf_nsmul_eq_zero _)
  have hf : f 1 = a := onGenerator_one ..
  exact ⟨_, hn, f, rfl, hf, boundary_injective _ ((generator_map _ f).trans hf)⟩

end ModuleCat.RationalQuotientTor
