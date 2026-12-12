/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.Data.List.TFAE

namespace WantedExt.AlgebraicGeometry.FiberedInGroupoids

open CategoryTheory

universe uC vC uS vS

/-- **Characterization of categories fibered in groupoids.** For categories `C` and `S` and a
functor `p : S ⥤ C`, the following are equivalent:
1. Every base arrow admits a lift with prescribed codomain, and for arrows `φ : y ⟶ x`,
   `ψ : z ⟶ x` and `h : p.obj y ⟶ p.obj z` with `h ≫ p.map ψ = p.map φ`, there is a unique
   `χ : y ⟶ z` with `p.map χ = h` and `χ ≫ ψ = φ`.
2. `p` is fibered and every arrow of `S` is strongly cartesian.
3. `p` is fibered and every fiber category `p.Fiber U` is a groupoid.

Lifts are expressed by `Functor.IsHomLift`; pullbacks here mean cartesian lifts along base
arrows. In Lean, `f ≫ g` means first `f`, then `g`.

Sources: The Stacks Project, [Definition, Tag 003T](https://stacks.math.columbia.edu/tag/003T)
and [Lemma, Tag 003V](https://stacks.math.columbia.edu/tag/003V), revision `a04446e57ec1`;
A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in
*Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, §3.3,
Proposition 3.22, pp. 58–60. -/
theorem_wanted characterization
    (C : Type uC) (S : Type uS) [Category.{vC} C] [Category.{vS} S] (p : S ⥤ C) :
    List.TFAE [
      ((∀ (U V : C) (f : V ⟶ U) (x : p.Fiber U),
          ∃ (y : S) (φ : y ⟶ x.val), p.IsHomLift f φ) ∧
        ∀ (x y z : S) (φ : y ⟶ x) (ψ : z ⟶ x) (h : p.obj y ⟶ p.obj z),
          h ≫ p.map ψ = p.map φ →
            ∃! χ : y ⟶ z, p.map χ = h ∧ χ ≫ ψ = φ),
      (p.IsFibered ∧ ∀ (x y : S) (φ : x ⟶ y), p.IsStronglyCartesian (p.map φ) φ),
      (p.IsFibered ∧ ∀ U : C, IsGroupoid (p.Fiber U))]

end WantedExt.AlgebraicGeometry.FiberedInGroupoids
