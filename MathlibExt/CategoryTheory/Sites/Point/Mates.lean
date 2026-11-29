/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, Avocado
module
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Product coordinates of point adjunctions and their mates

Let J be a topology on C and A a coefficient category with w-sized products and colimits of
size (w,w). For a point Φ of fiber universe w, its skyscraper at M has value ∏_{x∈Φ(U)}M. The
local germ map followed by the stalk–skyscraper counit is projection at x.

For a point morphism j : Φ → Ψ, the mate on skyscrapers reindexes these products by j_U : Ψ(U)
→ Φ(U). Skyscraper restriction along a site morphism similarly reindexes by its fiber map;
this last formula needs only the product hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w u' v'

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Type u'} [Category.{v'} A] [HasProducts.{w} A] [HasColimitsOfSize.{w, w} A]

/-- Let J be a topology on C, A have w-sized products and colimits of size (w,w), Φ : Point.{w} J,
M ∈ A, U ∈ C, and x ∈ Φ(U). The germ map ∏_{Φ(U)}M → Φ^*(Φ_*M), followed by the
stalk–skyscraper counit Φ^*(Φ_*M) → M, equals the product projection π_x. Category and fiber
universes may be independent. -/
@[reassoc (attr := simp)]
lemma toPresheafFiber_skyscraperSheafAdjunction_counit (Φ : Point.{w} J)
    (M : A) (U : C) (x : Φ.fiber.obj U) :
    Φ.toPresheafFiber U x ((Φ.skyscraperSheafFunctor.obj M).obj) ≫
        Φ.skyscraperSheafAdjunction.counit.app M = Pi.π (fun (_ : Φ.fiber.obj U) => M) x := by
  let S : Sheaf J A ⥤ A := Φ.sheafFiber (A := A)
  let R : A ⥤ Sheaf J A := Φ.skyscraperSheafFunctor (A := A)
  let adj : S ⊣ R := Φ.skyscraperSheafAdjunction (A := A)
  let Q : Sheaf J A := R.obj M
  let g : Q.obj ⟶ Φ.skyscraperPresheaf M :=
    (sheafToPresheaf J A).map (𝟙 Q)
  have he : (adj.homEquiv Q M).symm (𝟙 Q) =
      Φ.skyscraperPresheafHomEquiv.symm g :=
    Φ.skyscraperSheafAdjunction_homEquiv_symm_apply (F := Q) (M := M) (𝟙 Q)
  have hc : (adj.homEquiv Q M).symm (𝟙 Q) = adj.counit.app M := by
    rw [Adjunction.homEquiv_counit]
    exact (congrArg (fun f : S.obj Q ⟶ S.obj Q => f ≫ adj.counit.app M)
      (S.map_id Q)).trans (Category.id_comp (adj.counit.app M))
  have hg : g = 𝟙 Q.obj := (sheafToPresheaf J A).map_id Q
  change Φ.toPresheafFiber U x Q.obj ≫ adj.counit.app M = _
  calc
    _ = Φ.toPresheafFiber U x Q.obj ≫ (adj.homEquiv Q M).symm (𝟙 Q) :=
      congrArg (fun f : S.obj Q ⟶ M => Φ.toPresheafFiber U x Q.obj ≫ f) hc.symm
    _ = Φ.toPresheafFiber U x Q.obj ≫ Φ.skyscraperPresheafHomEquiv.symm g :=
      congrArg (fun f : S.obj Q ⟶ M => Φ.toPresheafFiber U x Q.obj ≫ f) he
    _ = g.app (op U) ≫ Pi.π (fun (_ : Φ.fiber.obj U) => M) x :=
      Φ.toPresheafFiber_skyscraperPresheafHomEquiv_symm (P := Q.obj) g U x
    _ = Pi.π (fun (_ : Φ.fiber.obj U) => M) x := by
      rw [hg, NatTrans.id_app, Category.id_comp]

/-- Let J be a topology on C and A have w-sized products and colimits of size (w,w). For points
Φ,Ψ and j : Φ → Ψ, write j_U : Ψ(U) → Φ(U) for its fiber map. The adjoint mate on skyscrapers
is a map Φ_*M → Ψ_*M whose U-component t satisfies t_U≫π_y=π_{j_U(y)} for every y ∈ Ψ(U). This
specifies its product reindexing coordinates. -/
lemma conjugateEquiv_sheafFiber_app_π {Φ Ψ : Point.{w} J} (j : Φ ⟶ Ψ)
    (M : A) (U : C) (y : Ψ.fiber.obj U) :
    ((conjugateEquiv Φ.skyscraperSheafAdjunction Ψ.skyscraperSheafAdjunction
          (j.sheafFiber (A := A))).app M).hom.app (op U) ≫
        Pi.π (fun (_ : Ψ.fiber.obj U) => M) y =
      Pi.π (fun (_ : Φ.fiber.obj U) => M) (j.hom.app U y) := by
  let SΦ : Sheaf J A ⥤ A := Φ.sheafFiber (A := A)
  let SΨ : Sheaf J A ⥤ A := Ψ.sheafFiber (A := A)
  let RΦ : A ⥤ Sheaf J A := Φ.skyscraperSheafFunctor (A := A)
  let RΨ : A ⥤ Sheaf J A := Ψ.skyscraperSheafFunctor (A := A)
  let adjΦ : SΦ ⊣ RΦ := Φ.skyscraperSheafAdjunction (A := A)
  let adjΨ : SΨ ⊣ RΨ := Ψ.skyscraperSheafAdjunction (A := A)
  let α : SΨ ⟶ SΦ := j.sheafFiber (A := A)
  let t : RΦ ⟶ RΨ := conjugateEquiv adjΦ adjΨ α
  let Q : Sheaf J A := RΦ.obj M
  let β : Q ⟶ RΨ.obj M := t.app M
  have hm : Ψ.presheafFiber.map β.hom ≫ adjΨ.counit.app M =
      j.presheafFiber.app Q.obj ≫ adjΦ.counit.app M :=
    conjugateEquiv_counit adjΦ adjΨ α M
  have h := congrArg (fun f : Ψ.presheafFiber.obj Q.obj ⟶ M =>
    Ψ.toPresheafFiber U y Q.obj ≫ f) hm
  rw [Ψ.toPresheafFiber_naturality_assoc,
    toPresheafFiber_skyscraperSheafAdjunction_counit] at h
  have hj : Ψ.toPresheafFiber U y Q.obj ≫ j.presheafFiber.app Q.obj =
      Φ.toPresheafFiber U (j.hom.app U y) Q.obj := by
    simpa only [Hom.presheafFiber] using
      (Ψ.toPresheafFiber_presheafFiberDesc
        (P := Q.obj) (φ := fun X x => Φ.toPresheafFiber X (j.hom.app X x) Q.obj)
        (hφ := by
          intro X Y f x
          rw [Φ.toPresheafFiber_w]
          exact congrArg
            (fun z => Φ.toPresheafFiber Y z Q.obj)
            (j.hom.naturality_apply f x).symm) U y)
  rw [← Category.assoc, hj] at h
  rw [toPresheafFiber_skyscraperSheafAdjunction_counit] at h
  exact h

end CategoryTheory.GrothendieckTopology.Point

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {A : Type*} [Category* A] [HasProducts.{w} A]

/-- Let J be a topology on C, A have w-sized products, Φ : Point.{w} J, and M ∈ A. For g : U → V
and z ∈ Φ(U), restriction Φ_*M(V) → Φ_*M(U) followed by π_z equals π_{Φ(g)(z)}. The
restriction map thus reindexes the product by Φ(g) : Φ(U) → Φ(V), without a colimit hypothesis
on A. -/
lemma skyscraperSheaf_restrict_π (Φ : Point.{w} J) (M : A)
    {U V : C} (g : U ⟶ V) (z : Φ.fiber.obj U) :
    (Φ.skyscraperSheafFunctor.obj M).obj.map g.op ≫ Pi.π (fun (_ : Φ.fiber.obj U) => M) z =
      Pi.π (fun (_ : Φ.fiber.obj V) => M) (Φ.fiber.map g z) := by
  change Limits.Pi.map' (f := fun (_ : Φ.fiber.obj V) => M)
      (g := fun (_ : Φ.fiber.obj U) => M) (Φ.fiber.map g) (fun _ => 𝟙 M) ≫
        Pi.π (fun (_ : Φ.fiber.obj U) => M) z = _
  exact (Limits.Pi.map'_comp_π (f := fun (_ : Φ.fiber.obj V) => M)
    (g := fun (_ : Φ.fiber.obj U) => M) (Φ.fiber.map g) (fun _ => 𝟙 M) z).trans
      (Category.comp_id (Pi.π (fun (_ : Φ.fiber.obj V) => M) (Φ.fiber.map g z)))

end CategoryTheory.GrothendieckTopology.Point
