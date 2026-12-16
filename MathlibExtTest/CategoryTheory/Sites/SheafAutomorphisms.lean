/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.SheafAutomorphisms
public import MathlibExt.CategoryTheory.Monoidal.Closed.GroupObjects
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Topology.Sheaves.SheafOfFunctions
public import Mathlib.GroupTheory.Perm.Basic

/-!
Consumer tests for automorphism sheaves and groups of generalized internal-Hom
elements. The sheaf section uses an arbitrary site and value universe, with an
explicitly supplied closed sheaf category and no subcanonicity.
-/

open CategoryTheory Limits MonoidalCategory MonObj
open scoped MonObj

universe w v u

noncomputable section

namespace SheafAutomorphismsTest

section Sheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The closed structure at the call site is Mathlib's native one, with no
transport of the internal Hom functor. -/
example [MonoidalClosed (Sheaf J (Type w))] (X : Sheaf J (Type w)) :
    Grp (Sheaf J (Type w)) := Sheaf.automorphismGroup J X

attribute [local instance] Sheaf.cartesianMonoidal

example (M : Mon (Sheaf J (Type w))) :
    Mono (Sheaf.unitsInclusion J M) := inferInstance

example (M : Mon (Sheaf J (Type w))) :
    μ[(Sheaf.unitsGroup J M).X] ≫ Sheaf.unitsInclusion J M =
      (Sheaf.unitsInclusion J M ⊗ₘ Sheaf.unitsInclusion J M) ≫ μ[M.X] :=
  Sheaf.unitsInclusion_mul J M

example (M : Mon (Sheaf J (Type w))) :
    η[(Sheaf.unitsGroup J M).X] ≫ Sheaf.unitsInclusion J M = η[M.X] :=
  Sheaf.unitsInclusion_one J M

example (X : Sheaf J (Type w)) [Closed X] :
    η[(Sheaf.automorphismGroup J X).X] ≫ Sheaf.automorphismInclusion J X =
      MonoidalClosed.id X :=
  Sheaf.automorphismInclusion_one J X

example (X : Sheaf J (Type w)) [Closed X] :
    μ[(Sheaf.automorphismGroup J X).X] ≫ Sheaf.automorphismInclusion J X =
      (Sheaf.automorphismInclusion J X ⊗ₘ Sheaf.automorphismInclusion J X) ≫
        MonoidalClosed.comp X X X :=
  Sheaf.automorphismInclusion_mul J X

example (X W : Sheaf J (Type w)) [Closed X]
    (f g : W ⟶ (Sheaf.automorphismGroup J X).X)
    (h : f ≫ Sheaf.automorphismInclusion J X = g ≫ Sheaf.automorphismInclusion J X) :
    f = g :=
  (cancel_mono _).1 h

/-- The value universe is independent of the site universes: a small site with
sheaves valued in a larger universe, closed by Mathlib's sheaf instance. -/
example {D : Type} [SmallCategory D] (K : GrothendieckTopology D)
    [HasSheafify K (Type 1)] (X : Sheaf K (Type 1)) :
    Mono (Sheaf.automorphismInclusion K X) := inferInstance

/-- Supplying a closed sheaf category alone suffices; no local change of
its monoidal or closed instance is needed at the call site. -/
example [MonoidalClosed (Sheaf J (Type w))] (X : Sheaf J (Type w)) :
    Mono (Sheaf.automorphismInclusion J X) := inferInstance

/-- The compatibility bridge retains exactly the native monoidal structure
used by Mathlib's sheaf closed instance. -/
example : (Sheaf.cartesianMonoidal.{w} J).toMonoidalCategory =
    ObjectProperty.fullMonoidalSubcategory (Presheaf.IsSheaf J (A := Type w)) := rfl

example (M : Mon (Sheaf J (Type w))) :
    Presheaf.IsSheaf J (Sheaf.unitsPresheaf J M ⋙ forget GrpCat) :=
  Sheaf.unitsPresheaf_isSheaf J M

example (M : Mon (Sheaf J (Type w))) :
    (Sheaf.unitsObject J M).obj = Sheaf.unitsPresheaf J M ⋙ forget GrpCat := rfl

example (M : Mon (Sheaf J (Type w))) : IsMonHom (Sheaf.unitsInclusion J M) :=
  Sheaf.unitsInclusion_isMonHom J M

example (M : Mon (Sheaf J (Type w))) : Mono (Sheaf.unitsInclusion J M) :=
  Sheaf.unitsInclusion_mono J M

example (X : Sheaf J (Type w)) [Closed X] : Mono (Sheaf.automorphismInclusion J X) :=
  Sheaf.automorphismInclusion_mono J X

example [J.Subcanonical] (M : Mon (Sheaf J (Type (max v w)))) (U : C)
    (f g : (GrothendieckTopology.uliftYoneda.{w} J).obj U ⟶ M.X) :
    GrothendieckTopology.uliftYonedaEquiv.{w} J (CartesianMonoidalCategory.lift f g ≫ μ[M.X]) =
      (show (Sheaf.monoidPoints J M).obj (Opposite.op U) from
        GrothendieckTopology.uliftYonedaEquiv.{w} J f) *
      (show (Sheaf.monoidPoints J M).obj (Opposite.op U) from
        GrothendieckTopology.uliftYonedaEquiv.{w} J g) :=
  Sheaf.monoidPoints_uliftYonedaEquiv_mul J M U f g

example [J.Subcanonical] (M : Mon (Sheaf J (Type (max v w)))) (U : C)
    (f g : (Sheaf.monoidPoints J M).obj (Opposite.op U)) :
    let e := GrothendieckTopology.uliftYonedaEquiv.{w} (X := U) (F := M.X) J
    e.symm (f * g) = CartesianMonoidalCategory.lift (e.symm f) (e.symm g) ≫ μ[M.X] :=
  Sheaf.monoidPoints_uliftYonedaEquiv_symm_mul J M U f g

example [J.Subcanonical] (X : Sheaf J (Type (max v w))) [Closed X] (U : C)
    (f g : (Sheaf.monoidPoints J (MonoidalClosed.endMon X)).obj (Opposite.op U)) :
    let A := (GrothendieckTopology.uliftYoneda.{w} J).obj U
    let e : (A ⟶ (ihom X).obj X) ≃
        (Sheaf.monoidPoints J (MonoidalClosed.endMon X)).obj (Opposite.op U) :=
      GrothendieckTopology.uliftYonedaEquiv.{w} J
    let ev : (A ⟶ (ihom X).obj X) → (X ⊗ A ⟶ X) := MonoidalClosed.uncurry
    ev (e.symm (f * g)) = CartesianMonoidalCategory.lift (ev (e.symm f))
      (CartesianMonoidalCategory.snd X A) ≫ ev (e.symm g) :=
  Sheaf.endomorphismPoints_uncurry_mul J X U f g

end Sheaves

section Points

/-- The units of the monoid sheaf of the trivial site show the sections are
genuine units: the unit section is invertible with itself as inverse. -/
example {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (M : Mon (Sheaf J (Type w))) (U : Cᵒᵖ) :
    ((Sheaf.unitsPresheaf J M).obj U : Type w) = ((Sheaf.monoidPoints J M).obj U)ˣ := rfl

end Points

section GenElements

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

example (A : C) [Closed A] (G : Grp C) (f g : A ⟶ G.X) :
    MonoidalClosed.curryHomMulEquiv A G (f * g) =
      MonoidalClosed.curryHomMulEquiv A G f * MonoidalClosed.curryHomMulEquiv A G g :=
  map_mul _ f g

example (A : C) [Closed A] (G : Grp C) (f : A ⟶ G.X) :
    (MonoidalClosed.curryHomMulEquiv A G).symm (MonoidalClosed.curryHomMulEquiv A G f) = f :=
  MulEquiv.symm_apply_apply _ _

example (A : C) [Closed A] (G : Grp C) (f g : A ⟶ G.X) :
    MonoidalClosed.curryHomMulEquiv A G (g⁻¹ * f) =
      (MonoidalClosed.curryHomMulEquiv A G g)⁻¹ * MonoidalClosed.curryHomMulEquiv A G f :=
  MonoidalClosed.curry'_inv_mul A G f g

/-- In `Type`, the group of `Bool`-elements of the symmetric group on three
letters is noncommutative, so currying cannot be checked by commutativity alone. -/
example : (fun _ : Bool ↦ (Equiv.swap (0 : Fin 3) 1)) * (fun _ ↦ Equiv.swap 1 2) ≠
    (fun _ : Bool ↦ (Equiv.swap (1 : Fin 3) 2)) * (fun _ ↦ Equiv.swap 0 1) := by
  intro h
  have := congrFun h true
  revert this
  decide

end GenElements

section ConcreteSheaf

open TopologicalSpace Opposite CartesianMonoidalCategory MonoidalClosed

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

private abbrev J₀ := Opens.grothendieckTopology Bool
attribute [local instance] Sheaf.cartesianMonoidal

private abbrev X₀ : Sheaf J₀ (Type) := TopCat.sheafToType (TopCat.of Bool) (Fin 3)
private abbrev M₀ := MonoidalClosed.endMon X₀
private abbrev Aut₀ := (Sheaf.automorphismGroup J₀ X₀).X

private def cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def twist (x : Bool) : Equiv.Perm (Fin 3) := if x then cycle else cycle⁻¹

/-- A nonconstant automorphism: on the true point use a three-cycle, on the
false point use its inverse. It acts on sections point by point. -/
private def twistIso : X₀ ≅ X₀ where
  hom := ObjectProperty.homMk
    { app U := ↾fun s x ↦ twist x.val (s x)
      naturality _ _ _ := by ext s; rfl }
  inv := ObjectProperty.homMk
    { app U := ↾fun s x ↦ (twist x.val).symm (s x)
      naturality _ _ _ := by ext s; rfl }
  hom_inv_id := by
    apply (sheafToPresheaf J₀ Type).map_injective
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    change (fun x : U.unop ↦ (twist x.val).symm (twist x.val (s x))) = s
    funext x
    exact (twist x.val).symm_apply_apply (s x)
  inv_hom_id := by
    apply (sheafToPresheaf J₀ Type).map_injective
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    change (fun x : U.unop ↦ twist x.val ((twist x.val).symm (s x))) = s
    funext x
    exact (twist x.val).apply_symm_apply (s x)

private theorem endPoint_comp (f g : X₀ ⟶ X₀) :
    lift (curry' f) (curry' g) ≫ comp X₀ X₀ X₀ = curry' (f ≫ g) := by
  have h := curry'_comp f g
  have hl : (λ_ (𝟙_ (Sheaf J₀ Type))).inv ≫ (curry' f ⊗ₘ curry' g) =
      lift (curry' f) (curry' g) := by
    apply (sheafToPresheaf J₀ Type).map_injective
    ext U u
    rfl
  exact (congrArg (fun r ↦ r ≫ comp X₀ X₀ X₀) hl.symm).trans
    (by simpa only [Category.assoc] using h.symm)

private def isoSection (e : X₀ ≅ X₀) (U : (Opens Bool)ᵒᵖ) :
    ((Sheaf.monoidPoints J₀ M₀).obj U)ˣ where
  val := (curry' e.hom).hom.app U PUnit.unit
  inv := (curry' e.inv).hom.app U PUnit.unit
  val_inv := by
    have h := endPoint_comp e.hom e.inv
    rw [e.hom_inv_id, curry'_id] at h
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun f ↦ f.hom) h) U) PUnit.unit
  inv_val := by
    have h := endPoint_comp e.inv e.hom
    rw [e.inv_hom_id, curry'_id] at h
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun f ↦ f.hom) h) U) PUnit.unit

private def isoPoint (e : X₀ ≅ X₀) : 𝟙_ (Sheaf J₀ Type) ⟶ Aut₀ :=
  ObjectProperty.homMk
    { app U := ↾fun _ ↦ isoSection e U
      naturality _ _ i := by
        ext u
        apply Units.ext
        exact ConcreteCategory.congr_hom ((curry' e.hom).hom.naturality i) PUnit.unit }

private theorem isoPoint_inclusion (e : X₀ ≅ X₀) :
    isoPoint e ≫ Sheaf.automorphismInclusion J₀ X₀ = curry' e.hom := by
  ext U u
  rfl

example : (uncurry' (isoPoint twistIso ≫ Sheaf.automorphismInclusion J₀ X₀)).hom.app
    (op (⊤ : Opens Bool)) (fun _ ↦ (0 : Fin 3)) ⟨true, trivial⟩ = 1 := by
  rw [isoPoint_inclusion, uncurry'_curry']
  rfl

/-- The independently supplied inverse sends zero at the true point to two,
not to the forward image one. -/
example : (uncurry' (isoPoint twistIso.symm ≫ Sheaf.automorphismInclusion J₀ X₀)).hom.app
    (op (⊤ : Opens Bool)) (fun _ ↦ (0 : Fin 3)) ⟨true, trivial⟩ = 2 := by
  rw [isoPoint_inclusion, uncurry'_curry']
  rfl

example : isoPoint twistIso ≠ isoPoint (Iso.refl X₀) := by
  intro h
  have hc := congrArg (fun p ↦ p ≫ Sheaf.automorphismInclusion J₀ X₀) h
  rw [isoPoint_inclusion, isoPoint_inclusion] at hc
  have he := curry'_injective hc
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun f : X₀ ⟶ X₀ ↦ f.hom) he) (op (⊤ : Opens Bool))) (fun _ ↦ (0 : Fin 3))
  have hz := congrFun hv ⟨true, trivial⟩
  exact absurd hz (by decide)

private def cells (b : Bool) : Opens Bool := ⟨{x | x = b}, isOpen_discrete _⟩

private theorem cells_cover : (⊤ : Opens Bool) ≤ iSup cells := by
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, rfl⟩

private def globalSection : Aut₀.obj.obj (op (⊤ : Opens Bool)) :=
  (isoPoint twistIso).hom.app (op ⊤) PUnit.unit

private def localSections (b : Bool) : Aut₀.obj.obj (op (cells b)) :=
  Aut₀.obj.map (homOfLE (show cells b ≤ ⊤ from le_top)).op globalSection

private theorem localSections_compatible :
    TopCat.Presheaf.IsCompatible (X := TopCat.of Bool) (C := Type)
      Aut₀.obj cells localSections := by
  intro i j
  simp only [localSections, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Descent in the actual automorphism sheaf on a two-point open-cover site:
the two cell restrictions glue uniquely to the nonconstant global automorphism. -/
example : ∃! s : Aut₀.obj.obj (op (⊤ : Opens Bool)),
    (∀ b, Aut₀.obj.map (homOfLE (show cells b ≤ ⊤ from le_top)).op s = localSections b) :=
  TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of Bool)
    (show TopCat.Sheaf (Type) (TopCat.of Bool) from Aut₀) cells ⊤
    (fun _ ↦ homOfLE le_top) cells_cover localSections localSections_compatible

/-- The unique descent output is the section of the three-cycle/inverse
family, rather than the constant identity section. -/
example (s : Aut₀.obj.obj (op (⊤ : Opens Bool)))
    (hs : ∀ b, Aut₀.obj.map (homOfLE (show cells b ≤ ⊤ from le_top)).op s = localSections b) :
    s = globalSection := by
  obtain ⟨_, _, huniq⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of Bool)
    (show TopCat.Sheaf (Type) (TopCat.of Bool) from Aut₀) cells ⊤
    (fun _ ↦ homOfLE le_top) cells_cover localSections localSections_compatible
  exact (huniq _ hs).trans (huniq globalSection (fun _ ↦ rfl)).symm

end ConcreteSheaf

end SheafAutomorphismsTest
