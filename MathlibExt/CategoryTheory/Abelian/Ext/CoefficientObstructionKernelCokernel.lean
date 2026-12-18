/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionSemilinear
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Preadditive.Comma

/-!
# Native kernels and cokernels of original coefficient obstruction maps

Every original equivariant diagram arrow has its actual module-valued quotient
map. Commuting squares of those original arrows give native kernel and cokernel
maps in `ModuleCat A`. Their identities, composition, inclusions and projections
are proved by the native universal properties, with no assumption that the
obstruction functor preserves an exact sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)

/-- **Original commuting coefficient arrows induce native module kernel maps.**
For an actual arrow `a:S→T`, its object is \(\ker Q_r^m(a)\). For an original
commuting square `f:a→b`, the map is native `kernel.map` on its two quotient maps.

Source: the actual quotient-module functor and native kernel universal property.
-/
def coefficientKernelFunctor (m : ℕ) :
    Arrow (CoefficientObstructionDiagram C A) ⥤ ModuleCat.{w} A where
  obj a := kernel (coefficientMap r a.hom m)
  map {a b} f := kernel.map (coefficientMap r a.hom m) (coefficientMap r b.hom m)
    (coefficientMap r f.left m) (coefficientMap r f.right m) (by
      change (coefficientFunctor r m).map a.hom ≫ (coefficientFunctor r m).map f.right =
        (coefficientFunctor r m).map f.left ≫ (coefficientFunctor r m).map b.hom
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact (coefficientFunctor r m).congr_map f.w.symm)
  map_id a := by
    apply (cancel_mono (kernel.ι (coefficientMap r a.hom m))).1
    simpa only [kernel.map, kernel.lift_ι, Category.id_comp, Category.comp_id] using
      congrArg (fun k => kernel.ι (coefficientMap r a.hom m) ≫ k)
        ((coefficientFunctor r m).map_id a.left)
  map_comp {a b c} f g := by
    apply (cancel_mono (kernel.ι (coefficientMap r c.hom m))).1
    simpa only [kernel.map, kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc] using
      congrArg (fun k => kernel.ι (coefficientMap r a.hom m) ≫ k)
        ((coefficientFunctor r m).map_comp f.left g.left)

/-- **Original commuting coefficient arrows induce native module cokernel maps.**
For an actual arrow `a:S→T`, its object is \(\operatorname{coker}Q_r^m(a)\).
An original square maps it by the native cokernel construction, rather than by
an assumed preservation of a quotient or a desired exactness assertion.

Source: the actual quotient-module functor and native cokernel universal property.
-/
def coefficientCokernelFunctor (m : ℕ) :
    Arrow (CoefficientObstructionDiagram C A) ⥤ ModuleCat.{w} A where
  obj a := cokernel (coefficientMap r a.hom m)
  map {a b} f := cokernel.map (coefficientMap r a.hom m) (coefficientMap r b.hom m)
    (coefficientMap r f.left m) (coefficientMap r f.right m) (by
      change (coefficientFunctor r m).map a.hom ≫ (coefficientFunctor r m).map f.right =
        (coefficientFunctor r m).map f.left ≫ (coefficientFunctor r m).map b.hom
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact (coefficientFunctor r m).congr_map f.w.symm)
  map_id a := by
    apply (cancel_epi (cokernel.π (coefficientMap r a.hom m))).1
    simpa only [cokernel.map, cokernel.π_desc, Category.id_comp, Category.comp_id] using
      congrArg (fun k => k ≫ cokernel.π (coefficientMap r a.hom m))
        ((coefficientFunctor r m).map_id a.right)
  map_comp {a b c} f g := by
    apply (cancel_epi (cokernel.π (coefficientMap r a.hom m))).1
    simpa only [cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc] using
      congrArg (fun k => k ≫ cokernel.π (coefficientMap r c.hom m))
        ((coefficientFunctor r m).map_comp f.right g.right)

/-- **Native coefficient kernel maps preserve sums of original commuting squares.**
For original squares `f,g:a→b`, \(K(f+g)=K(f)+K(g)\), proved after the native
kernel inclusion using the actual quotient functor's additive map equation.

Source: native kernel uniqueness and original-map additivity.
-/
instance (m : ℕ) : (coefficientKernelFunctor (A := A) r m).Additive where
  map_add {a b} {f g} := by
    apply (cancel_mono (kernel.ι (coefficientMap r b.hom m))).1
    simpa only [coefficientKernelFunctor, kernel.map, kernel.lift_ι,
      Preadditive.add_comp, Preadditive.comp_add, Arrow.Hom.add_left] using
      congrArg (fun k => kernel.ι (coefficientMap r a.hom m) ≫ k)
        ((coefficientFunctor r m).map_add (f := f.left) (g := g.left))

/-- **Native coefficient cokernel maps preserve sums of original commuting squares.**
For original squares `f,g:a→b`, \(C(f+g)=C(f)+C(g)\), proved after the native
cokernel projection using the actual quotient functor's additive map equation.

Source: native cokernel uniqueness and original-map additivity.
-/
instance (m : ℕ) : (coefficientCokernelFunctor (A := A) r m).Additive where
  map_add {a b} {f g} := by
    apply (cancel_epi (cokernel.π (coefficientMap r a.hom m))).1
    simpa only [coefficientCokernelFunctor, cokernel.map, cokernel.π_desc,
      Preadditive.add_comp, Preadditive.comp_add, Arrow.Hom.add_right] using
      congrArg (fun k => k ≫ cokernel.π (coefficientMap r b.hom m))
        ((coefficientFunctor r m).map_add (f := f.right) (g := g.right))

/-- **Native kernel maps commute with the original coefficient-module inclusion.**
For an original square `f:a→b`,
\(\iota_b K(f)=Q(f.left)\iota_a\).

Source: the actual native kernel lift equation.
-/
theorem coefficientKernelFunctor_inclusion (m : ℕ)
    {a b : Arrow (CoefficientObstructionDiagram C A)} (f : a ⟶ b) :
    (coefficientKernelFunctor r m).map f ≫ kernel.ι (coefficientMap r b.hom m) =
      kernel.ι (coefficientMap r a.hom m) ≫ coefficientMap r f.left m := by
  simp [coefficientKernelFunctor, kernel.map]

/-- **Native cokernel maps commute with the original coefficient-module projection.**
For an original square `f:a→b`,
\(C(f)\pi_a=\pi_bQ(f.right)\).

Source: the actual native cokernel descent equation.
-/
theorem coefficientCokernelFunctor_projection (m : ℕ)
    {a b : Arrow (CoefficientObstructionDiagram C A)} (f : a ⟶ b) :
    cokernel.π (coefficientMap r a.hom m) ≫ (coefficientCokernelFunctor r m).map f =
      coefficientMap r f.right m ≫ cokernel.π (coefficientMap r b.hom m) := by
  simp [coefficientCokernelFunctor, cokernel.map]

/-- **The actual kernel inclusions form a natural module-valued transformation.**
For fixed `r,m`, \(K_r^m\Rightarrow Q_r^m\circ\mathrm{dom}\) has component
the native inclusion into the original quotient module.

Source: the original-square kernel inclusion law.
-/
def coefficientKernelInclusion (m : ℕ) :
    coefficientKernelFunctor r m ⟶ Arrow.leftFunc ⋙ coefficientFunctor r m where
  app a := kernel.ι (coefficientMap r a.hom m)
  naturality f := coefficientKernelFunctor_inclusion r m f

/-- **The actual cokernel projections form a natural module-valued transformation.**
For fixed `r,m`, \(Q_r^m\circ\mathrm{cod}\Rightarrow C_r^m\) has component
the native projection of the original quotient module.

Source: the original-square cokernel projection law.
-/
def coefficientCokernelProjection (m : ℕ) :
    Arrow.rightFunc ⋙ coefficientFunctor r m ⟶ coefficientCokernelFunctor r m where
  app a := cokernel.π (coefficientMap r a.hom m)
  naturality f := (coefficientCokernelFunctor_projection r m f).symm

/-- **The original quotient arrow kills its native kernel inclusion naturally.**
The componentwise equation is \(Q(a)\iota_a=0\), for every actual arrow `a`.

Source: the native kernel condition on each actual quotient-module map.
-/
theorem coefficientKernelInclusion_arrow_zero (m : ℕ) :
    coefficientKernelInclusion r m ≫
      Functor.whiskerRight Arrow.leftToRight (coefficientFunctor r m) = 0 := by
  apply NatTrans.ext
  funext a
  exact kernel.condition (coefficientMap r a.hom m)

/-- **The native cokernel projection kills the original quotient arrow naturally.**
The componentwise equation is \(\pi_aQ(a)=0\), for every actual arrow `a`.

Source: the native cokernel condition on each actual quotient-module map.
-/
theorem coefficientArrow_cokernelProjection_zero (m : ℕ) :
    Functor.whiskerRight Arrow.leftToRight (coefficientFunctor r m) ≫
      coefficientCokernelProjection r m = 0 := by
  apply NatTrans.ext
  funext a
  exact cokernel.condition (coefficientMap r a.hom m)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
