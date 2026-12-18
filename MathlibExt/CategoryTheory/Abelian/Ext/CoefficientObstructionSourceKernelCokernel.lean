/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionSourceNaturality

/-!
# Actual source comparison on native coefficient kernels and cokernels

The earned source module transformation maps each original arrow square to its
actual native kernel and cokernel maps. All comparisons are natural for original
coefficient-arrow morphisms and satisfy their native inclusion/projection laws.
Neither injectivity nor surjectivity of the source comparison is a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
  (a : RetractArrow f g)

/-- **The actual source module comparison induces native coefficient kernel comparisons.**
For an original arrow `b:S→T`, the comparison is native `kernel.map` on the
earned source module square of `b`, from the `a.right` to the `a.left` source.

Source: actual source module naturality and the native kernel universal property.
-/
def sourceCoefficientKernelTransformation (m : ℕ) :
    coefficientKernelFunctor (A := A) a.right m ⟶
      coefficientKernelFunctor (A := A) a.left m where
  app b := kernel.map (coefficientMap a.right b.hom m) (coefficientMap a.left b.hom m)
    (sourceModuleMap a b.left m) (sourceModuleMap a b.right m)
    (sourceModuleMap_naturality a b.hom m)
  naturality {b c} d := by
    apply (cancel_mono (kernel.ι (coefficientMap a.left c.hom m))).1
    simpa only [coefficientKernelFunctor, kernel.map, kernel.lift_ι,
      kernel.lift_ι_assoc, Category.assoc] using
      congrArg (fun k => kernel.ι (coefficientMap a.right b.hom m) ≫ k)
        (sourceModuleMap_naturality a d.left m)

/-- **The actual source module comparison induces native coefficient cokernel comparisons.**
For an original arrow `b:S→T`, the comparison is native `cokernel.map` on its
earned source module square. No preservation of an original exact sequence is assumed.

Source: actual source module naturality and the native cokernel universal property.
-/
def sourceCoefficientCokernelTransformation (m : ℕ) :
    coefficientCokernelFunctor (A := A) a.right m ⟶
      coefficientCokernelFunctor (A := A) a.left m where
  app b := cokernel.map (coefficientMap a.right b.hom m) (coefficientMap a.left b.hom m)
    (sourceModuleMap a b.left m) (sourceModuleMap a b.right m)
    (sourceModuleMap_naturality a b.hom m)
  naturality {b c} d := by
    apply (cancel_epi (cokernel.π (coefficientMap a.right b.hom m))).1
    simpa only [coefficientCokernelFunctor, cokernel.map, cokernel.π_desc,
      cokernel.π_desc_assoc, Category.assoc] using
      congrArg (fun k => k ≫ cokernel.π (coefficientMap a.left c.hom m))
        (sourceModuleMap_naturality a d.right m)

/-- **The actual source kernel comparison retains the original inclusion square.**
For an original arrow `b`, \(\iota_{left}K(a)_b=Q(a)_{b.left}\iota_{right}\).

Source: the native kernel map on the earned source module square.
-/
theorem sourceCoefficientKernel_inclusion (m : ℕ)
    (b : Arrow (CoefficientObstructionDiagram C A)) :
    (sourceCoefficientKernelTransformation a m).app b ≫
        kernel.ι (coefficientMap a.left b.hom m) =
      kernel.ι (coefficientMap a.right b.hom m) ≫ sourceModuleMap a b.left m := by
  simp [sourceCoefficientKernelTransformation, kernel.map]

/-- **The actual source cokernel comparison retains the original projection square.**
For an original arrow `b`, \(C(a)_b\pi_{right}=\pi_{left}Q(a)_{b.right}\).

Source: the native cokernel map on the earned source module square.
-/
theorem sourceCoefficientCokernel_projection (m : ℕ)
    (b : Arrow (CoefficientObstructionDiagram C A)) :
    cokernel.π (coefficientMap a.right b.hom m) ≫
        (sourceCoefficientCokernelTransformation a m).app b =
      sourceModuleMap a b.right m ≫ cokernel.π (coefficientMap a.left b.hom m) := by
  simp [sourceCoefficientCokernelTransformation, cokernel.map]

/-- **Original End intertwiners commute with the actual source kernel comparison.**
For original `b` and `e:End b`,
\(K_{left}(e)K(a)_b=K(a)_bK_{right}(e)\), with native noncommutative End order.

Source: naturality of the actual source kernel transformation at the original End map.
-/
theorem sourceCoefficientKernel_End_square (m : ℕ)
    (b : Arrow (CoefficientObstructionDiagram C A)) (e : End b) :
    ((coefficientKernelFunctor a.right m).mapEndRingHom b e).asHom ≫
        (sourceCoefficientKernelTransformation a m).app b =
      (sourceCoefficientKernelTransformation a m).app b ≫
        ((coefficientKernelFunctor a.left m).mapEndRingHom b e).asHom :=
  (sourceCoefficientKernelTransformation a m).naturality e.asHom

/-- **Original End intertwiners commute with the actual source cokernel comparison.**
For original `b` and `e:End b`,
\(C_{left}(e)C(a)_b=C(a)_bC_{right}(e)\).

Source: naturality of the actual source cokernel transformation at the original End map.
-/
theorem sourceCoefficientCokernel_End_square (m : ℕ)
    (b : Arrow (CoefficientObstructionDiagram C A)) (e : End b) :
    ((coefficientCokernelFunctor a.right m).mapEndRingHom b e).asHom ≫
        (sourceCoefficientCokernelTransformation a m).app b =
      (sourceCoefficientCokernelTransformation a m).app b ≫
        ((coefficientCokernelFunctor a.left m).mapEndRingHom b e).asHom :=
  (sourceCoefficientCokernelTransformation a m).naturality e.asHom

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
