/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitProjectionKernelCoefficients

/-!
# Given coefficient diagrams on the original splitting-projection kernel

Let \(U:J\to(C\to D)\) be a given diagram of additive functors between
abelian categories. For a complex \(K\) with actual splitting \(s\), each
arrow of \(U\) gives its native coefficient complex map.

The original projection \(p_s\) produces a diagram with terms
\(U_j(\ker p_s)\). The mapped native projections produce a diagram with
terms \(\ker p_{U_j(s)}\). The constructed individual kernel comparisons
form a natural isomorphism between these two actual diagrams. Identity and
composition use the original arrows of \(U\); no limit of the diagram or
preservation of arbitrary kernels is assumed. Finite coefficient diagrams
are included without imposing a finite-index hypothesis on the general result.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uJ vJ w

namespace HomologicalComplex.Splitting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {J : Type uJ} [Category.{vJ} J] {I : Type w} {c : ComplexShape I}
  {K : HomologicalComplex C c}

/-- **The given coefficient diagram on the original native kernel.** For
abelian \(C,D\), category \(J\), shape-\(c\) complex \(K\), splitting
\(s\), and a given additive-functor diagram \(U\), use the terms
\(U_j(\ker p_s)\) and the native maps induced by the original \(U(f)\).

Source: derived here. -/
def projectionKernelOriginalCoefficientDiagram (s : Splitting K) (U : J ⥤ C ⥤ D)
    [∀ j, (U.obj j).Additive] : J ⥤ HomologicalComplex D c where
  obj j := ((U.obj j).mapHomologicalComplex c).obj (kernel s.homologyProjection)
  map f := (NatTrans.mapHomologicalComplex (U.map f) c).app (kernel s.homologyProjection)
  map_id j := by
    rw [U.map_id, NatTrans.mapHomologicalComplex_id]
    rfl
  map_comp f g := by
    rw [U.map_comp, NatTrans.mapHomologicalComplex_comp]
    rfl

/-- **The given coefficient diagram on the actual mapped native kernels.**
For the same abelian categories, shape \(c\), \(K,s\), and additive-functor
diagram \(U\), use terms \(\ker p_{U_j(s)}\). Each original \(U(f)\)
induces the native kernel map of its projection/homology square.

Source: derived here. -/
def projectionKernelMappedCoefficientDiagram (s : Splitting K) (U : J ⥤ C ⥤ D)
    [∀ j, (U.obj j).Additive] : J ⥤ HomologicalComplex D c where
  obj j := kernel (s.map (U.obj j)).homologyProjection
  map {j k} f :=
    kernel.map (s.map (U.obj j)).homologyProjection (s.map (U.obj k)).homologyProjection
      ((NatTrans.mapHomologicalComplex (U.map f) c).app K)
      (homologyZeroComplexMap ((NatTrans.mapHomologicalComplex (U.map f) c).app K))
      (nativeHomologyProjection_coefficient_naturality s (U.obj j) (U.obj k) (U.map f))
  map_id j := by
    apply (cancel_mono (kernel.ι (s.map (U.obj j)).homologyProjection)).mp
    rw [kernel.lift_ι, U.map_id, NatTrans.mapHomologicalComplex_id]
    change kernel.ι (s.map (U.obj j)).homologyProjection ≫ 𝟙 _ =
      𝟙 _ ≫ kernel.ι (s.map (U.obj j)).homologyProjection
    rw [Category.comp_id, Category.id_comp]
  map_comp {j k l} f g := by
    have h : (NatTrans.mapHomologicalComplex (U.map (f ≫ g)) c).app K =
        (NatTrans.mapHomologicalComplex (U.map f) c).app K ≫
          (NatTrans.mapHomologicalComplex (U.map g) c).app K := by
      rw [U.map_comp, NatTrans.mapHomologicalComplex_comp]
      rfl
    apply (cancel_mono (kernel.ι (s.map (U.obj l)).homologyProjection)).mp
    rw [kernel.lift_ι, Category.assoc, kernel.lift_ι, ← Category.assoc,
      kernel.lift_ι, Category.assoc, h]

/-- **The actual projection-kernel comparisons form a natural coefficient iso.**
For abelian \(C,D\), category \(J\), arbitrary-shape \(K\), splitting
\(s\), and any additive-functor diagram \(U\), the original constructed
\(\theta_{U_j,s}\) give a natural isomorphism from \(U_j(\ker p_s)\)
to \(\ker p_{U_j(s)}\). No comparison isomorphism is an input.

Source: derived here. -/
def projectionKernelCoefficientDiagramIso (s : Splitting K) (U : J ⥤ C ⥤ D)
    [∀ j, (U.obj j).Additive] :
    s.projectionKernelOriginalCoefficientDiagram U ≅ s.projectionKernelMappedCoefficientDiagram U :=
  NatIso.ofComponents (fun j => s.nativeProjectionKernelCoefficientIso (U.obj j)) (by
    intro j k f
    exact (nativeProjectionKernelCoefficientIso_coefficient_naturality
      s (U.obj j) (U.obj k) (U.map f)).symm)

/-- **The coefficient diagram iso preserves each original native inclusion.**
Under the same given-diagram hypotheses, its forward component at \(j\)
satisfies \(\iota_{p_{U_j(s)}}\theta_j=U_j(\iota_{p_s})\). This retains
the actual native kernel arrow of the original complex.

Source: derived here. -/
@[reassoc]
theorem projectionKernelCoefficientDiagramIso_hom_ι (s : Splitting K) (U : J ⥤ C ⥤ D)
    [∀ j, (U.obj j).Additive] (j : J) :
    (s.projectionKernelCoefficientDiagramIso U).hom.app j ≫
        kernel.ι (s.map (U.obj j)).homologyProjection =
      ((U.obj j).mapHomologicalComplex c).map (kernel.ι s.homologyProjection) :=
  nativeProjectionKernelCoefficientIso_ι s (U.obj j)

/-- **The inverse coefficient diagram iso preserves each original inclusion.**
For the given \(K,s,U\) between abelian categories and every \(j\), the
inverse component satisfies
\(U_j(\iota_{p_s})\theta_j^{-1}=\iota_{p_{U_j(s)}}\).

Source: derived here. -/
@[reassoc]
theorem projectionKernelCoefficientDiagramIso_inv_ι (s : Splitting K) (U : J ⥤ C ⥤ D)
    [∀ j, (U.obj j).Additive] (j : J) :
    (s.projectionKernelCoefficientDiagramIso U).inv.app j ≫
        ((U.obj j).mapHomologicalComplex c).map (kernel.ι s.homologyProjection) =
      kernel.ι (s.map (U.obj j)).homologyProjection :=
  nativeProjectionKernelCoefficientIso_inv_ι s (U.obj j)

end HomologicalComplex.Splitting
