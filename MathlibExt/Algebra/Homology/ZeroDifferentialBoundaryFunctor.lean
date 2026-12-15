/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KernelBoundaryRows
public import MathlibExt.Algebra.Homology.ZeroDifferential
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Native readers on the full category of zero-differential complexes

The objects remain the given homological complexes and morphisms remain
their actual complex maps. Restricting the native cycles, homology and
boundary functors to this full subcategory gives natural cycles/degree and
homology/degree comparisons, and an actually zero boundary functor.

The homology comparison is the existing arbitrary-shape
`zeroDifferentialHomologyIso`; this file adds its functor-level form.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.ZeroDifferential

variable (C : Type u) [Category.{v} C] [Abelian C]
  {I : Type w} (c : ComplexShape I)

/-- **Cycles on zero-differential complexes.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes of
shape $c$ whose differentials are zero. The restriction of the native cycles functor sends $K$
to $Z_i(K)$ and a complex map to its induced cycle map.

Source: derived here. -/
def cyclesFunctor (i : I) : Complexes C c ⥤ C :=
  (objects C c).ι ⋙ HomologicalComplex.cyclesFunctor C c i

/-- **Homology in one degree.** Let $\mathcal C$ be an abelian category, let $c$ be a complex shape
on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes of shape $c$ whose
differentials are zero. Evaluating the existing graded homology functor at $i$ gives the functor
$K\mapsto H_i(K)$.

Source: derived here. -/
abbrev homologyDegreeFunctor (i : I) : Complexes C c ⥤ C :=
  HomologicalComplex.ZeroDifferential.homologyFunctor C c ⋙ GradedObject.eval i

/-- **Boundaries on zero-differential complexes.** Let $\mathcal C$ be an abelian category, let $c$
be a complex shape on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes
of shape $c$ whose differentials are zero. Restricting the existing boundary functor gives
$K\mapsto B_i(K)=\ker(Z_i(K)\to H_i(K))$.

Source: derived here. -/
def boundaryFunctor (i : I) : Complexes C c ⥤ C :=
  (objects C c).ι ⋙ HomologicalComplex.boundariesFunctor C c i

/-- **Original degree objects.** Let $\mathcal C$ be an abelian category, let $c$ be a complex shape
on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes of shape $c$ whose
differentials are zero. Evaluating the existing graded degree functor at $i$ gives the functor
$K\mapsto K_i$, acting on a map $f$ by $f_i$.

Source: derived here. -/
abbrev degreeFunctor (i : I) : Complexes C c ⥤ C :=
  HomologicalComplex.ZeroDifferential.degrees C c ⋙ GradedObject.eval i

/-- **Original homology object in one degree.** Let $\mathcal C$ be an abelian category, let $c$ be
a complex shape on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes of
shape $c$ whose differentials are zero. The degree-evaluated homology functor has value $H_i(K)$
at the given object $K$.

Source: derived here. -/
@[simp]
theorem homologyDegreeFunctor_obj (i : I) (K : Complexes C c) :
    (homologyDegreeFunctor C c i).obj K = K.obj.homology i := rfl

/-- **Original homology map in one degree.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes of
shape $c$ whose differentials are zero. The degree-evaluated homology functor sends a given
complex map $f:K\to L$ to its native homology map $H_i(f)$.

Source: derived here. -/
@[simp]
theorem homologyDegreeFunctor_map (i : I) {K L : Complexes C c} (f : K ⟶ L) :
    (homologyDegreeFunctor C c i).map f = HomologicalComplex.homologyMap f.hom i := rfl

/-- **Original degree object of the degree functor.** Let $\mathcal C$ be an abelian category, let
$c$ be a complex shape on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of
complexes of shape $c$ whose differentials are zero. The degree functor has value $K_i$ at the
given object $K$.

Source: derived here. -/
@[simp]
theorem degreeFunctor_obj (i : I) (K : Complexes C c) :
    (degreeFunctor C c i).obj K = K.obj.X i := rfl

/-- **Original degree component of the degree functor.** Let $\mathcal C$ be an abelian category,
let $c$ be a complex shape on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of
complexes of shape $c$ whose differentials are zero. The degree functor sends a given complex
map $f:K\to L$ to its actual component $f_i:K_i\to L_i$.

Source: derived here. -/
@[simp]
theorem degreeFunctor_map (i : I) {K L : Complexes C c} (f : K ⟶ L) :
    (degreeFunctor C c i).map f = f.hom.f i := rfl

/-- **Cycle-to-degree natural isomorphism.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes of
shape $c$ whose differentials are zero. The actual cycle inclusions give a natural isomorphism
$Z_i(K)\cong K_i$.

Source: derived here. -/
def cyclesIso (i : I) : cyclesFunctor C c i ≅ degreeFunctor C c i :=
  NatIso.ofComponents
    (fun K => K.obj.iCyclesIso i (c.next i) rfl (K.property i (c.next i)))
    (by
      intro K L f
      change HomologicalComplex.cyclesMap f.hom i ≫ L.obj.iCycles i =
        K.obj.iCycles i ≫ f.hom.f i
      exact HomologicalComplex.cyclesMap_i f.hom i)

/-- **Homology-to-degree natural isomorphism.** Let $\mathcal C$ be an abelian category, let $c$ be
a complex shape on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes of
shape $c$ whose differentials are zero. The existing graded homology comparison, evaluated at
$i$, gives a natural isomorphism $H_i(K)\cong K_i$.

Source: derived here. -/
def homologyDegreeIso (i : I) : homologyDegreeFunctor C c i ≅ degreeFunctor C c i :=
  Functor.isoWhiskerRight (HomologicalComplex.ZeroDifferential.homologyNatIso C c)
    (GradedObject.eval i)

/-- **Original zero-differential homology reader.** Let $\mathcal C$ be an abelian category, let $c$
be a complex shape on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes
of shape $c$ whose differentials are zero. At $K$, the natural comparison is the existing
canonical zero-differential homology isomorphism $H_i(K)\cong K_i$.

Source: derived here. -/
@[simp]
theorem homologyDegreeIso_app (i : I) (K : Complexes C c) :
    (homologyDegreeIso C c i).app K =
      K.obj.zeroDifferentialHomologyIso i K.property := rfl

@[simp]
theorem cyclesIso_hom_app (i : I) (K : Complexes C c) :
    (cyclesIso C c i).hom.app K = K.obj.iCycles i := rfl

@[reassoc]
theorem homologyIso_class (i : I) (K : Complexes C c) :
    HomologicalComplex.zeroDifferentialClassMap K.obj i K.property ≫
        (homologyDegreeIso C c i).hom.app K = 𝟙 (K.obj.X i) :=
  HomologicalComplex.zeroDifferentialClassMap_homologyIso K.obj i K.property

/-- **Classes as the inverse homology reader.** Let $\mathcal C$ be an abelian category, let $c$ be
a complex shape on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes of
shape $c$ whose differentials are zero. The inverse of the degree-$i$ comparison is the actual
class map $\operatorname{cl}_{K,i}:K_i\to H_i(K)$ obtained by lifting the identity to cycles and
projecting to homology.

Source: derived here. -/
@[simp]
theorem homologyDegreeIso_inv_app (i : I) (K : Complexes C c) :
    (homologyDegreeIso C c i).inv.app K =
      HomologicalComplex.zeroDifferentialClassMap K.obj i K.property := by
  apply (cancel_mono ((homologyDegreeIso C c i).hom.app K)).1
  exact (((homologyDegreeIso C c i).app K).inv_hom_id).trans
    (homologyIso_class C c i K).symm

/-- **Naturality of the actual class map.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes of
shape $c$ whose differentials are zero. For $f:K\to L$, the maps satisfy
$H_i(f)\circ\operatorname{cl}_{K,i}=\operatorname{cl}_{L,i}\circ f_i$.

Source: derived here. -/
@[reassoc]
theorem classMap_naturality (i : I) {K L : Complexes C c} (f : K ⟶ L) :
    HomologicalComplex.zeroDifferentialClassMap K.obj i K.property ≫
        HomologicalComplex.homologyMap f.hom i =
      f.hom.f i ≫ HomologicalComplex.zeroDifferentialClassMap L.obj i L.property := by
  rw [← homologyDegreeIso_inv_app C c i K, ← homologyDegreeIso_inv_app C c i L]
  exact ((homologyDegreeIso C c i).inv.naturality f).symm

/-- **Zero boundary object.** Let $\mathcal C$ be an abelian category, let $c$ be a complex shape on
$I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes of shape $c$ whose
differentials are zero. For every $K$ and degree $i$, the canonical boundary object
$B_i(K)=\ker(Z_i(K)\to H_i(K))$ is zero.

Source: derived here. -/
theorem boundaryObject_isZero (i : I) (K : Complexes C c) :
    IsZero ((boundaryFunctor C c i).obj K) := by
  letI : IsIso (K.obj.homologyπ i) :=
    K.obj.isIso_homologyπ (c.prev i) i rfl (K.property (c.prev i) i)
  change IsZero (kernel (K.obj.homologyπ i))
  rw [IsZero.iff_id_eq_zero]
  apply kernel.hom_ext
  rw [Category.id_comp, CategoryTheory.Limits.zero_comp]
  apply (cancel_mono (K.obj.homologyπ i)).1
  rw [kernel.condition, CategoryTheory.Limits.zero_comp]

/-- **Zero boundary functor.** Let $\mathcal C$ be an abelian category, let $c$ be a complex shape
on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes of shape $c$ whose
differentials are zero. The functor $K\mapsto B_i(K)$ is a zero object in the functor category
$\mathcal Z_c(\mathcal C)\to\mathcal C$.

Source: derived here. -/
theorem boundaryFunctor_isZero (i : I) : IsZero (boundaryFunctor C c i) :=
  Functor.isZero _ (fun K => boundaryObject_isZero C c i K)

end HomologicalComplex.ZeroDifferential
