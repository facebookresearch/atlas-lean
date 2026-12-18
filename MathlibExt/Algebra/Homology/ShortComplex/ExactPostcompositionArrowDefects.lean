/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ArrowDefectCoefficientNaturality

/-!
# Exact postcomposition and iterated reflection of original defects

Let \(F:C\to D\) be additive and \(E:D\to B\) additive and exact between
abelian categories. Native homology preservation identifies the original
kernel and cokernel defects for \(E\circ F\) with \(E\) of those for \(F\).
The first coefficient functor \(F\) remains arbitrary additive.

These comparisons commute with the original source arrow squares. If \(E\)
is faithful, vanishing of either original defect is reflected. Two actual
exact faithful postcompositions retain the same reflection law.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD uB vB uT vT

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {B : Type uB} [Category.{vB} B] [Abelian B]
  {T : Type uT} [Category.{vT} T] [Abelian T]
  (F : C ⥤ D) [F.Additive]
  (E : D ⥤ B) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]

/-- **Exact target postcomposition transports the original kernel defect.**
For original \(f:X\to Y\), native homology preservation gives
\(\mathcal D_K(EF,f)\cong E(\mathcal D_K(F,f))\), where both defects use the
same original kernel sequence before their indicated additive coefficients.

Let \(C,D,B\) be abelian with independent universes, \(F:C\to D\) additive, and \(E:D\to B\)
additive and finite-limit/finite-colimit preserving. The original input \(f:X\to Y\) and all
source squares are unchanged.

Source: derived here.
-/
def kernelSequenceDefectExactPostIso (f : Arrow C) :
    (kernelSequenceDefectFunctor (F ⋙ E)).obj f ≅
      E.obj ((kernelSequenceDefectFunctor F).obj f) :=
  ((kernelSequence f.hom).map F).mapHomologyIso E

/-- **Exact target postcomposition transports the original cokernel defect.**
The same native preservation gives \(\mathcal D_C(EF,f)\cong E(\mathcal D_C(F,f))\),
using the original cokernel sequence and the actual exact target functor \(E\).

Let \(C,D,B\) be abelian with independent universes, \(F:C\to D\) additive, and \(E:D\to B\)
additive and finite-limit/finite-colimit preserving. The original input \(f:X\to Y\) and all
source squares are unchanged.

Source: derived here.
-/
def cokernelSequenceDefectExactPostIso (f : Arrow C) :
    (cokernelSequenceDefectFunctor (F ⋙ E)).obj f ≅
      E.obj ((cokernelSequenceDefectFunctor F).obj f) :=
  ((cokernelSequence f.hom).map F).mapHomologyIso E

/-- **The exact kernel-defect target comparison is natural in every original source square.**
For \(\alpha:f\to g\), its exact equality is
\(\mathcal D_K(EF,\alpha);\eta_g=\eta_f;E(\mathcal D_K(F,\alpha))\),
with the literal original arrow-sequence maps retained on each side.

Let \(C,D,B\) be abelian with independent universes, \(F:C\to D\) additive, and \(E:D\to B\)
additive and finite-limit/finite-colimit preserving. The original input \(f:X\to Y\) and all
source squares are unchanged.

Source: derived here.
-/
theorem kernelSequenceDefectExactPostIso_naturality {f g : Arrow C} (α : f ⟶ g) :
    (kernelSequenceDefectFunctor (F ⋙ E)).map α ≫
        (kernelSequenceDefectExactPostIso F E g).hom =
      (kernelSequenceDefectExactPostIso F E f).hom ≫
        E.map ((kernelSequenceDefectFunctor F).map α) :=
  mapHomologyIso_hom_naturality (F.mapShortComplex.map (kernelSequenceMap α)) E

/-- **The exact cokernel-defect target comparison is natural in every original source square.**
For \(\alpha:f\to g\), retain the original cokernel-sequence maps. Native
homology naturality gives the same target comparison square after exact \(E\).

Let \(C,D,B\) be abelian with independent universes, \(F:C\to D\) additive, and \(E:D\to B\)
additive and finite-limit/finite-colimit preserving. The original input \(f:X\to Y\) and all
source squares are unchanged.

Source: derived here.
-/
theorem cokernelSequenceDefectExactPostIso_naturality {f g : Arrow C} (α : f ⟶ g) :
    (cokernelSequenceDefectFunctor (F ⋙ E)).map α ≫
        (cokernelSequenceDefectExactPostIso F E g).hom =
      (cokernelSequenceDefectExactPostIso F E f).hom ≫
        E.map ((cokernelSequenceDefectFunctor F).map α) :=
  mapHomologyIso_hom_naturality (F.mapShortComplex.map (cokernelSequenceMap α)) E

/-- **Exact faithful target postcomposition reflects vanishing of the original kernel defect.**
For the same original \(f\), faithfulness of \(E\) reflects the identity-zero
criterion on the transported defect object. Thus
\(\mathcal D_K(EF,f)=0\) exactly when \(\mathcal D_K(F,f)=0\).

Let \(C,D,B\) be abelian with independent universes, \(F:C\to D\) additive, and \(E:D\to B\)
additive and finite-limit/finite-colimit preserving. The original input \(f:X\to Y\) and all
source squares are unchanged. The target coefficient \(E\) is faithful for this reflection
law.

Source: derived here.
-/
theorem kernelSequenceDefectExactPost_isZero_iff [E.Faithful] (f : Arrow C) :
    IsZero ((kernelSequenceDefectFunctor (F ⋙ E)).obj f) ↔
      IsZero ((kernelSequenceDefectFunctor F).obj f) := by
  constructor
  · intro h
    have hE : IsZero (E.obj ((kernelSequenceDefectFunctor F).obj f)) :=
      h.of_iso (kernelSequenceDefectExactPostIso F E f).symm
    rw [IsZero.iff_id_eq_zero] at hE ⊢
    apply E.map_injective
    simpa only [E.map_id, E.map_zero] using hE
  · intro h
    have hE : IsZero (E.obj ((kernelSequenceDefectFunctor F).obj f)) := by
      rw [IsZero.iff_id_eq_zero] at h ⊢
      simpa only [E.map_id, E.map_zero] using congrArg E.map h
    exact hE.of_iso (kernelSequenceDefectExactPostIso F E f)

/-- **Exact faithful target postcomposition reflects vanishing of the original cokernel defect.**
Its native transported homology object has identity zero exactly when the
original defect does, by faithfulness and the exact original target chart.

Let \(C,D,B\) be abelian with independent universes, \(F:C\to D\) additive, and \(E:D\to B\)
additive and finite-limit/finite-colimit preserving. The original input \(f:X\to Y\) and all
source squares are unchanged. The target coefficient \(E\) is faithful for this reflection
law.

Source: derived here.
-/
theorem cokernelSequenceDefectExactPost_isZero_iff [E.Faithful] (f : Arrow C) :
    IsZero ((cokernelSequenceDefectFunctor (F ⋙ E)).obj f) ↔
      IsZero ((cokernelSequenceDefectFunctor F).obj f) := by
  constructor
  · intro h
    have hE : IsZero (E.obj ((cokernelSequenceDefectFunctor F).obj f)) :=
      h.of_iso (cokernelSequenceDefectExactPostIso F E f).symm
    rw [IsZero.iff_id_eq_zero] at hE ⊢
    apply E.map_injective
    simpa only [E.map_id, E.map_zero] using hE
  · intro h
    have hE : IsZero (E.obj ((cokernelSequenceDefectFunctor F).obj f)) := by
      rw [IsZero.iff_id_eq_zero] at h ⊢
      simpa only [E.map_id, E.map_zero] using congrArg E.map h
    exact hE.of_iso (cokernelSequenceDefectExactPostIso F E f)

variable (G : B ⥤ T) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Two actual exact target steps give the original iterated kernel-defect comparison.**
For original \(f\), first use the native \(G\)-homology comparison on its
\(EF\)-mapped kernel sequence, then map the native \(E\)-comparison by \(G\).
The resulting isomorphism has target \(G(E(\mathcal D_K(F,f)))\).

Let \(C,D,B\) be abelian with independent universes, \(F:C\to D\) additive, and \(E:D\to B\)
additive and finite-limit/finite-colimit preserving. The original input \(f:X\to Y\) and all
source squares are unchanged. The additional \(G:B\to T\) is additive and exact, with \(T\)
abelian; in the reflection statement it is also faithful.

Source: derived here.
-/
def kernelSequenceDefectIteratedPostIso (f : Arrow C) :
    (kernelSequenceDefectFunctor ((F ⋙ E) ⋙ G)).obj f ≅
      G.obj (E.obj ((kernelSequenceDefectFunctor F).obj f)) :=
  kernelSequenceDefectExactPostIso (F ⋙ E) G f ≪≫
    G.mapIso (kernelSequenceDefectExactPostIso F E f)

/-- **Two actual exact faithful target steps reflect the same original kernel defect.**
For faithful \(E,G\), the original raw coefficient \(F\) is still only additive.
Applying the two genuine one-step reflection laws gives the original vanishing
criterion without changing \(f\) or its original kernel sequence.

Let \(C,D,B\) be abelian with independent universes, \(F:C\to D\) additive, and \(E:D\to B\)
additive and finite-limit/finite-colimit preserving. The original input \(f:X\to Y\) and all
source squares are unchanged. The target coefficient \(E\) is faithful for this reflection
law. The additional \(G:B\to T\) is additive and exact, with \(T\) abelian; in the reflection
statement it is also faithful.

Source: derived here.
-/
theorem kernelSequenceDefect_iterated_isZero_iff [E.Faithful] [G.Faithful] (f : Arrow C) :
    IsZero ((kernelSequenceDefectFunctor ((F ⋙ E) ⋙ G)).obj f) ↔
      IsZero ((kernelSequenceDefectFunctor F).obj f) := by
  rw [kernelSequenceDefectExactPost_isZero_iff (F ⋙ E) G,
    kernelSequenceDefectExactPost_isZero_iff F E]

end CategoryTheory.ShortComplex
