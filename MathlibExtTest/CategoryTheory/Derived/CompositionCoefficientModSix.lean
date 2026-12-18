/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.CompositionCoefficientNaturality
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# A native derived-composition reader over the six-element ring

Use the category of modules over $R=\mathbb Z/6$, identity localization and identity units.
The native derived-composition morphism is computed from its original unit equation.
The native derived coefficient maps for multiplication by $2$ and $3$ have nonzero values
on the regular module at $1$. Their composite has value zero, and multiplication by $2$
kills the nonzero value $3$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory
open CategoryTheory.Functor

namespace MathlibExtTest.DerivedCompositionCoefficientModSix

/-- **The six-element module category.** Let $C$ be the category of modules over
$R=\mathbb Z/6$.

Source: derived here. -/
abbrev C := ModuleCat.{0} (ZMod 6)

/-- **Identity localization functor.** The functor $I:C\to C$ fixes every module and map.

Source: derived here. -/
abbrev I : C ⥤ C := 𝟭 C

/-- **The inverted class.** The class $W$ consists of all isomorphisms in $C$.

Source: derived here. -/
abbrev W : MorphismProperty C := MorphismProperty.isomorphisms C

/-- **The original identity unit.** The transformation $a:I\circ I\to I\circ I$ is
the identity at every module.

Source: derived here. -/
def unit : I ⋙ I ⟶ I ⋙ I := 𝟙 _

/-- **The actual derived-unit property.** The identity unit $a$ makes $I$ a right derived
functor of $I\circ I$ along identity localization; this follows from the native
Kan-extension result for an equivalence and an invertible unit.

Source: derived here. -/
instance identityUnit_isRightDerived :
    I.IsRightDerivedFunctor (F := I ⋙ I) (L := I) unit W := by
  refine ⟨?_⟩
  dsimp only [unit]
  infer_instance

/-- **The native composition morphism.** For the identity units, let
$\kappa:I\to I\circ I$ be the native derived-composition map, using the ordinary unitor
$I\circ I\cong I$.

Source: derived here. -/
def comparison : I ⟶ I ⋙ I :=
  Functor.natTransOfIsRightDerivedFunctorComp
    (Functor.leftUnitor I) I I I W unit unit unit

/-- **The original unit computes the comparison.** For every module $V\in C$,
$\kappa_V=1_V$.

Source: derived here. -/
theorem comparison_component (V : C) : comparison.app V = 𝟙 V := by
  have h := Functor.comp_natTransOfIsRightDerivedFunctorComp_app
    (Functor.leftUnitor I) I I I W unit unit unit V
  change 𝟙 V ≫ comparison.app V = 𝟙 V ≫ 𝟙 V ≫ 𝟙 V at h
  simpa only [Category.id_comp, Category.comp_id] using h

/-- **Native scalar coefficient map.** For $n\in\mathbb N$, let $r_n:I\to I$ be the
native right derived coefficient map induced by multiplication by $n$ on the original
identity functor.

Source: derived here. -/
def derivedScalar (n : ℕ) : I ⟶ I :=
  Functor.rightDerivedNatTrans I I unit unit W (whiskerRight (n • 𝟙 I) I)

/-- **The scalar coefficient component.** The original unit equation gives
$(r_n)_V=n1_V$ for every module $V$.

Source: derived here. -/
theorem derivedScalar_component (n : ℕ) (V : C) :
    (derivedScalar n).app V = n • 𝟙 V := by
  have h := Functor.rightDerivedNatTrans_app I I unit unit W
    (whiskerRight (n • 𝟙 I) I) V
  change 𝟙 V ≫ (derivedScalar n).app V = (n • 𝟙 I).app V ≫ 𝟙 V at h
  simpa only [NatTrans.app_nsmul, Category.id_comp, Category.comp_id] using h

/-- **The scalar coefficient acts on original elements.** For $x\in V$,
$(r_n)_V(x)=nx$.

Source: derived here. -/
theorem derivedScalar_apply (n : ℕ) (V : C) (x : V) :
    ((derivedScalar n).app V).hom x = n • x := by
  simp only [derivedScalar_component, ModuleCat.hom_nsmul, LinearMap.smul_apply]

/-- **Native coefficient map for the composed source coefficient.** Let $t:I\to I$ be
the native derived map of the horizontal source coefficients $2$ and $3$, transported by
the identity unitor.

Source: derived here. -/
def compositionCoefficient : I ⟶ I :=
  Functor.rightDerivedNatTrans I I unit unit W
    (whiskerRight ((Functor.leftUnitor I).inv ≫
      ((2 : ℕ) • 𝟙 I ◫ (3 : ℕ) • 𝟙 I) ≫ (Functor.leftUnitor I).hom) I)

/-- **The canonical coefficient square.** The actual native maps satisfy
$$(r_2*r_3)\circ\kappa=\kappa\circ t.$$
Here $*$ is horizontal composition for the two identity functors.

Source: derived here. -/
theorem nativeCoefficient_square :
    comparison ≫ (derivedScalar 2 ◫ derivedScalar 3) =
      compositionCoefficient ≫ comparison := by
  exact Functor.nativeCompositionCoefficient_naturality
    I I I W (Functor.leftUnitor I) (Functor.leftUnitor I)
    unit unit unit unit unit unit W ((2 : ℕ) • 𝟙 I) ((3 : ℕ) • 𝟙 I)

/-- **The original source-unit reader square.** For every module $V\in C$, write
$s_n=n1_I$ and $p_{13}=e\circ(s_2*s_3)\circ e^{-1}$ for the original coefficient.
Here $*$ is horizontal composition and $e:I\circ I\cong I$ is the unitor. Then
$$
(r_2*r_3)_V\circ\kappa_V\circ a_V
  =\kappa_V\circ a_V\circ I((p_{13})_V).
$$
All maps are the actual native units and derived coefficient maps.

Source: derived here. -/
theorem nativeSourceUnitReader_square (V : C) :
    unit.app V ≫ comparison.app V ≫ (derivedScalar 2 ◫ derivedScalar 3).app V =
      I.map (((Functor.leftUnitor I).inv ≫
        ((2 : ℕ) • 𝟙 I ◫ (3 : ℕ) • 𝟙 I) ≫ (Functor.leftUnitor I).hom).app V) ≫
        unit.app V ≫ comparison.app V := by
  exact Functor.nativeCompositionCoefficient_sourceReader
    I I I W (Functor.leftUnitor I) (Functor.leftUnitor I)
    unit unit unit unit unit unit W ((2 : ℕ) • 𝟙 I) ((3 : ℕ) • 𝟙 I) V

/-- **The coefficient square retains the original composite.** For every $V$,
$t_V=(r_3)_V\circ(r_2)_V$.

Source: derived here. -/
theorem compositionCoefficient_component (V : C) :
    compositionCoefficient.app V = (derivedScalar 2).app V ≫ (derivedScalar 3).app V := by
  have h := congrArg (fun a => a.app V) nativeCoefficient_square
  rw [NatTrans.hcomp_eq_whiskerRight_comp_whiskerLeft] at h
  change comparison.app V ≫
      (I.map ((derivedScalar 2).app V) ≫ (derivedScalar 3).app V) =
    compositionCoefficient.app V ≫ comparison.app V at h
  simpa only [comparison_component, Functor.id_map, Category.id_comp,
    Category.comp_id] using h.symm

/-- **The regular module.** Let $V=R$ with its usual left $R$-module structure.

Source: derived here. -/
def regular : C := ModuleCat.of (ZMod 6) (ZMod 6)

/-- **The first nonzero reader value.** On the original element $1\in V$,
$\kappa_V((r_2)_V(1))=2$.

Source: derived here. -/
theorem two_reader_value :
    ((derivedScalar 2).app regular ≫ comparison.app regular).hom (1 : ZMod 6) = 2 := by
  calc
    _ = ((derivedScalar 2).app regular).hom (1 : ZMod 6) :=
      congrArg (fun f : regular ⟶ regular => f.hom (1 : ZMod 6))
        ((congrArg (fun f => (derivedScalar 2).app regular ≫ f)
          (comparison_component regular)).trans (Category.comp_id _))
    _ = (2 : ℕ) • (1 : ZMod 6) := derivedScalar_apply 2 regular _
    _ = 2 := by decide

/-- **The second nonzero reader value.** On the original element $1\in V$,
$\kappa_V((r_3)_V(1))=3$.

Source: derived here. -/
theorem three_reader_value :
    ((derivedScalar 3).app regular ≫ comparison.app regular).hom (1 : ZMod 6) = 3 := by
  calc
    _ = ((derivedScalar 3).app regular).hom (1 : ZMod 6) :=
      congrArg (fun f : regular ⟶ regular => f.hom (1 : ZMod 6))
        ((congrArg (fun f => (derivedScalar 3).app regular ≫ f)
          (comparison_component regular)).trans (Category.comp_id _))
    _ = (3 : ℕ) • (1 : ZMod 6) := derivedScalar_apply 3 regular _
    _ = 3 := by decide

/-- **The first reader is nonzero.** The map $\kappa_V\circ(r_2)_V$ is nonzero, as its
value at $1$ is the nonzero element $2$.

Source: derived here. -/
theorem two_reader_ne_zero : (derivedScalar 2).app regular ≫ comparison.app regular ≠ 0 := by
  intro h
  have hx := congrArg (fun f : regular ⟶ regular => f.hom (1 : ZMod 6)) h
  change ((derivedScalar 2).app regular ≫ comparison.app regular).hom (1 : ZMod 6) = 0 at hx
  exact (by decide : (2 : ZMod 6) ≠ 0) (two_reader_value.symm.trans hx)

/-- **The second reader is nonzero.** The map $\kappa_V\circ(r_3)_V$ is nonzero, as its
value at $1$ is the nonzero element $3$.

Source: derived here. -/
theorem three_reader_ne_zero : (derivedScalar 3).app regular ≫ comparison.app regular ≠ 0 := by
  intro h
  have hx := congrArg (fun f : regular ⟶ regular => f.hom (1 : ZMod 6)) h
  change ((derivedScalar 3).app regular ≫ comparison.app regular).hom (1 : ZMod 6) = 0 at hx
  exact (by decide : (3 : ZMod 6) ≠ 0) (three_reader_value.symm.trans hx)

/-- **A nonzero reader value killed by a scalar.** The nonzero reader value $3$ satisfies
$2\cdot3=0$ in $R$.

Source: derived here. -/
theorem twice_three_reader_zero :
    (2 : ℕ) • ((derivedScalar 3).app regular ≫ comparison.app regular).hom
      (1 : ZMod 6) = 0 := by
  simpa only [three_reader_value] using (by decide : (2 : ℕ) • (3 : ZMod 6) = 0)

/-- **The native composite reader has zero value.** The actual comparison and coefficient
maps satisfy $\kappa_V(t_V(1))=0$.

Source: derived here. -/
theorem composition_reader_value_zero :
    (compositionCoefficient.app regular ≫ comparison.app regular).hom (1 : ZMod 6) = 0 := by
  calc
    _ = (compositionCoefficient.app regular).hom (1 : ZMod 6) :=
      congrArg (fun f : regular ⟶ regular => f.hom (1 : ZMod 6))
        ((congrArg (fun f => compositionCoefficient.app regular ≫ f)
          (comparison_component regular)).trans (Category.comp_id _))
    _ = ((derivedScalar 3).app regular).hom
        (((derivedScalar 2).app regular).hom (1 : ZMod 6)) :=
      congrArg (fun f : regular ⟶ regular => f.hom (1 : ZMod 6))
        (compositionCoefficient_component regular)
    _ = (3 : ℕ) • ((2 : ℕ) • (1 : ZMod 6)) := by
      rw [derivedScalar_apply, derivedScalar_apply]
    _ = 0 := by decide

end MathlibExtTest.DerivedCompositionCoefficientModSix
