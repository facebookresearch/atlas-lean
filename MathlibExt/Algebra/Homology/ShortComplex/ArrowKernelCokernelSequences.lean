/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Original kernel and cokernel sequences as functors on arrows

For an abelian category \(C\), use the native exact sequences
\(\ker f\to X\to Y\) and \(X\to Y\to\operatorname{coker}f\)
of an original arrow \(f:X\to Y\). A genuine commutative square induces
native maps of kernels and cokernels and hence maps of these original sequences.

The functor laws retain the original kernel inclusions and cokernel projections.
For an epic original arrow the kernel sequence is short exact; for a monic
original arrow the cokernel sequence is short exact.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **An actual original arrow square induces the native kernel-sequence morphism.**
For \(f:X\to Y\), \(g:X'\to Y'\), and \((a,b):f\to g\) in \(\operatorname{Arrow}(C)\),
use the native kernel map, then the original \(a,b\). Its two squares retain
\(a;g=f;b\), with Lean diagrammatic composition in the field equations.

Let \(C\) be abelian with independent object and morphism universes. All \(f:X\to Y\),
\(g:X'\to Y'\), and source squares below are native arrows or morphisms of
\(\operatorname{Arrow}(C)\); their object maps and native kernel/cokernel maps retain the
original arrow data.

Source: derived here.
-/
def kernelSequenceMap {f g : Arrow C} (α : f ⟶ g) :
    kernelSequence f.hom ⟶ kernelSequence g.hom where
  τ₁ := kernel.map f.hom g.hom α.left α.right α.w.symm
  τ₂ := α.left
  τ₃ := α.right
  comm₁₂ := by simp only [kernelSequence, kernel.map, kernel.lift_ι]
  comm₂₃ := α.w

/-- **An actual original arrow square induces the native cokernel-sequence morphism.**
For the same abelian \(C\) and original square \((a,b):f\to g\), use \(a,b\)
followed by the native cokernel map. The final square retains the original
cokernel projection and the literal square of \(f,g\).

Let \(C\) be abelian with independent object and morphism universes. All \(f:X\to Y\),
\(g:X'\to Y'\), and source squares below are native arrows or morphisms of
\(\operatorname{Arrow}(C)\); their object maps and native kernel/cokernel maps retain the
original arrow data.

Source: derived here.
-/
def cokernelSequenceMap {f g : Arrow C} (α : f ⟶ g) :
    cokernelSequence f.hom ⟶ cokernelSequence g.hom where
  τ₁ := α.left
  τ₂ := α.right
  τ₃ := cokernel.map f.hom g.hom α.left α.right α.w.symm
  comm₁₂ := α.w
  comm₂₃ := by simp only [cokernelSequence, cokernel.map, cokernel.π_desc]

/-- **Original arrow identities give identity kernel-sequence morphisms.**
In abelian \(C\), the actual identity square on \(f\) acts identically on
its native kernel sequence, including the original kernel object.

Let \(C\) be abelian with independent object and morphism universes. All \(f:X\to Y\),
\(g:X'\to Y'\), and source squares below are native arrows or morphisms of
\(\operatorname{Arrow}(C)\); their object maps and native kernel/cokernel maps retain the
original arrow data.

Source: derived here.
-/
theorem kernelSequenceMap_id (f : Arrow C) :
    kernelSequenceMap (𝟙 f) = 𝟙 (kernelSequence f.hom) := by
  apply ShortComplex.hom_ext
  · apply kernel.hom_ext
    simp only [kernelSequenceMap, kernel.map, kernel.lift_ι,
      Arrow.id_left, Category.comp_id, Category.id_comp]
  · rfl
  · rfl

/-- **Original arrow composition gives ordered kernel-sequence composition.**
For \(\alpha:f\to g\), \(\beta:g\to h\) in \(\operatorname{Arrow}(C)\),
first transport the native kernel sequence along \(\alpha\), then \(\beta\).
The resulting morphism is that of their original composite square.

Let \(C\) be abelian with independent object and morphism universes. All \(f:X\to Y\),
\(g:X'\to Y'\), and source squares below are native arrows or morphisms of
\(\operatorname{Arrow}(C)\); their object maps and native kernel/cokernel maps retain the
original arrow data.

Source: derived here.
-/
theorem kernelSequenceMap_comp {f g h : Arrow C} (α : f ⟶ g) (β : g ⟶ h) :
    kernelSequenceMap (α ≫ β) = kernelSequenceMap α ≫ kernelSequenceMap β := by
  apply ShortComplex.hom_ext
  · apply kernel.hom_ext
    simp only [kernelSequenceMap, kernel.map, kernel.lift_ι,
      kernel.lift_ι_assoc, Arrow.comp_left, Category.assoc]
  · rfl
  · rfl

/-- **Original arrow identities give identity cokernel-sequence morphisms.**
The native cokernel projection is retained, so cancellation by that epic
projection proves that the actual cokernel component is identity.

Let \(C\) be abelian with independent object and morphism universes. All \(f:X\to Y\),
\(g:X'\to Y'\), and source squares below are native arrows or morphisms of
\(\operatorname{Arrow}(C)\); their object maps and native kernel/cokernel maps retain the
original arrow data.

Source: derived here.
-/
theorem cokernelSequenceMap_id (f : Arrow C) :
    cokernelSequenceMap (𝟙 f) = 𝟙 (cokernelSequence f.hom) := by
  apply ShortComplex.hom_ext
  · rfl
  · rfl
  · apply cokernel.hom_ext
    simp only [cokernelSequenceMap, cokernel.map, cokernel.π_desc,
      Arrow.id_right, Category.comp_id, Category.id_comp]

/-- **Original arrow composition gives ordered cokernel-sequence composition.**
The actual cokernel component of the composite square is the composite of
the two native cokernel maps, with original projections unchanged.

Let \(C\) be abelian with independent object and morphism universes. All \(f:X\to Y\),
\(g:X'\to Y'\), and source squares below are native arrows or morphisms of
\(\operatorname{Arrow}(C)\); their object maps and native kernel/cokernel maps retain the
original arrow data.

Source: derived here.
-/
theorem cokernelSequenceMap_comp {f g h : Arrow C} (α : f ⟶ g) (β : g ⟶ h) :
    cokernelSequenceMap (α ≫ β) = cokernelSequenceMap α ≫ cokernelSequenceMap β := by
  apply ShortComplex.hom_ext
  · rfl
  · rfl
  · apply cokernel.hom_ext
    simp only [cokernelSequenceMap, cokernel.map, cokernel.π_desc,
      cokernel.π_desc_assoc, Arrow.comp_right, Category.assoc]

/-- **The native original kernel sequence is functorial on actual arrow squares.**
Its object at \(f:X\to Y\) is exactly the native \(\ker f\to X\to Y\),
with the actual maps just constructed and their proved functor laws.

Let \(C\) be abelian with independent object and morphism universes. All \(f:X\to Y\),
\(g:X'\to Y'\), and source squares below are native arrows or morphisms of
\(\operatorname{Arrow}(C)\); their object maps and native kernel/cokernel maps retain the
original arrow data.

Source: derived here.
-/
def kernelSequenceFunctor : Arrow C ⥤ ShortComplex C where
  obj f := kernelSequence f.hom
  map α := kernelSequenceMap α
  map_id := kernelSequenceMap_id
  map_comp := kernelSequenceMap_comp

/-- **The native original cokernel sequence is functorial on actual arrow squares.**
Its object at \(f:X\to Y\) is exactly the native \(X\to Y\to\operatorname{coker}f\),
with the actual original square and native cokernel map on morphisms.

Let \(C\) be abelian with independent object and morphism universes. All \(f:X\to Y\),
\(g:X'\to Y'\), and source squares below are native arrows or morphisms of
\(\operatorname{Arrow}(C)\); their object maps and native kernel/cokernel maps retain the
original arrow data.

Source: derived here.
-/
def cokernelSequenceFunctor : Arrow C ⥤ ShortComplex C where
  obj f := cokernelSequence f.hom
  map α := cokernelSequenceMap α
  map_id := cokernelSequenceMap_id
  map_comp := cokernelSequenceMap_comp

/-- **Every original epic arrow gives a genuinely short exact native kernel sequence.**
For abelian \(C\) and an actual epi \(f:X\to Y\), native kernel exactness,
monicity of its inclusion and the original epic final arrow give short exactness.

Let \(C\) be abelian with independent object and morphism universes. All \(f:X\to Y\),
\(g:X'\to Y'\), and source squares below are native arrows or morphisms of
\(\operatorname{Arrow}(C)\); their object maps and native kernel/cokernel maps retain the
original arrow data.

Source: derived here.
-/
theorem kernelSequence_shortExact {X Y : C} (f : X ⟶ Y) [Epi f] :
    (kernelSequence f).ShortExact :=
  ShortExact.mk' (kernelSequence_exact f) inferInstance inferInstance

/-- **Every original monic arrow gives a genuinely short exact native cokernel sequence.**
For abelian \(C\) and an actual mono \(f:X\to Y\), native cokernel exactness,
the original monic first arrow and the epic cokernel projection give short exactness.

Let \(C\) be abelian with independent object and morphism universes. All \(f:X\to Y\),
\(g:X'\to Y'\), and source squares below are native arrows or morphisms of
\(\operatorname{Arrow}(C)\); their object maps and native kernel/cokernel maps retain the
original arrow data.

Source: derived here.
-/
theorem cokernelSequence_shortExact {X Y : C} (f : X ⟶ Y) [Mono f] :
    (cokernelSequence f).ShortExact :=
  ShortExact.mk' (cokernelSequence_exact f) inferInstance inferInstance

end CategoryTheory.ShortComplex
