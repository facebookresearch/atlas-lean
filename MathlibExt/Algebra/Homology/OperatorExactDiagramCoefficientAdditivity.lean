/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorNativeExactDiagramIntertwiners
public import MathlibExt.Algebra.Homology.OperatorDiagramIntertwinerAdditivity
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Faithful additive transport to actual native operator exact diagrams

The original native exact-diagram maps define earned additive maps of
actual coefficient intertwiners. Their middle components retain the
original natural coefficient, making both assignments injective.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F G : J ⥤ ModuleCat.{vM} R}

/-- **Actual kernel/range exact-diagram transport is additive in the coefficient.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

Over a ring \(R\), let \(F,G:J\to\mathrm{Mod}_R\), \(b:F\to F\), and
\(c:G\to G\). For \(I(b,c)=\{u\mid bu=uc\}\), the actual map
\(u\mapsto\mathrm{KR}(u)\) is additive. Native mono/epi rows and the original
middle component earn the laws; no assumed assignment additivity is used.

Source: derived here.
-/
def kernelRangeIntertwinerAddMonoidHom (b : F ⟶ F) (c : G ⟶ G) :
    intertwinerGroup b c →+
      (kernelRangeSequenceDiagram F b ⟶ kernelRangeSequenceDiagram G c) where
  toFun u := kernelRangeDiagramIntertwiner b c u.val u.property
  map_zero' := by
    apply NatTrans.ext'
    funext j
    have hS := kernelRangeSequenceDiagram_shortExact F b j
    have hT := kernelRangeSequenceDiagram_shortExact G c j
    letI : Epi ((kernelRangeSequenceDiagram F b).obj j).g := hS.epi_g
    letI : Mono ((kernelRangeSequenceDiagram G c).obj j).f := hT.mono_f
    apply sequenceMap_ext_middle
    rfl
  map_add' u v := by
    apply NatTrans.ext'
    funext j
    have hS := kernelRangeSequenceDiagram_shortExact F b j
    have hT := kernelRangeSequenceDiagram_shortExact G c j
    letI : Epi ((kernelRangeSequenceDiagram F b).obj j).g := hS.epi_g
    letI : Mono ((kernelRangeSequenceDiagram G c).obj j).f := hT.mono_f
    apply sequenceMap_ext_middle
    rfl

/-- **Actual range/cokernel exact-diagram transport is additive in the coefficient.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For the same independently sized \(R,J,F,G,b,c\), actual intertwiners
\(u\in I(b,c)\) give an additive map \(u\mapsto\mathrm{RC}(u)\).
All source and quotient objects are the published native exact rows.

Source: derived here.
-/
def rangeCokernelIntertwinerAddMonoidHom (b : F ⟶ F) (c : G ⟶ G) :
    intertwinerGroup b c →+
      (rangeCokernelSequenceDiagram F b ⟶ rangeCokernelSequenceDiagram G c) where
  toFun u := rangeCokernelDiagramIntertwiner b c u.val u.property
  map_zero' := by
    apply NatTrans.ext'
    funext j
    have hS := rangeCokernelSequenceDiagram_shortExact F b j
    have hT := rangeCokernelSequenceDiagram_shortExact G c j
    letI : Epi ((rangeCokernelSequenceDiagram F b).obj j).g := hS.epi_g
    letI : Mono ((rangeCokernelSequenceDiagram G c).obj j).f := hT.mono_f
    apply sequenceMap_ext_middle
    rfl
  map_add' u v := by
    apply NatTrans.ext'
    funext j
    have hS := rangeCokernelSequenceDiagram_shortExact F b j
    have hT := rangeCokernelSequenceDiagram_shortExact G c j
    letI : Epi ((rangeCokernelSequenceDiagram F b).obj j).g := hS.epi_g
    letI : Mono ((rangeCokernelSequenceDiagram G c).obj j).f := hT.mono_f
    apply sequenceMap_ext_middle
    rfl

/-- **Kernel/range transport is faithful on the actual natural coefficient.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For \(b:F\to F\), \(c:G\to G\), and \(u,v\in I(b,c)\), equality
\(\mathrm{KR}(u)=\mathrm{KR}(v)\) forces \(u=v\). The actual middle
component at every \(j\in J\) is exactly \(u_j\) or \(v_j\).

Source: derived here.
-/
theorem kernelRangeIntertwinerAddMonoidHom_injective (b : F ⟶ F) (c : G ⟶ G) :
    Function.Injective (kernelRangeIntertwinerAddMonoidHom b c) := by
  intro u v h
  apply Subtype.ext
  apply NatTrans.ext'
  funext j
  exact congrArg (fun φ : kernelRangeSequenceDiagram F b ⟶
    kernelRangeSequenceDiagram G c => (φ.app j).τ₂) h

/-- **Range/cokernel transport is faithful on the actual natural coefficient.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For the same \(F,G,b,c\), the original middle components give
\(\mathrm{RC}(u)=\mathrm{RC}(v)\Rightarrow u=v\), on \(I(b,c)\).
No faithfulness of either separate kernel or cokernel assignment is assumed.

Source: derived here.
-/
theorem rangeCokernelIntertwinerAddMonoidHom_injective (b : F ⟶ F) (c : G ⟶ G) :
    Function.Injective (rangeCokernelIntertwinerAddMonoidHom b c) := by
  intro u v h
  apply Subtype.ext
  apply NatTrans.ext'
  funext j
  exact congrArg (fun φ : rangeCokernelSequenceDiagram F b ⟶
    rangeCokernelSequenceDiagram G c => (φ.app j).τ₂) h

/-- **The full kernel/range diagram map is zero exactly for the zero coefficient.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For \(u\in I(b,c)\), one has \(\mathrm{KR}(u)=0\iff u=0\).
This tests the original coefficient, including extension data invisible to separate endpoints.

Source: derived here.
-/
theorem kernelRangeIntertwiner_eq_zero_iff (b : F ⟶ F) (c : G ⟶ G)
    (u : intertwinerGroup b c) : kernelRangeIntertwinerAddMonoidHom b c u = 0 ↔ u = 0 := by
  constructor
  · intro h
    apply kernelRangeIntertwinerAddMonoidHom_injective b c
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

/-- **The full range/cokernel diagram map is zero exactly for the zero coefficient.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For \(u\in I(b,c)\), one has \(\mathrm{RC}(u)=0\iff u=0\), on the
actual native quotient row and its retained middle component.

Source: derived here.
-/
theorem rangeCokernelIntertwiner_eq_zero_iff (b : F ⟶ F) (c : G ⟶ G)
    (u : intertwinerGroup b c) : rangeCokernelIntertwinerAddMonoidHom b c u = 0 ↔ u = 0 := by
  constructor
  · intro h
    apply rangeCokernelIntertwinerAddMonoidHom_injective b c
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

end MathlibExt.OperatorDiagram
