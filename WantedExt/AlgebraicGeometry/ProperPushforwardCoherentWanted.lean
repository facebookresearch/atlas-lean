/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.Variety
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Spec

/-!
# Direct image of a coherent sheaf under a proper map is coherent

Let `α : V → T` be a proper regular map of varieties over a field `k`. Then, for every coherent
`𝒪_V`-module `ℳ`, the direct image `α_* ℳ` is a coherent `𝒪_T`-module.

Reference: J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), Chapter I, §5.15,
p. 25. https://www.jmilne.org/math/CourseNotes/AV.pdf
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.ProperPushforwardCoherent

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry

def IsCoherent {X : Scheme.{u}} (M : X.Modules) : Prop :=
  SheafOfModules.IsQuasicoherent M ∧ SheafOfModules.IsFinitePresentation M

/-- **Direct image of a coherent sheaf under a proper map is coherent.** Let `α : V → T` be a
proper morphism of varieties over a field `k` and let `M` be a coherent `𝒪_V`-module (that is,
quasi-coherent and of finite presentation). Then the direct image `α_* M` is a coherent
`𝒪_T`-module. Source: J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
Chapter I, §5.15, p. 25 (`https://www.jmilne.org/math/CourseNotes/AV.pdf`). -/
public theorem_wanted proper_pushforward_coherent
    (k : Type u) [Field k]
    (V T : Scheme.{u})
    [V.Over (Spec (CommRingCat.of k))] [T.Over (Spec (CommRingCat.of k))]
    [IsVariety k V] [IsVariety k T]
    (α : V ⟶ T) [IsProper α] [α.IsOver (Spec (CommRingCat.of k))]
    (M : V.Modules) (hM : IsCoherent M) :
    IsCoherent ((Scheme.Modules.pushforward α).obj M)

end WantedExt.AlgebraicGeometry.ProperPushforwardCoherent

end
