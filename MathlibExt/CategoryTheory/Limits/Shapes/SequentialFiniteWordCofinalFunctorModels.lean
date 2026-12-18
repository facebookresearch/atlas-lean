/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordMappedFunctorCharts
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Actual cofinal and individually preserved finite-word limit models

For a positive finite word and an original zero homogeneous left limit, compose
the constructed original finite-word kernel model with the native limit
isomorphism of an actual initial reindexing functor. No new cofinal factory or
reindexed zero-limit premise is required.

A coefficient functor needs only preservation of the actual relation kernel
to map this original cofinal-limit model. To identify a chosen limit of the
coefficient-mapped tower, preservation of that individual tower diagram is
explicitly retained; finite exactness alone is not used for a countable limit.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM uE vE

namespace CategoryTheory.Limits.PeriodicGeneral

variable {R : Type uR} [Ring R]
  (M N : ModuleCat.{vM} R) (t : M ⟶ M) (d : ℕ) (hd : 0 < d)
  (w : Fin d → (N ⟶ M)) (hleft : IsZero (limit (PeriodTwo.leftTower M t)))
  (H : ℕᵒᵖ ⥤ ℕᵒᵖ) [H.Initial]

/-- **The actual cofinally reindexed finite-word limit model.** Let \(R\)
be a ring, \(M,N\) its modules, \(t\) the original endomorphism, \(d>0\), and
\(w\) the supplied finite word. Assume the original homogeneous left limit
zero and let \(H\) be an actual initial inverse-index functor. Then
\[
\lim(HB)\cong\ker\rho_d.
\]
Compose the native initial-functor limit isomorphism with the original
constructed finite-word model; no comparison isomorphism is assumed.

Source: derived here. -/
def cofinalFiniteLimitKernelIso :
    limit (H ⋙ finiteTower M N t d hd w) ≅ kernel (finiteRelation M N t d w) :=
  Functor.Initial.limitIso H (finiteTower M N t d hd w) ≪≫
    finiteLimitNativeKernelIso M N t d hd w hleft

/-- **The cofinal model preserves the original restriction map.** Under
\(M,N,t,d,w,hleft,H\), the actual native limit restriction satisfies
\[
\operatorname{pre}_H J_H.\mathrm{hom}=J.\mathrm{hom},
\]
where \(J\) is the original finite-word kernel chart.

Source: derived here. -/
theorem cofinalFiniteLimitKernelIso_pre_hom :
    limit.pre (finiteTower M N t d hd w) H ≫
      (cofinalFiniteLimitKernelIso M N t d hd w hleft H).hom =
    (finiteLimitNativeKernelIso M N t d hd w hleft).hom := by
  simp [cofinalFiniteLimitKernelIso, Functor.Initial.limitIso, Category.assoc]

/-- **The cofinal inverse retains all original selected cone legs.**
Under the actual finite-word and initial-index hypotheses, for any index \(i\),
\[
J_H^{-1}\pi_{HB,i}=J^{-1}\pi_{B,H(i)}.
\]
The native restriction map identifies the two actual chosen-limit cones.

Source: derived here. -/
theorem cofinalFiniteLimitKernelIso_inv_π (i : ℕᵒᵖ) :
    (cofinalFiniteLimitKernelIso M N t d hd w hleft H).inv ≫
      limit.π (H ⋙ finiteTower M N t d hd w) i =
    (finiteLimitNativeKernelIso M N t d hd w hleft).inv ≫
      limit.π (finiteTower M N t d hd w) (H.obj i) := by
  simp [cofinalFiniteLimitKernelIso, Functor.Initial.limitIso, Category.assoc]

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : ModuleCat.{vM} R ⥤ E) [F.PreservesZeroMorphisms]
  [PreservesLimit (parallelPair (finiteRelation M N t d w) 0) F]

/-- **The coefficient-functor image of the actual cofinal limit model.**
For the original finite word and initial \(H\), let \(F\) preserve zero
morphisms and the individual relation kernel. Then
\[
F(\lim(HB))\cong\ker F(\rho_d).
\]
Only the original cofinal-limit isomorphism and the native kernel comparison
are used; preservation of the countable tower by \(F\) is unnecessary.

Source: derived here. -/
def mappedCofinalFiniteLimitKernelIso :
    F.obj (limit (H ⋙ finiteTower M N t d hd w)) ≅
      kernel (F.map (finiteRelation M N t d w)) :=
  F.mapIso (cofinalFiniteLimitKernelIso M N t d hd w hleft H) ≪≫
    PreservesKernel.iso F (finiteRelation M N t d w)

/-- **The actual coefficient-mapped tower model under individual preservation.**
For the original positive finite word, assume the chosen limit of \(BF\)
exists and \(F\) preserves this individual tower diagram, in addition to the
individual relation kernel. Then
\[
\lim(BF)\cong\ker F(\rho_d).
\]
The preservation premise is a native diagram-preservation class, not a proposed
output isomorphism or a blanket countable-exactness hypothesis.

Source: derived here. -/
def preservedFiniteTowerKernelIso
    [HasLimit (finiteTower M N t d hd w ⋙ F)]
    [PreservesLimit (finiteTower M N t d hd w) F] :
    limit (finiteTower M N t d hd w ⋙ F) ≅ kernel (F.map (finiteRelation M N t d w)) :=
  (preservesLimitIso F (finiteTower M N t d hd w)).symm ≪≫
    F.mapIso (finiteLimitNativeKernelIso M N t d hd w hleft) ≪≫
      PreservesKernel.iso F (finiteRelation M N t d w)

/-- **The preserved-tower inverse keeps the actual degree-zero cone leg.**
Under the explicit individual tower and relation-kernel preservation,
\[
J_F^{-1}\pi_{BF,0}=\iota_{F\rho_d}.
\]
This uses the original finite-model inverse readout and the native preservation
of its actual chosen-limit cone.

Source: derived here. -/
theorem preservedFiniteTowerKernelIso_inv_π_zero
    [HasLimit (finiteTower M N t d hd w ⋙ F)]
    [PreservesLimit (finiteTower M N t d hd w) F] :
    (preservedFiniteTowerKernelIso M N t d hd w hleft F).inv ≫
      limit.π (finiteTower M N t d hd w ⋙ F) (op 0) =
    kernel.ι (F.map (finiteRelation M N t d w)) := by
  simp [preservedFiniteTowerKernelIso, Category.assoc, preservesLimitIso_hom_π,
    ← F.map_comp, finiteLimitNativeKernelIso_inv_π_zero, PreservesKernel.iso_inv_ι]

end CategoryTheory.Limits.PeriodicGeneral
