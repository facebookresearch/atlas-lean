/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactCoefficientHomologyTransport

/-!
# Earned independent-world zero reflection for exact coefficient homology

Native module ULift reflects object zero by its unchanged original carrier.
The actual three coefficient comparison maps give the native epi/iso/mono
homology criterion. Combining this with the earned ULift homology charts gives
zero reflection between the original independent Ext worlds. No faithfulness
or desired homology comparison isomorphism is substituted for those actual maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA

variable {A : Type uA} [Ring A]

/-- **Native module ULift reflects and preserves the original module object zero.**
For `M:ModuleCat.{wC} A`, its native lift to `max wC wD` is zero iff `M` is zero,
because up/down retain the actual underlying module vectors.

Source: native module object-zero/subsingleton criterion and ULift up/down.
-/
theorem moduleULift_isZero_iff (M : ModuleCat.{wC} A) :
    IsZero ((ModuleCat.uliftFunctor.{wD, wC} A).obj M) ↔ IsZero M := by
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  constructor
  · intro h
    letI := h
    exact ⟨fun x y => congrArg ULift.down
      (Subsingleton.elim (ULift.up.{wD, wC} x) (ULift.up.{wD, wC} y))⟩
  · intro h
    letI := h
    exact ⟨fun x y => ULift.ext (Subsingleton.elim x.down y.down)⟩

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y)

/-- **The actual common-universe original homology map is invertible under its three
component maps.**
For original `S,F,r,m`, an actual epi first module comparison, iso middle comparison,
and mono right comparison give an isomorphism between the lifted original homology modules.
The two ULift homology charts are native earned isomorphisms.

Source: actual native complex homology criterion and native exact module ULift charts.
-/
theorem jointNativeExactCoefficientHomology_isIso
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)
    [Epi (jointExactCoefficientMap F r S.X₁ m)]
    [IsIso (jointExactCoefficientMap F r S.X₂ m)]
    [Mono (jointExactCoefficientMap F r S.X₃ m)] :
    IsIso ((jointNativeExactCoefficientHomologyTransformation F r m).app S) := by
  letI := jointExactCoefficientHomology_isIso F r S m
  rw [jointNativeExactCoefficientHomologyTransformation_app]
  infer_instance

/-- **Actual component comparisons reflect zero homology across the original
independent Ext worlds.**
For original `S,F,r,m`, the three actual epi/iso/mono module comparisons imply
\(H(Q_C^m(S))=0\iff H(Q_D^m(FS))=0\). No native homology result is an input premise.

Source: earned original homology isomorphism and native module ULift object-zero reflection.
-/
theorem jointNativeExactCoefficientHomology_zero_iff
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)
    [Epi (jointExactCoefficientMap F r S.X₁ m)]
    [IsIso (jointExactCoefficientMap F r S.X₂ m)]
    [Mono (jointExactCoefficientMap F r S.X₃ m)] :
    IsZero ((coefficientHomologyFunctor r m).obj S) ↔
      IsZero ((coefficientHomologyFunctor (r.map F) m).obj
        (S.map (exactCoefficientFunctor F))) := by
  letI := jointNativeExactCoefficientHomology_isIso F r S m
  let e := asIso ((jointNativeExactCoefficientHomologyTransformation F r m).app S)
  constructor
  · intro h
    have hs := (moduleULift_isZero_iff
      (M := (coefficientHomologyFunctor r m).obj S)).mpr h
    have ht := hs.of_iso e.symm
    exact (moduleULift_isZero_iff (M := (coefficientHomologyFunctor (r.map F) m).obj
      (S.map (exactCoefficientFunctor F)))).mp ht
  · intro h
    have ht := (moduleULift_isZero_iff (M := (coefficientHomologyFunctor (r.map F) m).obj
      (S.map (exactCoefficientFunctor F)))).mpr h
    have hs := ht.of_iso e
    exact (moduleULift_isZero_iff (M := (coefficientHomologyFunctor r m).obj S)).mp hs

/-- **Actual component comparisons also retain nonzero original coefficient homology.**
For original `S,F,r,m` under those three actual module-map properties, nonzero
homology is preserved and reflected between the original source and target Ext worlds.

Source: the earned actual zero-homology equivalence, with no expected nonzero target input.
-/
theorem jointNativeExactCoefficientHomology_nonzero_iff
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)
    [Epi (jointExactCoefficientMap F r S.X₁ m)]
    [IsIso (jointExactCoefficientMap F r S.X₂ m)]
    [Mono (jointExactCoefficientMap F r S.X₃ m)] :
    (¬ IsZero ((coefficientHomologyFunctor r m).obj S)) ↔
      ¬ IsZero ((coefficientHomologyFunctor (r.map F) m).obj
        (S.map (exactCoefficientFunctor F))) :=
  (jointNativeExactCoefficientHomology_zero_iff F r S m).not

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
