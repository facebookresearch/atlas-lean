/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Cycles of an actual degreewise limit of complexes

Work in a category with zero morphisms and the native
`CategoryWithHomology` interface. It supplies the kernels and quotient
objects used by the existing cycles and homology functors.

The cycle cone of a degreewise limiting cone of complexes is limiting.
The degreewise limit first lifts the cycle coordinates to a term of the
original complex. Its outgoing differential is zero by joint monicity
in the next degree, so native kernel universality gives the cycle lift.

The resulting cycle-limit isomorphism retains every original projection.
Its square with the original homology quotient uses the canonical map
to the homology limit; homology is not assumed to preserve that limit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uI uJ vJ

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [CategoryWithHomology C]
  {I : Type uI} {c : ComplexShape I}
  {J : Type uJ} [Category.{vJ} J] {F : J ⥤ HomologicalComplex C c}
  (s : Cone F) (hEval : ∀ i : I, IsLimit ((eval C c i).mapCone s)) (i : I)

/-- Native cycles of an actual degreewise complex-limit cone form a
limiting cone, with the same original coordinate maps. -/
def cyclesMapConeIsLimitOfEval : IsLimit ((cyclesFunctor C c i).mapCone s) := by
  let degreeCone (t : Cone (F ⋙ cyclesFunctor C c i)) : Cone (F ⋙ eval C c i) :=
    { pt := t.pt
      π :=
        { app j := t.π.app j ≫ (F.obj j).iCycles i
          naturality j k f := by
            have h := congrArg (fun a => a ≫ (F.obj k).iCycles i) (t.π.naturality f)
            change ((𝟙 t.pt) ≫ t.π.app k) ≫ (F.obj k).iCycles i =
              (t.π.app j ≫ cyclesMap (F.map f) i) ≫ (F.obj k).iCycles i at h
            simpa only [Category.id_comp, Category.assoc, cyclesMap_i] using h } }
  let u (t : Cone (F ⋙ cyclesFunctor C c i)) := (hEval i).lift (degreeCone t)
  have hfac (t : Cone (F ⋙ cyclesFunctor C c i)) (j : J) :
      u t ≫ (s.π.app j).f i = t.π.app j ≫ (F.obj j).iCycles i := by
    simpa only [u, degreeCone, Functor.mapCone_π_app, eval_map] using
      (hEval i).fac (degreeCone t) j
  have hu (t : Cone (F ⋙ cyclesFunctor C c i)) : u t ≫ s.pt.d i (c.next i) = 0 := by
    apply (hEval (c.next i)).hom_ext
    intro j
    simp only [Functor.mapCone_π_app, eval_map]
    change (u t ≫ s.pt.d i (c.next i)) ≫ (s.π.app j).f (c.next i) =
      0 ≫ (s.π.app j).f (c.next i)
    rw [zero_comp, Category.assoc, ← (s.π.app j).comm i (c.next i),
      ← Category.assoc, hfac, Category.assoc, (F.obj j).iCycles_d, comp_zero]
  let lift (t : Cone (F ⋙ cyclesFunctor C c i)) := s.pt.liftCycles (u t) (c.next i) rfl (hu t)
  have hfacZ (t : Cone (F ⋙ cyclesFunctor C c i)) (j : J) :
      lift t ≫ cyclesMap (s.π.app j) i = t.π.app j := by
    apply (cancel_mono ((F.obj j).iCycles i)).1
    simpa only [lift, Category.assoc, cyclesMap_i, liftCycles_i_assoc] using hfac t j
  refine { lift := lift, fac := ?_, uniq := ?_ }
  · intro t j
    simpa only [Functor.mapCone_π_app, cyclesFunctor_map] using hfacZ t j
  · intro t m hm
    apply (cancel_mono (s.pt.iCycles i)).1
    apply (hEval i).hom_ext
    intro j
    simp only [Functor.mapCone_π_app, eval_map]
    change (m ≫ s.pt.iCycles i) ≫ (s.π.app j).f i =
      (lift t ≫ s.pt.iCycles i) ≫ (s.π.app j).f i
    have hmj : m ≫ cyclesMap (s.π.app j) i = t.π.app j := by
      simpa only [Functor.mapCone_π_app, cyclesFunctor_map] using hm j
    calc
      _ = (m ≫ cyclesMap (s.π.app j) i) ≫ (F.obj j).iCycles i := by
        simp only [Category.assoc, cyclesMap_i]
      _ = t.π.app j ≫ (F.obj j).iCycles i := by rw [hmj]
      _ = (lift t ≫ cyclesMap (s.π.app j) i) ≫ (F.obj j).iCycles i := by rw [hfacZ]
      _ = _ := by simp only [Category.assoc, cyclesMap_i]

/-- The cycles diagram has a limit earned from the original degreewise
complex cone, without a compatible-family hypothesis. -/
theorem hasLimit_cycles_of_eval : HasLimit (F ⋙ cyclesFunctor C c i) :=
  ⟨⟨⟨_, cyclesMapConeIsLimitOfEval s hEval i⟩⟩⟩

variable [HasLimit (F ⋙ cyclesFunctor C c i)]

/-- Cycles of the original cone point identify with the limit of the
cycle diagram by their two actual limit universal properties. -/
def cycleConeLimitIso : s.pt.cycles i ≅ limit (F ⋙ cyclesFunctor C c i) :=
  (cyclesMapConeIsLimitOfEval s hEval i).conePointUniqueUpToIso
    (limit.isLimit (F ⋙ cyclesFunctor C c i))

/-- The cycle-limit comparison retains every original complex projection. -/
@[reassoc]
theorem cycleConeLimitIso_π (j : J) :
    (cycleConeLimitIso s hEval i).hom ≫ limit.π (F ⋙ cyclesFunctor C c i) j =
      cyclesMap (s.π.app j) i := by
  simpa only [Functor.mapCone_π_app, cyclesFunctor_map] using
    IsLimit.conePointUniqueUpToIso_hom_comp (cyclesMapConeIsLimitOfEval s hEval i)
      (limit.isLimit (F ⋙ cyclesFunctor C c i)) j

variable [HasLimit (F ⋙ homologyFunctor C c i)]

/-- The original cycle quotient commutes with the cycle limit and the
canonical homology-limit comparison; no homology-limit isomorphism is assumed. -/
theorem cycleConeLimitIso_homologyπ :
    s.pt.homologyπ i ≫
        limit.lift (F ⋙ homologyFunctor C c i) ((homologyFunctor C c i).mapCone s) =
      (cycleConeLimitIso s hEval i).hom ≫
        limMap (Functor.whiskerLeft F (natTransHomologyπ C c i)) := by
  apply limit.hom_ext
  intro j
  simpa only [Category.assoc, limit.lift_π, limMap_π,
    cycleConeLimitIso_π_assoc, Functor.mapCone_π_app, homologyFunctor_map] using
      homologyπ_naturality (s.π.app j) i

end HomologicalComplex
