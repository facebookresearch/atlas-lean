/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesLimit

/-!
# Naturality of the cycle-limit comparison

Work in a category with zero morphisms and the native
`CategoryWithHomology` interface. It supplies the kernels and quotient
objects used by the existing cycles and homology functors.

A morphism of complex cones over a natural transformation commutes with
all original complex projections. The corresponding map on cycles therefore
commutes with the cycle-limit isomorphisms and the native map of limits.
The limits of the cycle diagrams are obtained from the given degreewise
limit cones; no preservation of limits by homology is required.

For homology-limit transport, `limit.lift_map` applies after mapping the
same cones by the homology functor. Compatibility with the original cycle
quotient is supplied by `homologyπ_naturality` and the cycle-limit square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uI uJ vJ

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [CategoryWithHomology C]
  {I : Type uI} {c : ComplexShape I}
  {J : Type uJ} [Category.{vJ} J]
  {F G : J ⥤ HomologicalComplex C c}
  (s : Cone F) (t : Cone G)
  (hEvalS : ∀ i : I, IsLimit ((eval C c i).mapCone s))
  (hEvalT : ∀ i : I, IsLimit ((eval C c i).mapCone t)) (i : I)

/-- A map of the original complex-limit cones induces the native limit map
on cycles through the cycle-limit isomorphisms. -/
theorem cycleConeLimitIso_naturality (α : F ⟶ G)
    (m : ConeMorphism ((Cone.postcompose α).obj s) t) :
    letI := hasLimit_cycles_of_eval s hEvalS i
    letI := hasLimit_cycles_of_eval t hEvalT i
    cyclesMap m.hom i ≫ (cycleConeLimitIso t hEvalT i).hom =
      (cycleConeLimitIso s hEvalS i).hom ≫
        limMap (Functor.whiskerRight α (cyclesFunctor C c i)) := by
  letI := hasLimit_cycles_of_eval s hEvalS i
  letI := hasLimit_cycles_of_eval t hEvalT i
  apply limit.hom_ext
  intro j
  have hm : m.hom ≫ t.π.app j = s.π.app j ≫ α.app j := by
    simpa only [Cone.postcompose, NatTrans.comp_app] using m.w j
  calc
    (cyclesMap m.hom i ≫ (cycleConeLimitIso t hEvalT i).hom) ≫
        limit.π (G ⋙ cyclesFunctor C c i) j =
        cyclesMap m.hom i ≫ cyclesMap (t.π.app j) i := by
      rw [Category.assoc, cycleConeLimitIso_π]
    _ = cyclesMap (m.hom ≫ t.π.app j) i := by rw [cyclesMap_comp]
    _ = cyclesMap (s.π.app j ≫ α.app j) i :=
      congrArg (fun f => cyclesMap f i) hm
    _ = cyclesMap (s.π.app j) i ≫ cyclesMap (α.app j) i := cyclesMap_comp _ _ _
    _ = ((cycleConeLimitIso s hEvalS i).hom ≫
        limit.π (F ⋙ cyclesFunctor C c i) j) ≫ cyclesMap (α.app j) i := by
      rw [cycleConeLimitIso_π]
    _ = ((cycleConeLimitIso s hEvalS i).hom ≫
        limMap (Functor.whiskerRight α (cyclesFunctor C c i))) ≫
        limit.π (G ⋙ cyclesFunctor C c i) j := by
      simp only [Category.assoc, limMap_π, whiskerRight_app, cyclesFunctor_map]

end HomologicalComplex
