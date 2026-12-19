/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientQuotients

/-!
# The coefficient-natural degree-zero cyclic kernel

Native degree-zero group cohomology is identified with the actual kernel
of the generator difference. Its coefficient map is the restriction of the
original representation morphism. Degree zero is kept separate from positive
even periodicity, whose formula includes the actual norm quotient.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) {A B C : Rep k G}

/-- The native invariant-vector chart, using the actual generator-difference kernel. -/
abbrev zerothCoefficientKernelIso (A : Rep k G) :
    groupCohomology A 0 ≅ evenCoefficientCycles g A := groupCohomologyIso₀ A g hg

/-- The degree-zero coefficient map retains the actual underlying vector. -/
lemma zerothCoefficientKernelIso_val_naturality (f : A ⟶ B) (x : groupCohomology A 0) :
    ((zerothCoefficientKernelIso g hg B).hom.hom
      ((groupCohomology.map (MonoidHom.id G) f 0).hom x)).val =
      f.hom ((zerothCoefficientKernelIso g hg A).hom.hom x).val := by
  have h := congrArg
    (fun a : groupCohomology A 0 ⟶ (Rep.invariantsFunctor k G).obj B => (a.hom x).val)
    (groupCohomology.map_id_comp_H0Iso_hom f)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h

@[reassoc]
lemma zerothCoefficientKernelIso_naturality (f : A ⟶ B) :
    groupCohomology.map (MonoidHom.id G) f 0 ≫ (zerothCoefficientKernelIso g hg B).hom =
      (zerothCoefficientKernelIso g hg A).hom ≫ evenCoefficientCyclesMap g f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, evenCoefficientCyclesMap_apply] using
    zerothCoefficientKernelIso_val_naturality g hg f x

def zerothCoefficientKernelFunctor : Rep k G ⥤ ModuleCat k where
  obj A := evenCoefficientCycles g A
  map f := evenCoefficientCyclesMap g f
  map_id A := ShortComplex.moduleCatConcreteKernelMap_id (normHomCompSub A g)
  map_comp f h := ShortComplex.moduleCatConcreteKernelMap_comp
    (evenCoefficientShortComplexMap g f) (evenCoefficientShortComplexMap g h)

/-- The honest degree-zero kernel formula, with every coefficient square included. -/
def zerothCoefficientKernelNatIso :
    groupCohomology.functor k G 0 ≅ zerothCoefficientKernelFunctor (k := k) g :=
  NatIso.ofComponents (fun A => zerothCoefficientKernelIso g hg A)
    (fun f => zerothCoefficientKernelIso_naturality g hg f)

@[reassoc]
lemma zerothCoefficientKernelIso_inv_naturality (f : A ⟶ B) :
    (zerothCoefficientKernelIso g hg A).inv ≫ groupCohomology.map (MonoidHom.id G) f 0 =
      evenCoefficientCyclesMap g f ≫ (zerothCoefficientKernelIso g hg B).inv :=
  ((zerothCoefficientKernelNatIso g hg).inv.naturality f).symm

end Rep.FiniteCyclicGroup
