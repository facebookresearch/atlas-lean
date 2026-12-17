/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.AveragingClassProjection
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteGroupOrderCohomology

/-!
# **Coefficient maps detected on actual averaged representatives**

For finite \(G\) of invertible order, the original degree-zero coefficient map is
\(H^0(f)=i_A\gg f\gg p_B\), where \(p\) is the actual averaging class projection and
\(i\) the native invariant inclusion. It vanishes exactly when \(P_A\gg f\) vanishes.
Thus the full family of group-cohomology coefficient maps sees precisely the averaged
part of \(f\), with no faithfulness assertion for the original representation map.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]
  [Invertible (Fintype.card G : k)]

/-- **A coefficient map is read between the original split class maps.**
For \(f:A\to B\), \(H^0(f)=i_A\gg f\gg p_B\).

Source: derived here. -/
theorem map_zero_eq_inclusion_comp_averagingClassProjection
    {A B : Rep.{u} k G} (f : A ⟶ B) :
    map (MonoidHom.id G) f 0 = (H0Iso A).hom ≫ (shortComplexH0 A).f ≫
      f.toModuleCatHom ≫ averagingClassProjection B := by
  rw [← averagingClassProjection_naturality]
  simpa only [← Category.assoc, H0Iso_inclusion_comp_averagingClassProjection,
    Category.id_comp]

/-- **The degree-zero coefficient map vanishes precisely on averaged vectors.**
For an arbitrary \(f:A\to B\), \(H^0(f)=0\) if and only if \(P_A\gg f=0\).

Source: derived here. -/
theorem map_zero_eq_zero_iff_average_comp {A B : Rep.{u} k G} (f : A ⟶ B) :
    map (MonoidHom.id G) f 0 = 0 ↔
      ModuleCat.ofHom A.ρ.averageMap ≫ f.toModuleCatHom = 0 := by
  constructor
  · intro hf
    have h := congrArg (fun m => averagingClassProjection A ≫ m ≫
      (H0Iso B).hom ≫ (shortComplexH0 B).f) hf
    rw [map_H0Iso_hom_f] at h
    simpa only [Category.assoc, averagingClassProjection_comp_H0Iso_inclusion_assoc,
      zero_comp, comp_zero] using h
  · intro hf
    have hi : (H0Iso A).hom ≫ (shortComplexH0 A).f ≫ f.toModuleCatHom = 0 := by
      have h := congrArg (fun m => (H0Iso A).hom ≫ (shortComplexH0 A).f ≫ m) hf
      rw [← averagingClassProjection_comp_H0Iso_inclusion] at h
      simpa only [Category.assoc, H0Iso_inclusion_comp_averagingClassProjection_assoc,
        Category.id_comp, comp_zero] using h
    rw [map_zero_eq_inclusion_comp_averagingClassProjection]
    calc
      _ = ((H0Iso A).hom ≫ (shortComplexH0 A).f ≫ f.toModuleCatHom) ≫
          averagingClassProjection B := by simp only [Category.assoc]
      _ = 0 := by rw [hi, zero_comp]

/-- **A class is zero exactly when its native averaged vector is zero.**
For \(a\in A\), \(p_A(a)=0\) if and only if \(P_A(a)=0\).

Source: derived here. -/
theorem averagingClassProjection_apply_eq_zero_iff (A : Rep.{u} k G) (a : A) :
    averagingClassProjection A a = 0 ↔ A.ρ.averageMap a = 0 := by
  constructor
  · intro ha
    have h := congrArg (fun x => ((H0Iso A).hom ≫ (shortComplexH0 A).f) x) ha
    simpa only [← ConcreteCategory.comp_apply,
      averagingClassProjection_comp_H0Iso_inclusion, map_zero] using h
  · intro ha
    apply (H0Iso A).toLinearEquiv.injective
    change (H0Iso A).hom (averagingClassProjection A a) = (H0Iso A).hom 0
    rw [← ConcreteCategory.comp_apply, averagingClassProjection_comp_H0Iso, map_zero]
    apply Subtype.ext
    exact ha

/-- **All positive-degree coefficient maps vanish for unit group order.**
For \(f:A\to B\), every \(H^{n+1}(f)\) is the unique map between the original zero objects.

Source: derived here. -/
theorem map_succ_eq_zero_of_invertible_card {A B : Rep.{u} k G} (f : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id G) f (n + 1) = 0 := by
  letI : Invertible (Nat.card G : k) := by
    simpa only [Fintype.card_eq_nat_card] using
      (inferInstance : Invertible (Fintype.card G : k))
  exact (isZero_succ_of_invertible_card A n).eq_zero_of_src _

/-- **The full native cohomology family detects the averaged part of a coefficient map.**
With \(|G|\) invertible, \(H^n(f)=0\) for every \(n\) exactly when \(P_A\gg f=0\).

Source: derived here. -/
theorem all_maps_eq_zero_iff_average_comp {A B : Rep.{u} k G} (f : A ⟶ B) :
    (∀ n : ℕ, map (MonoidHom.id G) f n = 0) ↔
      ModuleCat.ofHom A.ρ.averageMap ≫ f.toModuleCatHom = 0 := by
  constructor
  · intro h
    exact (map_zero_eq_zero_iff_average_comp f).1 (h 0)
  · intro hf n
    cases n with
    | zero => exact (map_zero_eq_zero_iff_average_comp f).2 hf
    | succ n => exact map_succ_eq_zero_of_invertible_card f n

end groupCohomology
