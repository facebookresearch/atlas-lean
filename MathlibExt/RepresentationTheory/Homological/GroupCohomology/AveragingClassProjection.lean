/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# **Averaging into the original degree-zero cohomology**

For a finite group \(G\) with invertible order in a commutative ring \(k\), averaging
\(P_A(a)=|G|^{-1}\sum_g\rho_A(g)a\) lands in \(A^G\). Composing this actual invariant
vector with the inverse of the native \(H^0(G,A)\cong A^G\) gives
\(p_A:A\to H^0(G,A)\). The original invariant inclusion \(i_A:H^0(G,A)\to A\)
satisfies \(i_Ap_A=P_A\) and \(p_Ai_A=1\). These maps are natural in coefficient maps.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits
open scoped BigOperators

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]
  [Invertible (Fintype.card G : k)]

/-- **The native average is the normalized native norm.** For a representation \(A\),
\(P_A=|G|^{-1}N_A\), where \(N_A=\sum_g\rho_A(g)\) is the existing norm map.

Source: derived here. -/
theorem averageMap_eq_invOf_smul_norm (A : Rep.{u} k G) :
    A.ρ.averageMap = ⅟(Fintype.card G : k) • A.ρ.norm := by
  simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
    Representation.asAlgebraHom_of, Representation.norm]

/-- **Averaging commutes with an actual coefficient map.** For \(f:A\to B\),
\(f(P_Aa)=P_B(fa)\); no isomorphism hypothesis on \(f\) is required.

Source: derived here. -/
theorem hom_averageMap {A B : Rep.{u} k G} (f : A ⟶ B) (a : A) :
    f.hom (A.ρ.averageMap a) = B.ρ.averageMap (f.hom a) := by
  have hn := congrArg (fun m : A ⟶ B => m.hom a) (Rep.norm_comm f)
  change B.ρ.norm (f.hom a) = f.hom (A.ρ.norm a) at hn
  simp only [averageMap_eq_invOf_smul_norm, LinearMap.smul_apply, map_smul]
  exact congrArg (fun b : B => ⅟(Fintype.card G : k) • b) hn.symm

/-- **The actual averaging class projection.** For \(a\in A\),
\(p_A(a)=(H^0(G,A)\cong A^G)^{-1}(P_Aa)\), using the existing averaging map and class object.

Source: derived here. -/
def averagingClassProjection (A : Rep.{u} k G) :
    ModuleCat.of k A ⟶ groupCohomology A 0 :=
  ModuleCat.ofHom (A.ρ.averageMap.codRestrict A.ρ.invariants
    (fun a => A.ρ.averageMap_invariant a)) ≫ (H0Iso A).inv

/-- **The invariant representative of an averaged class.** The native degree-zero chart
sends \(p_A(a)\) to \(P_Aa\in A^G\).

Source: derived here. -/
@[reassoc]
theorem averagingClassProjection_comp_H0Iso (A : Rep.{u} k G) :
    averagingClassProjection A ≫ (H0Iso A).hom =
      ModuleCat.ofHom (A.ρ.averageMap.codRestrict A.ρ.invariants
        (fun a => A.ρ.averageMap_invariant a)) := by
  simp only [averagingClassProjection, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The averaging class projection splits the native invariant inclusion.**
For \(i_A=(H^0(G,A)\cong A^G)_{\mathrm{hom}}\) followed by \(A^G\hookrightarrow A\),
\(i_A\gg p_A=1_{H^0(G,A)}\).

Source: derived here. -/
@[reassoc]
theorem H0Iso_inclusion_comp_averagingClassProjection (A : Rep.{u} k G) :
    (H0Iso A).hom ≫ (shortComplexH0 A).f ≫ averagingClassProjection A = 𝟙 _ := by
  have hr : (shortComplexH0 A).f ≫
      ModuleCat.ofHom (A.ρ.averageMap.codRestrict A.ρ.invariants
        (fun a => A.ρ.averageMap_invariant a)) = 𝟙 _ := by
    ext a
    apply Subtype.ext
    exact A.ρ.averageMap_id a a.2
  calc
    _ = ((H0Iso A).hom ≫ ((shortComplexH0 A).f ≫
        ModuleCat.ofHom (A.ρ.averageMap.codRestrict A.ρ.invariants
          (fun a => A.ρ.averageMap_invariant a)))) ≫ (H0Iso A).inv := by
      simp only [averagingClassProjection, Category.assoc]
    _ = 𝟙 _ := by rw [hr, Category.comp_id, Iso.hom_inv_id]

/-- **Returning an averaged class to the original module gives averaging.**
The composite \(p_A\gg i_A\) is the original map \(P_A:A\to A\).

Source: derived here. -/
@[reassoc]
theorem averagingClassProjection_comp_H0Iso_inclusion (A : Rep.{u} k G) :
    averagingClassProjection A ≫ (H0Iso A).hom ≫ (shortComplexH0 A).f =
      ModuleCat.ofHom A.ρ.averageMap := by
  rw [← Category.assoc, averagingClassProjection_comp_H0Iso]
  rfl

/-- **Coefficient naturality of the actual averaged classes.** For an arbitrary
\(f:A\to B\), the two maps \(A\to H^0(G,B)\) satisfy \(p_A\gg H^0(f)=f\gg p_B\).

Source: derived here. -/
@[reassoc]
theorem averagingClassProjection_naturality {A B : Rep.{u} k G} (f : A ⟶ B) :
    averagingClassProjection A ≫ map (MonoidHom.id G) f 0 =
      f.toModuleCatHom ≫ averagingClassProjection B := by
  apply (cancel_mono (H0Iso B).hom).1
  rw [Category.assoc, map_id_comp_H0Iso_hom, ← Category.assoc,
    averagingClassProjection_comp_H0Iso, Category.assoc,
    averagingClassProjection_comp_H0Iso]
  ext a
  apply Subtype.ext
  exact hom_averageMap f a

/-- **The averaging class projection is a coefficient natural transformation.**
The original forgetful functor \(A\mapsto A\) maps to the native \(A\mapsto H^0(G,A)\)
by the components \(p_A\).

Source: derived here. -/
def averagingClassProjectionNatTrans :
    forget₂ (Rep.{u} k G) (ModuleCat.{u} k) ⟶ functor k G 0 where
  app A := averagingClassProjection A
  naturality {A B} f := (averagingClassProjection_naturality f).symm

end groupCohomology
