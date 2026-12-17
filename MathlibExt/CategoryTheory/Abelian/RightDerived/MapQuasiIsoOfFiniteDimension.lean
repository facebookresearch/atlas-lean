/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Additive
public import MathlibExt.CategoryTheory.Abelian.RightDerived.MapAcyclicOfFiniteDimension

/-!
# Acyclic terms for unbounded derived comparisons

Let \(F:C\to D\) be additive between abelian categories with injective
resolutions in \(C\). The actual functor \(R^mF\) is additive. If its images
of \(X,Y\) are zero objects, its image of the finite biproduct \(X\oplus Y\)
is a zero object: apply the functor to the original identity decomposition
through the two projections and inclusions.

This gives the acyclic-object closure needed for the actual terms of a
cochain mapping cone. The calculation is degreewise and places no lower
or upper bound on the two original complexes. All object and morphism
universes of the source and target categories are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

private theorem isZero_rightDerived_biprod (F : C ⥤ D) [F.Additive]
    (m : ℕ) (X Y : C) (hX : IsZero ((F.rightDerived m).obj X))
    (hY : IsZero ((F.rightDerived m).obj Y)) :
    IsZero ((F.rightDerived m).obj (X ⊞ Y)) := by
  let G := F.rightDerived m
  letI : G.Additive := CategoryTheory.rightDerived_additive F m
  have hfst : G.map (biprod.fst : X ⊞ Y ⟶ X) = 0 := hX.eq_of_tgt _ _
  have hsnd : G.map (biprod.snd : X ⊞ Y ⟶ Y) = 0 := hY.eq_of_tgt _ _
  have hid : 𝟙 (G.obj (X ⊞ Y)) = 0 := by
    calc
      𝟙 (G.obj (X ⊞ Y)) = G.map (𝟙 (X ⊞ Y)) := (G.map_id _).symm
      _ = G.map ((biprod.fst : X ⊞ Y ⟶ X) ≫ biprod.inl +
          (biprod.snd : X ⊞ Y ⟶ Y) ≫ biprod.inr) := by rw [biprod.total]
      _ = G.map (biprod.fst : X ⊞ Y ⟶ X) ≫ G.map biprod.inl +
          G.map (biprod.snd : X ⊞ Y ⟶ Y) ≫ G.map biprod.inr := by
        rw [G.map_add, G.map_comp, G.map_comp]
      _ = 0 := by rw [hfst, hsnd, zero_comp, zero_comp, zero_add]
  exact IsZero.of_epi_eq_zero (𝟙 (G.obj (X ⊞ Y))) hid

end CategoryTheory.Functor

universe wC wD

open HomologicalComplex

namespace CategoryTheory.Functor

private theorem quasiIso_iff_mappingCone_acyclic
    {A : Type uC} [Category.{vC} A] [Abelian A]
    {K L : CochainComplex A ℤ} (φ : K ⟶ L)
    [HomologicalComplex.HasHomotopyCofiber φ] :
    QuasiIso φ ↔ (CochainComplex.mappingCone φ).Acyclic := by
  calc
    QuasiIso φ ↔ HomologicalComplex.quasiIso A (ComplexShape.up ℤ) φ :=
      (HomologicalComplex.mem_quasiIso_iff φ).symm
    _ ↔ HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map φ) :=
      (HomotopyCategory.quotient_map_mem_quasiIso_iff φ).symm
    _ ↔ (HomotopyCategory.subcategoryAcyclic A).trW
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map φ) := by
      rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic A]
    _ ↔ HomotopyCategory.subcategoryAcyclic A
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj
          (CochainComplex.mappingCone φ)) := by
      exact (HomotopyCategory.subcategoryAcyclic A).trW_iff_of_distinguished
        (CochainComplex.mappingCone.triangleh φ)
        (HomotopyCategory.mappingCone_triangleh_distinguished φ)
    _ ↔ (CochainComplex.mappingCone φ).Acyclic :=
      HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic
        (CochainComplex.mappingCone φ)

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C] [EnoughInjectives C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

/-- **Actual quasi-isomorphisms between acyclic-term complexes are preserved.**
Let \(\varphi:K\to L\) be a quasi-isomorphism of cochain complexes indexed
by every integer. If every term of \(K,L\) is \(F\)-acyclic and \(F\) has
finite derived dimension, then the original mapped comparison \(F(\varphi)\)
is a quasi-isomorphism. The proof uses the actual mapping cone, whose term in
degree \(i\) is \(K^{i+1}\oplus L^i\), and the canonical additive cone comparison.

**Hypotheses.** \(C,D\) are abelian with the stated native resolution and
derived-category models, and \(F:C\to D\) is additive and preserves finite
limits. For every object \(X\), the derived images \(R^mF(X)\) vanish for
\(m>d\), with a fixed finite \(d\). All positive derived images of each term
of \(K,L\) vanish. No lower or upper term bound is imposed. The source/target
cofibers are constructed from their actual binary biproducts; no cone or
comparison isomorphism is assumed.

Source: derived here. -/
theorem map_quasiIso_of_finiteCohomologicalDimension (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (d : ℕ)
    (hDim : ∀ (X : C) (m : ℕ), d < m → IsZero ((F.rightDerived m).obj X))
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (hφ : QuasiIso φ)
    (hKTerms : ∀ (i : ℤ) (m : ℕ),
      IsZero ((F.rightDerived (m + 1)).obj (K.X i)))
    (hLTerms : ∀ (i : ℤ) (m : ℕ),
      IsZero ((F.rightDerived (m + 1)).obj (L.X i))) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  letI : HomologicalComplex.HasHomotopyCofiber φ :=
    { hasBinaryBiproduct := fun i j hij => inferInstance }
  let M := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let ψ := M.map φ
  letI : HomologicalComplex.HasHomotopyCofiber ψ :=
    { hasBinaryBiproduct := fun i j hij => inferInstance }
  let Q := CochainComplex.mappingCone φ
  have hQ : Q.Acyclic := (quasiIso_iff_mappingCone_acyclic φ).mp hφ
  have hQTerms : ∀ (i : ℤ) (m : ℕ),
      IsZero ((F.rightDerived (m + 1)).obj (Q.X i)) := by
    intro i m
    let e : Q.X i ≅ K.X (i + 1) ⊞ L.X i :=
      HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) rfl
    have hz : IsZero ((F.rightDerived (m + 1)).obj (K.X (i + 1) ⊞ L.X i)) :=
      isZero_rightDerived_biprod F (m + 1) (K.X (i + 1)) (L.X i)
        (hKTerms (i + 1) m) (hLTerms i m)
    exact ((F.rightDerived (m + 1)).mapIso e).isZero_iff.mpr hz
  have hMQ : (M.obj Q).Acyclic :=
    map_acyclic_of_finiteCohomologicalDimension F d hDim Q hQ hQTerms
  let eCone : M.obj Q ≅ CochainComplex.mappingCone ψ :=
    CochainComplex.mappingCone.mapHomologicalComplexIso φ F
  have hTargetCone : (CochainComplex.mappingCone ψ).Acyclic := by
    intro i
    exact (hMQ i).of_iso eCone
  exact (quasiIso_iff_mappingCone_acyclic ψ).mpr hTargetCone

end CategoryTheory.Functor
