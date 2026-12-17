/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import MathlibExt.Algebra.Homology.HomotopyCoefficientCoherence

/-!
# All-degree Hom-complex coefficient naturality across additive functors

A native cochain in the source category maps to a native cochain in the target
category. An arbitrary coefficient transformation intertwines its two images
by the original degree-zero coefficient arrows. The induced additive group maps
retain the separate source and target hom universes; no common-carrier object or
comparison isomorphism is assumed. Native differential and composition mapping
are reused.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
    {D : Type uD} [Category.{vD} D] [Preadditive D]
    {E : Type uE} [Category.{vE} E] [Preadditive E]
    {K L M : CochainComplex C ℤ} {n : ℤ}

namespace Cochain

/-- **The native cochain map as an additive group homomorphism.**

For additive \(\Phi:C\to D\), the component sends every \(x_{pq}\) to
\(\Phi(x_{pq})\). The source and target hom universes remain independent.

Source: derived here.
-/
def functorMapAddHom (Φ : C ⥤ D) [Φ.Additive] (K L : CochainComplex C ℤ) (n : ℤ) :
    Cochain K L n →+
      Cochain ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
        ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun x := x.map Φ
  map_zero' := Cochain.map_zero (Φ := Φ) (K := K) (L := L) (n := n)
  map_add' x y := Cochain.map_add (Φ := Φ) x y

/-- **Identity functors retain the actual cochain.**

Every original component is unchanged in every integer degree.

Source: derived here.
-/
theorem map_identity (x : Cochain K L n) : x.map (𝟭 C) = x := by
  ext p q hpq
  rfl

/-- **Composed additive functors retain the same actual cochain.**

Both values have components \(\Psi(\Phi(x_{pq}))\), without identifying category
or hom universes.

Source: derived here.
-/
theorem map_composition (Φ : C ⥤ D) (Ψ : D ⥤ E) [Φ.Additive] [Ψ.Additive]
    (x : Cochain K L n) : x.map (Φ ⋙ Ψ) = (x.map Φ).map Ψ := by
  ext p q hpq
  rfl

/-- **Arbitrary coefficient transformations intertwine every native cochain degree.**

For additive \(F,G:C\to D\), \(\eta:F\to G\), and \(x\) of degree \(n\),
\(F(x)\) followed by \(\eta_L\) equals \(\eta_K\) followed by \(G(x)\).
Both coefficient arrows have degree zero; no sign or invertibility assumption
is inserted.

Source: derived here.
-/
theorem map_coefficient_naturality {F G : C ⥤ D} [F.Additive] [G.Additive]
    (η : F ⟶ G) (x : Cochain K L n) :
    (x.map F).comp
        (Cochain.ofHom ((NatTrans.mapHomologicalComplex η (.up ℤ)).app L)) (add_zero n) =
      (Cochain.ofHom ((NatTrans.mapHomologicalComplex η (.up ℤ)).app K)).comp
        (x.map G) (zero_add n) := by
  ext p q hpq
  rw [comp_zero_cochain_v, zero_cochain_comp_v, map_v, map_v,
    Cochain.ofHom_v, Cochain.ofHom_v]
  exact η.naturality (x.v p q hpq)

/-- **The entire additive cochain-map family has the coefficient square.**

The equality holds as additive group homomorphisms in each degree, with the
original contravariant/covariant order. It is not a categorical cochain map
between falsely identified hom-universe categories.

Source: derived here.
-/
theorem functorMapAddHom_coefficient_naturality
    {F G : C ⥤ D} [F.Additive] [G.Additive] (η : F ⟶ G) :
    (fun x : Cochain K L n =>
      (functorMapAddHom F K L n x).comp
        (Cochain.ofHom ((NatTrans.mapHomologicalComplex η (.up ℤ)).app L)) (add_zero n)) =
      (fun x : Cochain K L n =>
        (Cochain.ofHom ((NatTrans.mapHomologicalComplex η (.up ℤ)).app K)).comp
          (functorMapAddHom G K L n x) (zero_add n)) := by
  funext x
  exact map_coefficient_naturality η x

/-- **Actual homotopy cochains commute with additive functor mapping.**

The degree-minus-one cochain of the mapped native homotopy has exactly the
mapped original components.

Source: derived here.
-/
theorem map_ofHomotopy (Φ : C ⥤ D) [Φ.Additive] {f g : K ⟶ L}
    (h : Homotopy f g) :
    (Cochain.ofHomotopy h).map Φ = Cochain.ofHomotopy (Φ.mapHomotopy h) := by
  ext p q hpq
  rfl

end Cochain

namespace Cocycle

/-- **An additive functor maps the actual native cocycle.**

Its representative is the native mapped cochain; native differential mapping
proves closedness in the same integer degree.

Source: derived here.
-/
def functorMap (Φ : C ⥤ D) [Φ.Additive] (x : Cocycle K L n) :
    Cocycle ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n :=
  Cocycle.mk (x.1.map Φ) (n + 1) rfl (by
    rw [δ_map, Cocycle.δ_eq_zero, Cochain.map_zero])

/-- **The mapped cocycle retains the actual mapped representative.**

No replacement cocycle or model is chosen.

Source: derived here.
-/
@[simp]
theorem functorMap_cochain (Φ : C ⥤ D) [Φ.Additive] (x : Cocycle K L n) :
    (functorMap Φ x).1 = x.1.map Φ := rfl

/-- **The cocycle functor map is additive.**

It is the same native cochain map with its proved closedness property.

Source: derived here.
-/
def functorMapAddHom (Φ : C ⥤ D) [Φ.Additive] (K L : CochainComplex C ℤ) (n : ℤ) :
    Cocycle K L n →+
      Cocycle ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
        ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun := functorMap Φ
  map_zero' := by
    apply Subtype.ext
    exact Cochain.map_zero (Φ := Φ) (K := K) (L := L) (n := n)
  map_add' x y := by
    apply Subtype.ext
    exact Cochain.map_add (Φ := Φ) x.1 y.1

/-- **Arbitrary coefficient transformations intertwine native cocycles.**

The two composites are the native pre/post compositions of the same mapped
cocycles with the original coefficient arrows.

Source: derived here.
-/
theorem functorMap_coefficient_naturality
    {F G : C ⥤ D} [F.Additive] [G.Additive] (η : F ⟶ G) (x : Cocycle K L n) :
    (functorMap F x).postcomp ((NatTrans.mapHomologicalComplex η (.up ℤ)).app L) =
      (functorMap G x).precomp ((NatTrans.mapHomologicalComplex η (.up ℤ)).app K) := by
  apply Subtype.ext
  exact Cochain.map_coefficient_naturality η x.1

/-- **Native mapped cocycles retain the original coboundary witnesses.**

If \(x=\delta z\), its mapped representative is \(\delta(\Phi z)\).
No vanishing hypothesis or replacement resolution is introduced.

Source: derived here.
-/
theorem functorMap_mem_coboundaries (Φ : C ⥤ D) [Φ.Additive]
    (x : Cocycle K L n) (hx : x ∈ coboundaries K L n) :
    functorMap Φ x ∈
      coboundaries ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
        ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n := by
  obtain ⟨z, hz⟩ := (mem_coboundaries_iff x (n - 1) (by omega)).1 hx
  apply (mem_coboundaries_iff (functorMap Φ x) (n - 1) (by omega)).2
  refine ⟨z.map Φ, ?_⟩
  rw [δ_map, hz]
  rfl

end Cocycle

end CochainComplex.HomComplex

