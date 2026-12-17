/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.Additive
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomH0ExactFaithful

/-!
# **The original regular-Hom coefficient model on arbitrary complexes**

For any complex shape \(c\) and actual coefficient complex \(K\), the regular-Hom
degree-zero reader gives the complex isomorphism
\(H^0(G,\operatorname{Hom}_k(k[G],K))\cong\mathrm{forget}_k(K)\).
Its degree-\(i\) component is the original reader for \(K_i\), its inverse uses the
original regular-generator class, and it is natural in every complex morphism.
The resulting ordinary homology comparison uses the existing homology functor.
No boundedness or supplied complex isomorphism is involved.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace groupCohomology

universe u v
variable {k G : Type u} [CommRing k] [Group G]
  {ι : Type v} {c : ComplexShape ι}

/-- **The original regular-Hom model is an actual complex isomorphism.**
For every \(K\), the existing coefficient NatIso yields
\(H^0(G,\operatorname{Hom}_k(k[G],K))\cong\mathrm{forget}_k(K)\) in the given shape \(c\).

Source: derived here. -/
def regularHomH0ComplexIso (K : HomologicalComplex (Rep.{u} k G) c) :
    ((regularHomH0Functor (k := k) (G := G)).mapHomologicalComplex c).obj K ≅
      ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex c).obj K :=
  ((regularHomH0NatIso (k := k) (G := G)).mapHomologicalComplex c).app K

/-- **The model's forward component is the actual coefficient reader.**
At each \(i\), the complex map is \(e_{K_i}:H^0(G,\operatorname{Hom}(k[G],K_i))\to K_i\).

Source: derived here. -/
theorem regularHomH0ComplexIso_hom_f (K : HomologicalComplex (Rep.{u} k G) c) (i : ι) :
    (regularHomH0ComplexIso K).hom.f i = (regularHomH0Iso (K.X i)).hom := rfl

/-- **The model's inverse component is the original regular-generator class.**
At each \(i\), the inverse sends \(a\in K_i\) to the original class \([g]\mapsto g a\).

Source: derived here. -/
theorem regularHomH0ComplexIso_inv_f (K : HomologicalComplex (Rep.{u} k G) c) (i : ι) :
    (regularHomH0ComplexIso K).inv.f i = (regularHomH0Iso (K.X i)).inv := rfl

/-- **The actual complex model commutes with every coefficient complex morphism.**
For \(f:K\to L\), mapping \(f\) then reading \(L\) equals reading \(K\) then forgetting \(f\).

Source: derived here. -/
@[reassoc]
theorem regularHomH0ComplexIso_naturality
    {K L : HomologicalComplex (Rep.{u} k G) c} (f : K ⟶ L) :
    ((regularHomH0Functor (k := k) (G := G)).mapHomologicalComplex c).map f ≫
        (regularHomH0ComplexIso L).hom = (regularHomH0ComplexIso K).hom ≫
      ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex c).map f :=
  ((regularHomH0NatIso (k := k) (G := G)).mapHomologicalComplex c).hom.naturality f

/-- **The actual complex model gives the original ordinary homology comparison.**
At each \(i\), its existing complex Iso induces
\(H_i(H^0(G,\operatorname{Hom}(k[G],K)))\cong H_i(\mathrm{forget}_kK)\).

Source: derived here. -/
def regularHomH0ComplexHomologyIso (K : HomologicalComplex (Rep.{u} k G) c) (i : ι) :
    (((regularHomH0Functor (k := k) (G := G)).mapHomologicalComplex c).obj K).homology i ≅
      (((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex c).obj K).homology i :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) c i).mapIso (regularHomH0ComplexIso K)

end groupCohomology
