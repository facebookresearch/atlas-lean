/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.SelectedComparison

/-!
# **Additive coefficients on injective models**

An additive functor $F$ acts on each chosen injective cocomplex and its
homotopy maps. Its singleton comparison gives an augmentation
$\iota_X^F:s(FX)\to F(P_X)$ with
$F(P(f))\circ\iota_X^F=\iota_Y^F\circ s(Ff)$.
Coefficient transformations retain this equation and intertwine the
comparisons of the two chosen resolution families.

The functor $s$ is the degree-zero complex, and $\iota_X:s(X)\to P_X$ is the augmentation. For
$f:X\to Y$, $m_P(f):P_X\to P_Y$ denotes its chosen descent. Put $\mathcal M_P(X)=[P_X]$ and
$\mathcal H_{P,F}^n(X)=H^n(FP_X)$. The raw identity-base comparison is $b_{P,Q,X}$; its homotopy and
mapped-cohomology comparisons are $\theta_{P,Q}$ and $\theta_{P,Q,F}^n$. The maps $c_{P,F}^n$ and
$c_{P,F}^{\mathrm h}$ denote ordinary right-derived and homotopy computation charts. Coefficient
transformations are $\tau:F\to G$ and $\sigma:G\to H$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uD vD

namespace CategoryTheory.InjectiveResolution.Selected

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (P Q : ∀ X : C, InjectiveResolution X)
variable (F : C ⥤ D) [F.Additive]

/-- **Coefficient models.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$\mathcal M_{P,F}(X)=[F(P_X)]$.

Source: derived here. -/
def coefficientModels : C ⥤ HomotopyCategory D (ComplexShape.up ℕ) :=
  models P ⋙ F.mapHomotopyCategory (ComplexShape.up ℕ)

/-- **Additive coefficient model functor.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$\mathcal M_{P,F}(f+g)=\mathcal M_{P,F}(f)+\mathcal M_{P,F}(g)$.

Source: derived here. -/
instance : (coefficientModels P F).Additive := by
  change (models P ⋙ F.mapHomotopyCategory (ComplexShape.up ℕ)).Additive
  infer_instance

@[simp]
theorem coefficientModels_obj (X : C) :
    (coefficientModels P F).obj X =
      (HomotopyCategory.quotient D (ComplexShape.up ℕ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (P X).cocomplex) := rfl

/-- **Coefficient models map.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$\mathcal M_{P,F}(f)=[F(m_P(f))]$.

Source: derived here. -/
@[simp]
theorem coefficientModels_map {X Y : C} (f : X ⟶ Y) :
    (coefficientModels P F).map f =
      (HomotopyCategory.quotient D (ComplexShape.up ℕ)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainMap P f)) :=
  Functor.mapHomotopyCategory_map F (cochainMap P f)

/-- **Coefficient models map of augmented.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive. The map
$\phi:P_X\to P_Y$ is augmented over $f:X\to Y$, so $\phi\iota_X=\iota_Ys(f)$.

$\mathcal M_{P,F}(f)=[F(\phi)]$.

Source: derived here. -/
theorem coefficientModels_map_of_augmented {X Y : C} {f : X ⟶ Y}
    (φ : InjectiveResolution.Hom (P X) (P Y) f) :
    (coefficientModels P F).map f =
      (HomotopyCategory.quotient D (ComplexShape.up ℕ)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) := by
  change (F.mapHomotopyCategory (ComplexShape.up ℕ)).map ((models P).map f) = _
  rw [models_map_of_augmented P φ]
  exact Functor.mapHomotopyCategory_map F φ.hom

/-- **Mapped augmentation.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$a_X^F:s(FX)\to F(P_X)$.

Source: derived here. -/
def mappedAugmentation (X : C) :
    (CochainComplex.single₀ D).obj (F.obj X) ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (P X).cocomplex :=
  (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).inv.app X ≫
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (P X).ι

/-- **Mapped augmentation naturality.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$F(m_P(f))a_X^F=a_Y^F s(Ff)$.

Source: derived here. -/
@[reassoc]
theorem mappedAugmentation_naturality {X Y : C} (f : X ⟶ Y) :
    (CochainComplex.single₀ D).map (F.map f) ≫ mappedAugmentation P F Y =
      mappedAugmentation P F X ≫
        (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainMap P f) := by
  let T := F.mapHomologicalComplex (ComplexShape.up ℕ)
  let χ := HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0
  have hχ : (CochainComplex.single₀ D).map (F.map f) ≫ χ.inv.app Y =
      χ.inv.app X ≫ T.map ((CochainComplex.single₀ C).map f) := by
    simpa only [Functor.comp_map] using χ.inv.naturality f
  change (CochainComplex.single₀ D).map (F.map f) ≫ (χ.inv.app Y ≫ T.map (P Y).ι) =
    (χ.inv.app X ≫ T.map (P X).ι) ≫ T.map (cochainMap P f)
  calc
    _ = ((CochainComplex.single₀ D).map (F.map f) ≫ χ.inv.app Y) ≫ T.map (P Y).ι :=
      (Category.assoc _ _ _).symm
    _ = (χ.inv.app X ≫ T.map ((CochainComplex.single₀ C).map f)) ≫ T.map (P Y).ι := by
      rw [hχ]
    _ = χ.inv.app X ≫ T.map ((CochainComplex.single₀ C).map f ≫ (P Y).ι) := by
      rw [Category.assoc, ← T.map_comp]
    _ = χ.inv.app X ≫ T.map ((P X).ι ≫ cochainMap P f) := by
      rw [← cochainMap_augmentation]
    _ = _ := by rw [T.map_comp, ← Category.assoc]

/-- **Coefficient comparison.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$\theta_{P,Q,F}:\mathcal M_{P,F}\cong\mathcal M_{Q,F}$.

Source: derived here. -/
def coefficientComparison : coefficientModels P F ≅ coefficientModels Q F :=
  Functor.isoWhiskerRight (comparison P Q) (F.mapHomotopyCategory (ComplexShape.up ℕ))

/-- **Coefficient comparison hom app.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$\theta_{P,Q,F,X}=[F(b_{P,Q,X})]$.

Source: derived here. -/
@[simp]
theorem coefficientComparison_hom_app (X : C) :
    (coefficientComparison P Q F).hom.app X =
      (HomotopyCategory.quotient D (ComplexShape.up ℕ)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (InjectiveResolution.desc (𝟙 X) (Q X) (P X))) := by
  change (F.mapHomotopyCategory (ComplexShape.up ℕ)).map
      ((HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (𝟙 X) (Q X) (P X))) = _
  exact Functor.mapHomotopyCategory_map F _

variable {F} {G H : C ⥤ D} [G.Additive] [H.Additive]

/-- **Coefficient map.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$\tau_P:\mathcal M_{P,F}\to\mathcal M_{P,G}$.

Source: derived here. -/
def coefficientMap (τ : F ⟶ G) : coefficientModels P F ⟶ coefficientModels P G :=
  Functor.whiskerLeft (models P) (τ.mapHomotopyCategory (ComplexShape.up ℕ))

/-- **Coefficient map app.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$\tau_{P,X}=[\tau(P_X)]$.

Source: derived here. -/
@[simp]
theorem coefficientMap_app (τ : F ⟶ G) (X : C) :
    (coefficientMap P τ).app X =
      (HomotopyCategory.quotient D (ComplexShape.up ℕ)).map
        ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X).cocomplex) := rfl

/-- **Mapped augmentation coefficient.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$\tau(P_X)a_X^F=a_X^G s(\tau_X)$.

Source: derived here. -/
@[reassoc]
theorem mappedAugmentation_coefficient (τ : F ⟶ G) (X : C) :
    (CochainComplex.single₀ D).map (τ.app X) ≫ mappedAugmentation P G X =
      mappedAugmentation P F X ≫
        (τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X).cocomplex := by
  let T := τ.mapHomologicalComplex (ComplexShape.up ℕ)
  let χF := HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0
  let χG := HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℕ) 0
  have hχ : χF.inv.app X ≫ T.app ((CochainComplex.single₀ C).obj X) =
      (CochainComplex.single₀ D).map (τ.app X) ≫ χG.inv.app X := by
    rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj τ
      (ComplexShape.up ℕ) 0 X, ← Category.assoc, (χF.app X).inv_hom_id, Category.id_comp]
  symm
  change (χF.inv.app X ≫ (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (P X).ι) ≫
      T.app (P X).cocomplex =
    (CochainComplex.single₀ D).map (τ.app X) ≫
      (χG.inv.app X ≫ (G.mapHomologicalComplex (ComplexShape.up ℕ)).map (P X).ι)
  calc
    _ = (χF.inv.app X ≫ T.app ((CochainComplex.single₀ C).obj X)) ≫
        (G.mapHomologicalComplex (ComplexShape.up ℕ)).map (P X).ι := by
      rw [Category.assoc, ← T.naturality (P X).ι, ← Category.assoc]
    _ = _ := by rw [hχ, Category.assoc]

/-- **Coefficient map naturality.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$\tau_{P,Y}\mathcal M_{P,F}(f)=\mathcal M_{P,G}(f)\tau_{P,X}$.

Source: derived here. -/
@[reassoc]
theorem coefficientMap_naturality (τ : F ⟶ G) {X Y : C} (f : X ⟶ Y) :
    (coefficientModels P F).map f ≫ (coefficientMap P τ).app Y =
      (coefficientMap P τ).app X ≫ (coefficientModels P G).map f :=
  (coefficientMap P τ).naturality f

/-- **Coefficient map id.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$(1_F)_P=1$.

Source: derived here. -/
@[simp]
theorem coefficientMap_id : coefficientMap P (𝟙 F) = 𝟙 (coefficientModels P F) := by
  apply NatTrans.ext
  intro X
  change ((𝟙 F).mapHomotopyCategory (ComplexShape.up ℕ)).app ((models P).obj X) = 𝟙 _
  simpa only [NatTrans.id_app] using
    congrArg (fun τ => τ.app ((models P).obj X))
      (NatTrans.mapHomotopyCategory_id (ComplexShape.up ℕ) F)

/-- **Coefficient map comp.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$(\sigma\tau)_P=\sigma_P\tau_P$.

Source: derived here. -/
theorem coefficientMap_comp (τ : F ⟶ G) (σ : G ⟶ H) :
    coefficientMap P (τ ≫ σ) = coefficientMap P τ ≫ coefficientMap P σ := by
  apply NatTrans.ext
  intro X
  change ((τ ≫ σ).mapHomotopyCategory (ComplexShape.up ℕ)).app ((models P).obj X) =
    (τ.mapHomotopyCategory (ComplexShape.up ℕ)).app ((models P).obj X) ≫
      (σ.mapHomotopyCategory (ComplexShape.up ℕ)).app ((models P).obj X)
  simpa only [NatTrans.comp_app] using
    congrArg (fun τ => τ.app ((models P).obj X))
      (NatTrans.mapHomotopyCategory_comp (ComplexShape.up ℕ) τ σ)

/-- **Coefficient comparison naturality.**
Let $C,D$ be abelian, $P,Q$ chosen injective families and $F,G,H:C\to D$ additive.

$\tau_Q\theta_F=\theta_G\tau_P$.

Source: derived here. -/
@[reassoc]
theorem coefficientComparison_naturality (τ : F ⟶ G) (X : C) :
    (coefficientComparison P Q F).hom.app X ≫ (coefficientMap Q τ).app X =
      (coefficientMap P τ).app X ≫ (coefficientComparison P Q G).hom.app X :=
  (τ.mapHomotopyCategory (ComplexShape.up ℕ)).naturality ((comparison P Q).hom.app X)

end CategoryTheory.InjectiveResolution.Selected
