/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedModelQuasiIsoPageTransport
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence.EdgeFiltration

/-!
# Transport of the restriction-kernel hypercohomology filtration

The filtration on `Hⁿ RF(K)` consists of kernels of the smart-truncation
restriction maps. Its morphisms are the kernel maps of the truncation squares,
and its graded morphisms are induced on their cokernels. The inclusion and
projection equations determine identity and composition laws for these maps.

An isomorphism of bounded-below derived objects therefore carries each of these
subobjects to the corresponding subobject. This is an equality of transported
subobjects, proved from the kernel maps and their inverse. It is compatible
with the spectral-sequence page isomorphisms, the limiting page, and the
horizontal and vertical edge morphisms. The limiting assertions retain an
explicit common lower bound, as required by their inverse page towers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "P" => F.rightDerivedFunctorPlus
local notation "HC" => DerivedCategory.Plus.homologyFunctor C
local notation "HD" => DerivedCategory.Plus.homologyFunctor D
local notation "Fil" => F.rightDerivedFunctorPlusFiltration
local notation "FM" => F.rightDerivedFunctorPlusFiltrationMap
local notation "Gr" => F.rightDerivedFunctorPlusGraded
local notation "GM" => F.rightDerivedFunctorPlusGradedMap
local notation "Inf" => F.rightDerivedFunctorPlusPageInfinity
local notation "IM" => F.rightDerivedFunctorPlusPageInfinityMap

variable {K L M N : DerivedCategory.Plus C}

/-- The kernel inclusion detects identity of the induced filtration map. -/
@[simp]
theorem boundedModelFiltrationMap_id (K : DerivedCategory.Plus C) (n p : ℤ) :
    FM (𝟙 K) n p = 𝟙 (Fil K n p : D) := by
  apply (cancel_mono (Fil K n p).arrow).1
  rw [F.rightDerivedFunctorPlusFiltrationMap_arrow, P.map_id, (HD n).map_id,
    Category.comp_id, Category.id_comp]

/-- The actual kernel maps compose, as follows from their inclusion squares. -/
@[reassoc, simp]
theorem boundedModelFiltrationMap_comp (f : K ⟶ L) (g : L ⟶ M) (n p : ℤ) :
    FM (f ≫ g) n p = FM f n p ≫ FM g n p := by
  apply (cancel_mono (Fil M n p).arrow).1
  simp only [Category.assoc, rightDerivedFunctorPlusFiltrationMap_arrow,
    rightDerivedFunctorPlusFiltrationMap_arrow_assoc, Functor.map_comp]

/-- Evaluation at a filtration step is a functor with the original kernel maps. -/
def boundedModelFiltrationFunctor (n p : ℤ) : DerivedCategory.Plus C ⥤ D where
  obj K := (Fil K n p : D)
  map f := FM f n p
  map_id K := F.boundedModelFiltrationMap_id K n p
  map_comp f g := F.boundedModelFiltrationMap_comp f g n p

/-- The actual graded map of the identity is detected by the cokernel projection. -/
@[simp]
theorem boundedModelGradedMap_id (K : DerivedCategory.Plus C) (n p : ℤ) :
    GM (𝟙 K) n p = 𝟙 (Gr K n p) := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE _ _
    (F.rightDerivedFunctorPlusFiltration_antitone K n
      (show p ≤ p + 1 by omega))))).1
  rw [F.rightDerivedFunctorPlusGradedMap_π, F.boundedModelFiltrationMap_id,
    Category.id_comp, Category.comp_id]

/-- The cokernel projections detect composition of the associated-graded maps. -/
@[reassoc, simp]
theorem boundedModelGradedMap_comp (f : K ⟶ L) (g : L ⟶ M) (n p : ℤ) :
    GM (f ≫ g) n p = GM f n p ≫ GM g n p := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE _ _
    (F.rightDerivedFunctorPlusFiltration_antitone K n
      (show p ≤ p + 1 by omega))))).1
  simp only [rightDerivedFunctorPlusGradedMap_π,
    rightDerivedFunctorPlusGradedMap_π_assoc, boundedModelFiltrationMap_comp,
    Category.assoc]

/-- The associated-graded functor uses the cokernel maps of the given filtration. -/
def boundedModelGradedFunctor (n p : ℤ) : DerivedCategory.Plus C ⥤ D where
  obj K := Gr K n p
  map f := GM f n p
  map_id K := F.boundedModelGradedMap_id K n p
  map_comp f g := F.boundedModelGradedMap_comp f g n p

/-- A commuting input square gives a commuting square on each filtration step. -/
@[reassoc]
theorem boundedModelFiltrationMap_square (f : K ⟶ L) (g : M ⟶ N)
    (a : K ⟶ M) (b : L ⟶ N) (h : f ≫ b = a ≫ g) (n p : ℤ) :
    FM f n p ≫ FM b n p = FM a n p ≫ FM g n p := by
  rw [← F.boundedModelFiltrationMap_comp, h, F.boundedModelFiltrationMap_comp]

/-- The same square holds on the associated graded. -/
@[reassoc]
theorem boundedModelGradedMap_square (f : K ⟶ L) (g : M ⟶ N)
    (a : K ⟶ M) (b : L ⟶ N) (h : f ≫ b = a ≫ g) (n p : ℤ) :
    GM f n p ≫ GM b n p = GM a n p ≫ GM g n p := by
  rw [← F.boundedModelGradedMap_comp, h, F.boundedModelGradedMap_comp]

/-- The kernel maps of an input isomorphism give an isomorphism of filtration steps. -/
def boundedModelFiltrationIso (e : K ≅ L) (n p : ℤ) :
    (Fil K n p : D) ≅ (Fil L n p : D) :=
  (F.boundedModelFiltrationFunctor n p).mapIso e

@[simp]
theorem boundedModelFiltrationIso_hom (e : K ≅ L) (n p : ℤ) :
    (F.boundedModelFiltrationIso e n p).hom = FM e.hom n p := rfl

@[simp]
theorem boundedModelFiltrationIso_inv (e : K ≅ L) (n p : ℤ) :
    (F.boundedModelFiltrationIso e n p).inv = FM e.inv n p := rfl

/-- Filtration transport retains the inclusion into the cohomology of `RF`. -/
@[reassoc]
theorem boundedModelFiltrationIso_arrow (e : K ≅ L) (n p : ℤ) :
    (F.boundedModelFiltrationIso e n p).hom ≫ (Fil L n p).arrow =
      (Fil K n p).arrow ≫ (HD n).map (P.map e.hom) :=
  F.rightDerivedFunctorPlusFiltrationMap_arrow e.hom n p

/-- Transport preserves the adjacent inclusions of the decreasing filtration. -/
@[reassoc]
theorem boundedModelFiltrationIso_ordered (e : K ≅ L) (n p : ℤ) :
    Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
        (show p ≤ p + 1 by omega)) ≫ (F.boundedModelFiltrationIso e n p).hom =
      (F.boundedModelFiltrationIso e n (p + 1)).hom ≫
        Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone L n
          (show p ≤ p + 1 by omega)) :=
  F.rightDerivedFunctorPlusFiltrationMap_ordered e.hom n p

/-- The transported subobject equals the target filtration step by its actual kernel isomorphism. -/
theorem boundedModelFiltration_map_eq (e : K ≅ L) (n p : ℤ) :
    (Subobject.map ((HD n).map (P.map e.hom))).obj (Fil K n p) = Fil L n p := by
  calc
    _ = (Subobject.map ((HD n).map (P.map e.hom))).obj
        (Subobject.mk (Fil K n p).arrow) := by rw [Subobject.mk_arrow]
    _ = Subobject.mk ((Fil K n p).arrow ≫ (HD n).map (P.map e.hom)) :=
      Subobject.map_mk _ _
    _ = _ := Subobject.mk_eq_of_comm _ (F.boundedModelFiltrationIso e n p)
      (F.boundedModelFiltrationIso_arrow e n p).symm

/-- The forward and backward filtration maps make an identity round trip. -/
@[simp]
theorem boundedModelFiltrationMap_hom_inv (e : K ≅ L) (n p : ℤ) :
    FM e.hom n p ≫ FM e.inv n p = 𝟙 (Fil K n p : D) :=
  (F.boundedModelFiltrationIso e n p).hom_inv_id

@[simp]
theorem boundedModelFiltrationMap_inv_hom (e : K ≅ L) (n p : ℤ) :
    FM e.inv n p ≫ FM e.hom n p = 𝟙 (Fil L n p : D) :=
  (F.boundedModelFiltrationIso e n p).inv_hom_id

/-- The induced isomorphism on the graded pieces uses the original cokernel maps. -/
def boundedModelGradedIso (e : K ≅ L) (n p : ℤ) : Gr K n p ≅ Gr L n p :=
  (F.boundedModelGradedFunctor n p).mapIso e

@[simp]
theorem boundedModelGradedIso_hom (e : K ≅ L) (n p : ℤ) :
    (F.boundedModelGradedIso e n p).hom = GM e.hom n p := rfl

@[simp]
theorem boundedModelGradedIso_inv (e : K ≅ L) (n p : ℤ) :
    (F.boundedModelGradedIso e n p).inv = GM e.inv n p := rfl

/-- The same forward and backward graded maps make an identity round trip. -/
@[simp]
theorem boundedModelGradedMap_hom_inv (e : K ≅ L) (n p : ℤ) :
    GM e.hom n p ≫ GM e.inv n p = 𝟙 (Gr K n p) :=
  (F.boundedModelGradedIso e n p).hom_inv_id

@[simp]
theorem boundedModelGradedMap_inv_hom (e : K ≅ L) (n p : ℤ) :
    GM e.inv n p ≫ GM e.hom n p = 𝟙 (Gr L n p) :=
  (F.boundedModelGradedIso e n p).inv_hom_id

/-- The limiting page map of the identity is the identity, detected by its graded chart. -/
@[simp]
theorem boundedModelInfinityMap_id (K : DerivedCategory.Plus C)
    (b : ℤ) [K.IsGE b] (p q : ℤ) :
    IM (𝟙 K) b p q = 𝟙 (Inf K b p q) := by
  apply (cancel_mono (F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q).hom).1
  rw [F.rightDerivedFunctorPlusPageInfinityGradedIso_naturality,
    F.boundedModelGradedMap_id, Category.comp_id, Category.id_comp]

/-- The limiting page maps compose because their actual graded maps compose. -/
@[reassoc, simp]
theorem boundedModelInfinityMap_comp (f : K ⟶ L) (g : L ⟶ M)
    (b : ℤ) [K.IsGE b] [L.IsGE b] [M.IsGE b] (p q : ℤ) :
    IM (f ≫ g) b p q = IM f b p q ≫ IM g b p q := by
  apply (cancel_mono (F.rightDerivedFunctorPlusPageInfinityGradedIso M b p q).hom).1
  simp only [Category.assoc, rightDerivedFunctorPlusPageInfinityGradedIso_naturality,
    rightDerivedFunctorPlusPageInfinityGradedIso_naturality_assoc,
    boundedModelGradedMap_comp]

/-- The limiting-page isomorphism is given by the forward and inverse page-tower maps. -/
def boundedModelInfinityIso (e : K ≅ L) (b : ℤ) [K.IsGE b] [L.IsGE b] (p q : ℤ) :
    Inf K b p q ≅ Inf L b p q where
  hom := IM e.hom b p q
  inv := IM e.inv b p q
  hom_inv_id := by
    rw [← F.boundedModelInfinityMap_comp, e.hom_inv_id, F.boundedModelInfinityMap_id]
  inv_hom_id := by
    rw [← F.boundedModelInfinityMap_comp, e.inv_hom_id, F.boundedModelInfinityMap_id]

/-- The limiting isomorphism agrees with the graded isomorphism through the convergence charts. -/
@[reassoc]
theorem boundedModelInfinityIso_graded (e : K ≅ L)
    (b : ℤ) [K.IsGE b] [L.IsGE b] (p q : ℤ) :
    (F.boundedModelInfinityIso e b p q).hom ≫
        (F.rightDerivedFunctorPlusPageInfinityGradedIso L b p q).hom =
      (F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q).hom ≫
        (F.boundedModelGradedIso e (p + q) p).hom :=
  F.rightDerivedFunctorPlusPageInfinityGradedIso_naturality e.hom b p q

/-- The stable finite-page isomorphism agrees with the same graded isomorphism. -/
@[reassoc]
theorem boundedModelPageIso_graded (e : K ≅ L)
    (b : ℤ) [K.IsGE b] [L.IsGE b] (r : ℤ) (hr : 2 ≤ r) (p q : ℤ)
    (hleft : q - r + 2 ≤ b) (hright : p < r) :
    (F.boundedModelPageComponentIso e r hr p q).hom ≫
        (F.rightDerivedFunctorPlusPageGradedIso L b r hr p q hleft hright).hom =
      (F.rightDerivedFunctorPlusPageGradedIso K b r hr p q hleft hright).hom ≫
        (F.boundedModelGradedIso e (p + q) p).hom :=
  F.rightDerivedFunctorPlusPageGradedIso_naturality e.hom b r hr p q hleft hright

/-- The limiting transport retains the literal projections to the inverse page tower. -/
@[reassoc]
theorem boundedModelInfinityIso_π (e : K ≅ L)
    (b : ℤ) [K.IsGE b] [L.IsGE b] (p q : ℤ) (k : ℕ) :
    letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
    letI := F.rightDerivedFunctorPlusPageTower_hasLimit L b p q
    (F.boundedModelInfinityIso e b p q).hom ≫
        limit.π (F.rightDerivedFunctorPlusPageTower L p q) (Opposite.op k) =
      limit.π (F.rightDerivedFunctorPlusPageTower K p q) (Opposite.op k) ≫
        (F.rightDerivedFunctorPlusSpectralSequencePageMap e.hom
          (rightDerivedFunctorPlusPageTowerStart p + k) (by
            have := le_max_left (2 : ℤ) (p + 1)
            dsimp [rightDerivedFunctorPlusPageTowerStart]
            omega)).f (p, q) :=
  F.rightDerivedFunctorPlusPageInfinityMap_π e.hom b p q k

/-- The horizontal edge is compatible with the forward model isomorphism. -/
@[reassoc]
theorem boundedModelHorizontalEdge_transport (e : K ≅ L)
    [K.IsGE 0] [L.IsGE 0] (n : ℕ) :
    (F.rightDerived n).map ((HC 0).map e.hom) ≫
        F.rightDerivedFunctorPlusHorizontalEdge n L =
      F.rightDerivedFunctorPlusHorizontalEdge n K ≫ (HD (n : ℤ)).map (P.map e.hom) :=
  F.rightDerivedFunctorPlusHorizontalEdge_naturality n e.hom

/-- The inverse model map gives the reverse horizontal-edge square. -/
@[reassoc]
theorem boundedModelHorizontalEdge_inverse (e : K ≅ L)
    [K.IsGE 0] [L.IsGE 0] (n : ℕ) :
    F.rightDerivedFunctorPlusHorizontalEdge n L ≫ (HD (n : ℤ)).map (P.map e.inv) =
      (F.rightDerived n).map ((HC 0).map e.inv) ≫
        F.rightDerivedFunctorPlusHorizontalEdge n K :=
  (F.rightDerivedFunctorPlusHorizontalEdge_naturality n e.inv).symm

/-- The vertical edge is compatible with the same forward cohomology isomorphism. -/
@[reassoc]
theorem boundedModelVerticalEdge_transport (e : K ≅ L) (n : ℤ) :
    (HD n).map (P.map e.hom) ≫ F.rightDerivedFunctorPlusVerticalEdge n L =
      F.rightDerivedFunctorPlusVerticalEdge n K ≫ F.map ((HC n).map e.hom) :=
  F.rightDerivedFunctorPlusVerticalEdge_naturality n e.hom

/-- The inverse model map gives the reverse vertical-edge square. -/
@[reassoc]
theorem boundedModelVerticalEdge_inverse (e : K ≅ L) (n : ℤ) :
    (HD n).map (P.map e.inv) ≫ F.rightDerivedFunctorPlusVerticalEdge n K =
      F.rightDerivedFunctorPlusVerticalEdge n L ≫ F.map ((HC n).map e.inv) :=
  F.rightDerivedFunctorPlusVerticalEdge_naturality n e.inv

end CategoryTheory.Functor
