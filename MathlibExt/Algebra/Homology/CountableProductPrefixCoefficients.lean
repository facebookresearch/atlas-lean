/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CountableProductTail
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# Original prefix kernels and coimages under coefficient diagrams

A diagram of original complexes in product coordinates induces the computed
finite-prefix diagram. The original projection is natural, so its native
kernel and coimage inherit the same coefficient maps and their composition.
The coimage-to-prefix comparison retains the original quotient projection.

Compatibility of the original complex maps with the product projections
gives the finite-prefix square. Kernel inclusions and coimage projections
then retain these original maps in every coefficient morphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uI uJ vJ

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I} {J : Type uJ} [Category.{vJ} J]
  (K : J ⥤ HomologicalComplex C c) (X : J ⥤ (I → ℕ → C))
  [∀ j i, HasProduct (X.obj j i)]
  (χ : ∀ j i, (K.obj j).X i ≅ ∏ᶜ X.obj j i)
  (b : ∀ j i l n, X.obj j i n ⟶ X.obj j l n)
  (a : ∀ j i l n, (k : Fin n) → X.obj j i k.val ⟶ X.obj j l n)
  (hrow : ∀ j i l n, (K.obj j).d i l ≫ (χ j l).hom ≫ Pi.π (X.obj j l) n =
    (χ j i).hom ≫ (Pi.π (X.obj j i) n ≫ b j i l n +
      ∑ k : Fin n, Pi.π (X.obj j i) k.val ≫ a j i l n k))
  (hcoeff : ∀ {j k} (f : j ⟶ k) i n,
    (K.map f).f i ≫ (χ k i).hom ≫ Pi.π (X.obj k i) n =
      (χ j i).hom ≫ Pi.π (X.obj j i) n ≫ X.map f i n)
  (N : ℕ) [∀ j i, HasProduct (fun k : Fin N => X.obj j i k.val)]

local notation "P" j => countableProductPrefix (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) N
local notation "p" j =>
  countableProductPrefixProjection (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) N
local notation "Q" j =>
  countableProductPrefixQuotientIso (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) N

include hcoeff

private theorem prefixCoefficientComponent_square {j k : J} (f : j ⟶ k) (i : I) :
    (K.map f).f i ≫ (p k).f i = (p j).f i ≫ Pi.map (fun n : Fin N => X.map f i n.val) := by
  apply Pi.hom_ext
  intro n
  simpa only [countableProductPrefixProjection_f, Pi.finitePrefixProjection, Category.assoc,
    Pi.map'_comp_π, Pi.map'_comp_π_assoc, Pi.map_π, Category.comp_id] using hcoeff f i n.val

/-- The actual finite prefixes carry the original compatible family coefficient maps. -/
def countableProductPrefixCoefficientFunctor : J ⥤ HomologicalComplex C c where
  obj j := P j
  map {j k} f :=
    { f := fun i => Pi.map (fun n : Fin N => X.map f i n.val)
      comm' := fun i l _ => by
        let ui := Pi.map (fun n : Fin N => X.map f i n.val)
        let ul := Pi.map (fun n : Fin N => X.map f l n.val)
        letI : Epi ((p j).f i) := by
          change Epi ((χ j i).hom ≫ Pi.finitePrefixProjection N (X.obj j i))
          infer_instance
        apply (cancel_epi ((p j).f i)).1
        change (p j).f i ≫ (ui ≫ (P k).d i l) = (p j).f i ≫ ((P j).d i l ≫ ul)
        calc
          _ = (K.map f).f i ≫ (p k).f i ≫ (P k).d i l := by
            rw [← Category.assoc, ← prefixCoefficientComponent_square, Category.assoc]
          _ = (K.map f).f i ≫ (K.obj k).d i l ≫ (p k).f l := by rw [(p k).comm i l]
          _ = (K.obj j).d i l ≫ (K.map f).f l ≫ (p k).f l := (K.map f).comm_assoc i l _
          _ = (K.obj j).d i l ≫ (p j).f l ≫ ul := by
            rw [prefixCoefficientComponent_square]
          _ = _ := ((p j).comm_assoc i l ul).symm }
  map_id j := by
    apply HomologicalComplex.hom_ext
    intro i
    change Pi.map (fun n : Fin N => X.map (𝟙 j) i n.val) = 𝟙 _
    rw [X.map_id]
    exact Pi.map_id
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro i
    change Pi.map (fun n : Fin N => X.map (f ≫ g) i n.val) =
      Pi.map (fun n : Fin N => X.map f i n.val) ≫ Pi.map (fun n : Fin N => X.map g i n.val)
    rw [X.map_comp]
    exact (Pi.map_comp_map _ _).symm

local notation "PF" => countableProductPrefixCoefficientFunctor K X χ b a hrow hcoeff N

/-- The original finite-prefix projections are natural under the actual coefficient maps. -/
def countableProductPrefixCoefficientProjection : K ⟶ PF where
  app j := p j
  naturality {j k} f := by
    apply HomologicalComplex.hom_ext
    intro i
    exact prefixCoefficientComponent_square K X χ b a hrow hcoeff N f i

local notation "πP" => countableProductPrefixCoefficientProjection K X χ b a hrow hcoeff N

/-- The original projection arrows form a coefficient functor, retaining both actual maps. -/
def countableProductPrefixCoefficientArrow : J ⥤ Arrow (HomologicalComplex C c) where
  obj j := Arrow.mk (p j)
  map f := Arrow.homMk (K.map f) (PF.map f) (πP.naturality f)
  map_id j := by
    apply Arrow.hom_ext
    · change K.map (𝟙 j) = 𝟙 _
      exact K.map_id j
    · change PF.map (𝟙 j) = 𝟙 _
      exact PF.map_id j
  map_comp f g := by
    apply Arrow.hom_ext
    · change K.map (f ≫ g) = K.map f ≫ K.map g
      exact K.map_comp f g
    · change PF.map (f ≫ g) = PF.map f ≫ PF.map g
      exact PF.map_comp f g

local notation "AF" => countableProductPrefixCoefficientArrow K X χ b a hrow hcoeff N

/-- The native kernels of the original projection inherit the same coefficient composition. -/
def countableProductTailCoefficientFunctor : J ⥤ HomologicalComplex C c := AF ⋙ ker

local notation "TF" => countableProductTailCoefficientFunctor K X χ b a hrow hcoeff N

/-- Every tail coefficient map retains the original kernel inclusion and ambient complex map. -/
@[reassoc]
theorem countableProductTailCoefficientFunctor_map_ι {j k : J} (f : j ⟶ k) :
    TF.map f ≫ kernel.ι (p k) = kernel.ι (p j) ≫ K.map f := by
  exact kernel.lift_ι _ _ _

/-- The original native tail inclusions form a natural transformation of coefficient diagrams. -/
def countableProductTailCoefficientInclusion : TF ⟶ K where
  app j := kernel.ι (p j)
  naturality f := countableProductTailCoefficientFunctor_map_ι K X χ b a hrow hcoeff N f

/-- The native coimages of the original projection inherit the same coefficient composition. -/
def countableProductCoimageCoefficientFunctor : J ⥤ HomologicalComplex C c := AF ⋙ Abelian.coim

local notation "CF" => countableProductCoimageCoefficientFunctor K X χ b a hrow hcoeff N

/-- Each coimage coefficient map retains the original quotient projection before comparison. -/
@[reassoc]
theorem countableProductCoimageCoefficientFunctor_map_π {j k : J} (f : j ⟶ k) :
    cokernel.π (kernel.ι (p j)) ≫ CF.map f = K.map f ≫ cokernel.π (kernel.ι (p k)) := by
  exact cokernel.π_desc _ _ _

/-- The original quotient projections form a natural transformation of coefficient diagrams. -/
def countableProductCoimageCoefficientProjection : K ⟶ CF where
  app j := cokernel.π (kernel.ι (p j))
  naturality f := (countableProductCoimageCoefficientFunctor_map_π K X χ b a hrow hcoeff N f).symm

/-- The actual coimage-to-prefix comparisons form a natural isomorphism of coefficient diagrams. -/
def countableProductCoimageCoefficientIso : CF ≅ PF :=
  NatIso.ofComponents (fun j => Q j) (fun {j k} f => by
    apply (cancel_epi (cokernel.π (kernel.ι (p j)))).1
    have hp := countableProductCoimageCoefficientFunctor_map_π K X χ b a hrow hcoeff N f
    have hj := countableProductPrefixQuotientIso_π_hom (K.obj j) (X.obj j)
      (χ j) (b j) (a j) (hrow j) N
    have hk := countableProductPrefixQuotientIso_π_hom (K.obj k) (X.obj k)
      (χ k) (b k) (a k) (hrow k) N
    calc
      _ = K.map f ≫ cokernel.π (kernel.ι (p k)) ≫ (Q k).hom := by
        rw [← Category.assoc, hp, Category.assoc]
      _ = K.map f ≫ p k := by rw [hk]
      _ = p j ≫ PF.map f := πP.naturality f
      _ = _ := by rw [← Category.assoc, hj])

/-- The natural comparison sends each original quotient projection to the same prefix projection. -/
theorem countableProductCoimageCoefficientProjection_comp :
    countableProductCoimageCoefficientProjection K X χ b a hrow hcoeff N ≫
        (countableProductCoimageCoefficientIso K X χ b a hrow hcoeff N).hom = πP := by
  apply NatTrans.ext
  funext j
  exact countableProductPrefixQuotientIso_π_hom (K.obj j) (X.obj j)
    (χ j) (b j) (a j) (hrow j) N

/-- Additive original coefficient maps induce additive finite-prefix maps. -/
instance countableProductPrefixCoefficientFunctor_additive [Preadditive J] [K.Additive] :
    PF.Additive where
  map_add {j k f g} := by
    apply (cancel_epi (p j)).1
    rw [← πP.naturality, K.map_add, Preadditive.add_comp, Preadditive.comp_add,
      πP.naturality, πP.naturality]

/-- The original kernel inclusion transfers additivity to all tail coefficient maps. -/
instance countableProductTailCoefficientFunctor_additive [Preadditive J] [K.Additive] :
    TF.Additive where
  map_add {j k f g} := by
    apply (cancel_mono (kernel.ι (p k))).1
    simp only [Preadditive.add_comp, countableProductTailCoefficientFunctor_map_ι,
      K.map_add, Preadditive.comp_add]

/-- The original quotient projection transfers additivity to all coimage coefficient maps. -/
instance countableProductCoimageCoefficientFunctor_additive [Preadditive J] [K.Additive] :
    CF.Additive where
  map_add {j k f g} := by
    apply (cancel_epi (cokernel.π (kernel.ι (p j)))).1
    simp only [Preadditive.comp_add, countableProductCoimageCoefficientFunctor_map_π,
      K.map_add, Preadditive.add_comp]

end HomologicalComplex
