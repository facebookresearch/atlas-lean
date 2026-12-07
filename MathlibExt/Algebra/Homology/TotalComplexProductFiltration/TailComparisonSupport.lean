/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexProductFiltration
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Maps and diagonal support of product-total tails

A map of bicomplexes induces a map of the same second-coordinate product
tails, and its square with the inclusions into the complete totals commutes.
The construction uses the given diagonal products, via the quotient totals
in the opposite category.

Two elementary support statements control the cohomology maps of a tail.
If the first-coordinate lower bound plus the tail cutoff exceeds a total
degree, the corresponding total object is zero. If all diagonal entries
removed by a tail cutoff are zero, the tail inclusion is an isomorphism in
that degree. A first-coordinate upper bound gives this in two consecutive
degrees and hence gives an epimorphism on cohomology. These statements use
only the actual diagonal coordinates and the kernel/cokernel definition of
cohomology, without convergence or exactness of products.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- An isomorphism in one cochain degree and a monomorphism in the next give an
epimorphism on cohomology, through the actual cycles map. -/
theorem homologyMap_epi_of_isIso_f_of_mono_next
    {K L : CochainComplex D ℤ} (f : K ⟶ L) (n : ℤ)
    [IsIso (f.f n)] [Mono (f.f (n + 1))] : Epi (homologyMap f n) := by
  let φ := (HomologicalComplex.shortComplexFunctor D (.up ℤ) n).map f
  haveI : IsIso φ.τ₂ := by change IsIso (f.f n); infer_instance
  haveI : Mono φ.τ₃ := by
    change Mono (f.f ((ComplexShape.up ℤ).next n))
    rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel n (n + 1) by rfl)]
    infer_instance
  change Epi (ShortComplex.homologyMap φ)
  infer_instance

end CochainComplex

namespace HomologicalComplex₂

section RawTotals

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (.down ℤ) (.down ℤ))
  [K.HasTotal (.down ℤ)]

local instance (a : ℤ) : (K.secondQuotient a).HasTotal (.down ℤ) :=
  K.secondQuotient_hasTotal a

/-- A section of a quotient-total projection on a fixed diagonal. It uses the
unchanged coordinates that survive the cutoff. -/
def secondQuotientTotalDegreeSection (a n : ℤ) :
    ((K.secondQuotient a).total (.down ℤ)).X n ⟶ (K.total (.down ℤ)).X n :=
  (K.secondQuotient a).totalDesc (fun q r h =>
    if hr : a ≤ r then
      (quotientBelowXIso (K.X q) a r hr).hom ≫ K.ιTotal (.down ℤ) q r n h
    else 0)

/-- On each surviving coordinate, the section is its original total inclusion. -/
@[reassoc]
theorem secondQuotientTotalDegreeSection_ι (a n q r : ℤ) (hr : a ≤ r)
    (h : q + r = n) :
    (K.secondQuotient a).ιTotal (.down ℤ) q r n h ≫
        K.secondQuotientTotalDegreeSection a n =
      (quotientBelowXIso (K.X q) a r hr).hom ≫ K.ιTotal (.down ℤ) q r n h := by
  simp only [secondQuotientTotalDegreeSection, ι_totalDesc, dif_pos hr]

/-- The quotient-total projection followed by the coordinate section is the identity
when every removed entry on that diagonal is zero. -/
theorem secondQuotientTotalDegreeProjection_section (a n : ℤ)
    (hzero : ∀ q r : ℤ, q + r = n → r < a → IsZero ((K.X q).X r)) :
    (total.map (K.secondQuotientProjection a) (.down ℤ)).f n ≫
        K.secondQuotientTotalDegreeSection a n = 𝟙 _ := by
  apply total.hom_ext
  intro q r h
  by_cases hr : a ≤ r
  · rw [← Category.assoc, ιTotal_map, Category.assoc,
      K.secondQuotientTotalDegreeSection_ι a n q r hr h]
    change ((K.X q).πStupidTrunc (quotientBelowEmbedding a)).f r ≫
      (quotientBelowXIso (K.X q) a r hr).hom ≫ K.ιTotal (.down ℤ) q r n h = _
    rw [quotientBelowProjection_f (K.X q) a r hr]
    simp only [Iso.inv_hom_id_assoc, Category.comp_id]
  · exact (hzero q r h (by omega)).eq_of_src _ _

/-- The section followed by the quotient-total projection is always the identity. -/
theorem secondQuotientTotalDegreeSection_projection (a n : ℤ) :
    K.secondQuotientTotalDegreeSection a n ≫
        (total.map (K.secondQuotientProjection a) (.down ℤ)).f n = 𝟙 _ := by
  apply total.hom_ext
  intro q r h
  by_cases hr : a ≤ r
  · rw [← Category.assoc, K.secondQuotientTotalDegreeSection_ι a n q r hr h,
      Category.assoc, ιTotal_map]
    change (quotientBelowXIso (K.X q) a r hr).hom ≫
      ((K.secondQuotientProjection a).f q).f r ≫
        (K.secondQuotient a).ιTotal (.down ℤ) q r n h = _
    rw [quotientBelowProjection_f (K.X q) a r hr]
    simp only [Iso.hom_inv_id_assoc, Category.comp_id]
  · exact (isZero_quotientBelow_X (K.X q) a r (by omega)).eq_of_src _ _

/-- No nonzero diagonal entry is removed, so the actual total projection is invertible. -/
def secondQuotientTotalDegreeIso (a n : ℤ)
    (hzero : ∀ q r : ℤ, q + r = n → r < a → IsZero ((K.X q).X r)) :
    (K.total (.down ℤ)).X n ≅ ((K.secondQuotient a).total (.down ℤ)).X n where
  hom := (total.map (K.secondQuotientProjection a) (.down ℤ)).f n
  inv := K.secondQuotientTotalDegreeSection a n
  hom_inv_id := K.secondQuotientTotalDegreeProjection_section a n hzero
  inv_hom_id := K.secondQuotientTotalDegreeSection_projection a n

/-- A tail total in an empty diagonal is zero. -/
theorem isZero_secondQuotientTotal_X_of_lower_bound
    (b a n : ℤ) (hb : ∀ q r : ℤ, q < b → IsZero ((K.X q).X r))
    (hn : n < b + a) : IsZero (((K.secondQuotient a).total (.down ℤ)).X n) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply total.hom_ext
  intro q r h
  have hz : IsZero (((K.secondQuotient a).X q).X r) := by
    by_cases hr : a ≤ r
    · exact ((quotientBelowXIso (K.X q) a r hr).isZero_iff).2 (hb q r (by omega))
    · exact isZero_quotientBelow_X (K.X q) a r (by omega)
  exact hz.eq_of_src _ _

end RawTotals

section ProductTails

variable {D : Type u} [Category.{v} D] [Abelian D]
  {K L M : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)] [M.HasTotal (.down ℤ)]

local instance (a : ℤ) : (K.secondQuotient a).HasTotal (.down ℤ) :=
  K.secondQuotient_hasTotal a
local instance (a : ℤ) : (L.secondQuotient a).HasTotal (.down ℤ) :=
  L.secondQuotient_hasTotal a
local instance (a : ℤ) : (M.secondQuotient a).HasTotal (.down ℤ) :=
  M.secondQuotient_hasTotal a

/-- The original opposite-direction bicomplex map induces the cochain product-total map. -/
def productTotalMapOfHom (w : L ⟶ K) : K.productTotal ⟶ L.productTotal :=
  (HomologicalComplex.unopFunctor D (.down ℤ)).map (total.map w (.down ℤ)).op

/-- Apply the same bicomplex map to the actual second-coordinate quotient before totalization. -/
def productTotalTailMapOfHom (w : L ⟶ K) (a : ℤ) :
    K.productTotalTail a ⟶ L.productTotalTail a :=
  (HomologicalComplex.unopFunctor D (.down ℤ)).map
    (total.map (((quotientBelowFunctor (C := Dᵒᵖ) a).mapHomologicalComplex
      (.down ℤ)).map w) (.down ℤ)).op

/-- The tail map and total map form the square of the original quotient projections. -/
@[reassoc]
theorem productTotalTailMapOfHom_toTotal (w : L ⟶ K) (a : ℤ) :
    productTotalTailMapOfHom w a ≫ L.productTotalTailToTotal a =
      K.productTotalTailToTotal a ≫ productTotalMapOfHom w := by
  let π := ((quotientBelowEmbedding a).πStupidTruncNatTrans Dᵒᵖ).
    mapHomologicalComplex (.down ℤ)
  have h : w ≫ K.secondQuotientProjection a =
      L.secondQuotientProjection a ≫
        ((quotientBelowFunctor (C := Dᵒᵖ) a).mapHomologicalComplex (.down ℤ)).map w :=
    π.naturality w
  dsimp only [productTotalTailMapOfHom, productTotalMapOfHom, productTotalTailToTotal]
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    ← total.map_comp, ← total.map_comp, h]

/-- Identity bicomplex maps give identity tail maps. -/
@[simp]
theorem productTotalTailMapOfHom_id (a : ℤ) :
    productTotalTailMapOfHom (𝟙 K) a = 𝟙 (K.productTotalTail a) := by
  simp [productTotalTailMapOfHom]

/-- Composable bicomplex maps give the composition of the same product-tail maps. -/
@[reassoc]
theorem productTotalTailMapOfHom_comp (w : L ⟶ K) (z : M ⟶ L) (a : ℤ) :
    productTotalTailMapOfHom (z ≫ w) a =
      productTotalTailMapOfHom w a ≫ productTotalTailMapOfHom z a := by
  simp only [productTotalTailMapOfHom, Functor.map_comp, total.map_comp,
    op_comp]

/-- First-coordinate lower support and the resolution tail cutoff give a zero cochain term. -/
theorem isZero_productTotalTail_X_of_lower_bound
    (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
    (b a n : ℤ) (hb : ∀ q r : ℤ, q < b → IsZero ((K.X q).X r))
    (hn : n < b + a) : IsZero ((K.productTotalTail a).X n) :=
  (K.isZero_secondQuotientTotal_X_of_lower_bound b a n hb hn).unop

/-- The corresponding product-tail cohomology object is zero. -/
theorem isZero_productTotalTail_homology_of_lower_bound
    (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
    (b a n : ℤ) (hb : ∀ q r : ℤ, q < b → IsZero ((K.X q).X r))
    (hn : n < b + a) : IsZero ((K.productTotalTail a).homology n) :=
  (HomologicalComplex.ExactAt.of_isZero
    (K.isZero_productTotalTail_X_of_lower_bound b a n hb hn)).isZero_homology

/-- The actual tail inclusion is invertible on a diagonal if its removed entries are zero. -/
theorem productTotalTailToTotal_f_isIso
    (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
    (a n : ℤ)
    (hzero : ∀ q r : ℤ, q + r = n → r < a → IsZero ((K.X q).X r)) :
    IsIso ((K.productTotalTailToTotal a).f n) := by
  letI := (K.secondQuotientTotalDegreeIso a n hzero).isIso_hom
  change IsIso ((total.map (K.secondQuotientProjection a) (.down ℤ)).f n).unop
  infer_instance

/-- First-coordinate upper support makes the tail inclusion invertible in every
degree at least the upper bound plus the tail cutoff. -/
theorem productTotalTailToTotal_f_isIso_of_upper_bound
    (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
    (b a n : ℤ) (hb : ∀ q r : ℤ, b < q → IsZero ((K.X q).X r))
    (hn : b + a ≤ n) : IsIso ((K.productTotalTailToTotal a).f n) :=
  K.productTotalTailToTotal_f_isIso a n (fun q r h hr => hb q r (by omega))

/-- The same support condition gives an epimorphism on cohomology, including the
boundary degree where the cochain map need not be a quasi-isomorphism. -/
theorem productTotalTailToTotal_homology_epi_of_upper_bound
    (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
    (b a n : ℤ) (hb : ∀ q r : ℤ, b < q → IsZero ((K.X q).X r))
    (hn : b + a ≤ n) : Epi (homologyMap (K.productTotalTailToTotal a) n) := by
  letI := K.productTotalTailToTotal_f_isIso_of_upper_bound b a n hb hn
  letI := K.productTotalTailToTotal_f_isIso_of_upper_bound b a (n + 1) hb (by omega)
  exact CochainComplex.homologyMap_epi_of_isIso_f_of_mono_next _ n

end ProductTails

end HomologicalComplex₂
