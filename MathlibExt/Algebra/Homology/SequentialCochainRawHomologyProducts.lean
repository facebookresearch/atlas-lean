/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SequentialCochainShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Raw cochain-product homology comparison and the original cone map

Let $C$ be Abelian with countable products and let $T:\mathbb N^{\mathrm{op}}\to
\operatorname{Coch}(C)$ be an arbitrary sequential cochain diagram. Write
$P_T=\prod_NT_N$ and $D_T:P_T\to P_T$ for the native identity-minus-bond difference.
Native product projections give a canonical map
$\chi_T^n:H^n(P_T)\to\prod_NH^n(T_N)$. Its difference and coefficient squares hold
without asserting that $\chi_T^n$ is an isomorphism.

For any original cone $(X,p_N)$, the cohomology cone gives an actual map
$g_X^n:H^n(X)\to\varprojlim_NH^n(T_N)$. Its product inclusion is the original map
$H^n(X)\to H^n(P_T)$ followed by $\chi_T^n$. The construction retains both raw
cochain-product homology and the actual sequential homology limit.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

local notation "H" n => HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n

local instance sequentialRawConeHomologyLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

/-- **Canonical raw product-homology comparison of a sequential cochain diagram.**

For an arbitrary cochain tower $T$ over an Abelian category with countable products,
the native comparison is $\chi_T^n:H^n(\prod_NT_N)\to\prod_NH^n(T_N)$. It is constructed
from the original product projections, without product-exactness or preservation premises.

Source: derived here. -/
def sequentialCochainProductHomologyComparison (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) :
    (sequentialProduct T).homology n ⟶ sequentialProduct (T ⋙ H n) :=
  piComparison (H n) (fun N : ℕ => T.obj (op N))

/-- **Original projection equation of the raw product-homology comparison.**

For the original product $P_T$ and each $N$, the comparison satisfies
$\pi_N\chi_T^n=H^n(\pi_N:P_T\to T_N)$. Both projections are the original chosen
product projections.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem sequentialCochainProductHomologyComparison_π
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) (N : ℕ) :
    sequentialCochainProductHomologyComparison T n ≫
        Pi.π (fun N : ℕ => (T.obj (op N)).homology n) N =
      HomologicalComplex.homologyMap (Pi.π (fun N : ℕ => T.obj (op N)) N) n :=
  piComparison_comp_π _ _ _

/-- **The raw comparison preserves the actual identity-minus-bond difference.**

For $D_T=1-\mathrm{shift}$ and the homology tower $H^n(T)$, the original comparison
satisfies $D_{H^n(T)}\chi_T^n=\chi_T^nH^n(D_T)$. The subtraction sign and every original
bonding map are retained, without identifying cochain-product homology with a product.

Source: derived here. -/
@[reassoc]
theorem sequentialCochainProductHomologyComparison_difference
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) :
    HomologicalComplex.homologyMap (sequentialDifference T) n ≫
        sequentialCochainProductHomologyComparison T n =
      sequentialCochainProductHomologyComparison T n ≫ sequentialDifference (T ⋙ H n) := by
  apply Pi.hom_ext
  intro N
  simp only [Category.assoc, sequentialCochainProductHomologyComparison_π,
    sequentialCochainProductHomologyComparison_π_assoc, sequentialDifference_π,
    Preadditive.comp_sub, Functor.comp_map]
  rw [← (H n).map_comp, sequentialDifference_π]
  simp only [Functor.map_sub, Functor.map_comp]

/-- **Arbitrary coefficient naturality of the raw product-homology comparison.**

For an actual cochain tower map $\alpha:T\to U$,
$\chi_U^nH^n(P\alpha)=P(H^n\alpha)\chi_T^n$. The square holds for noninvertible maps
and preserves the original cochain-product and degreewise homology-product maps.

Source: derived here. -/
@[reassoc]
theorem sequentialCochainProductHomologyComparison_naturality
    {T U : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : T ⟶ U) (n : ℤ) :
    HomologicalComplex.homologyMap (sequentialProductMap α) n ≫
        sequentialCochainProductHomologyComparison U n =
      sequentialCochainProductHomologyComparison T n ≫
        sequentialProductMap (Functor.whiskerRight α (H n)) := by
  apply Pi.hom_ext
  intro N
  simp only [Category.assoc, sequentialCochainProductHomologyComparison_π,
    sequentialCochainProductHomologyComparison_π_assoc, sequentialProductMap_π,
    Functor.whiskerRight_app]
  rw [← (H n).map_comp, sequentialProductMap_π, (H n).map_comp]

/-- **Actual homology-limit map of an original cochain cone.**

For an original cone $c=(X,p_N)$ on $T$, native homology gives a cone on $H^n(T)$.
Its actual lift is $g_c^n:H^n(X)\to\varprojlim_NH^n(T_N)$. No limiting property of
the homology cone or isomorphism of its point is an input.

Source: derived here. -/
def sequentialCochainConeHomologyLimitMap (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (c : Cone T) (n : ℤ) : c.pt.homology n ⟶ limit (T ⋙ H n) :=
  limit.lift (T ⋙ H n) ((H n).mapCone c)

/-- **Original finite readout of the cochain-cone homology-limit map.**

For $g_c^n$ and the original cone leg $p_N:X\to T_N$, the exact coordinate equation is
$\operatorname{ev}_Ng_c^n=H^n(p_N)$. The equation uses the original cochain map at every
stage rather than a chosen homology-limit comparison.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem sequentialCochainConeHomologyLimitMap_π
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (c : Cone T) (n : ℤ) (N : ℕ) :
    sequentialCochainConeHomologyLimitMap T c n ≫ limit.π (T ⋙ H n) (op N) =
      HomologicalComplex.homologyMap (c.π.app (op N)) n :=
  limit.lift_π _ _ _

/-- **Original product inclusion of the cochain-cone homology-limit map.**

For the original cone inclusion $L_c:X\to P_T$ and the native sequential-limit inclusion
$L_H:\varprojlim H^n(T_N)\to\prod_NH^n(T_N)$, the equality is
$L_Hg_c^n=\chi_T^nH^n(L_c)$. It preserves both original cochain-product homology and
the sequential homology limit without an exchange-of-images premise.

Source: derived here. -/
@[reassoc]
theorem sequentialCochainConeHomologyLimitMap_product
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (c : Cone T) (n : ℤ) :
    sequentialCochainConeHomologyLimitMap T c n ≫ sequentialLimitToProduct (T ⋙ H n) =
      HomologicalComplex.homologyMap (Pi.lift (fun N : ℕ => c.π.app (op N))) n ≫
        sequentialCochainProductHomologyComparison T n := by
  apply Pi.hom_ext
  intro N
  rw [Category.assoc, sequentialLimitToProduct_π, sequentialCochainConeHomologyLimitMap_π,
    Category.assoc, sequentialCochainProductHomologyComparison_π, ← (H n).map_comp,
    Pi.lift_comp_π]

/-- **Original cone-morphism naturality of the raw homology-limit map.**

For a tower map $\alpha:T\to U$ and an actual cone morphism
$m:(\alpha_*c)\to d$, the original square is
$g_d^nH^n(m)=\varprojlim H^n(\alpha)g_c^n$. Its input is the native cone morphism with
the original projection squares, not a supplied limit-map comparison.

Source: derived here. -/
@[reassoc]
theorem sequentialCochainConeHomologyLimitMap_naturality
    {T U : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : T ⟶ U) (c : Cone T) (d : Cone U)
    (m : (Cone.postcompose α).obj c ⟶ d) (n : ℤ) :
    HomologicalComplex.homologyMap m.hom n ≫ sequentialCochainConeHomologyLimitMap U d n =
      sequentialCochainConeHomologyLimitMap T c n ≫ limMap (Functor.whiskerRight α (H n)) := by
  apply limit.hom_ext
  rintro ⟨N⟩
  rw [Category.assoc, sequentialCochainConeHomologyLimitMap_π, ← (H n).map_comp,
    Category.assoc, limMap_π, ← Category.assoc, sequentialCochainConeHomologyLimitMap_π]
  change (H n).map (m.hom ≫ d.π.app (op N)) =
    (H n).map (c.π.app (op N)) ≫ (H n).map (α.app (op N))
  rw [m.w, (H n).map_comp]

end HomologicalComplex
