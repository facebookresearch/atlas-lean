/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ProductDifferential
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public meta import Mathlib.Tactic

/-!
# Signed weight coordinates of the negative-cyclic product

Let $K_w$ be integer cochain complexes and let $\epsilon_w:K_w\to K_{w+1}$
have cochain degree $-1$. Assume $\delta\epsilon_w=0$ and
$\epsilon_{w+1}\epsilon_w=0$. The weight-$p$ product terms are

$$
A_i^n=K_{p+i}^{n-2i}.
$$

The internal map preserves $i$. The incoming map increases $i$ by one and
uses the original degree-$-1$ component of $\epsilon$. The closed and
square-zero cochain equations give the two-band identities. The resulting
complex is constructed on the actual products in a preadditive category.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Original weighted degree object.**

Column $i$ in total degree $n$ is $K_{p+i}^{n-2i}$.

Source: derived here. -/
def weightedFamily (K : ℤ → CochainComplex C ℤ) (p n : ℤ) (i : ℕ) : C :=
  (K (p + (i : ℤ))).X (n - 2 * (i : ℤ))

/-- **Internal weighted differential.**

The internal differential preserves the weight column and raises the
cochain degree by one.

Source: derived here. -/
def weightedInternal (K : ℤ → CochainComplex C ℤ) (p n : ℤ) (i : ℕ) :
    weightedFamily K p n i ⟶ weightedFamily K p (n + 1) i :=
  (K (p + (i : ℤ))).d (n - 2 * (i : ℤ)) (n + 1 - 2 * (i : ℤ))

/-- **Incoming mixed coordinate.**

The component of $\epsilon_{p+i}$ maps column $i$ to column $i+1$;
the integer degree identity is $n-2i-1=n+1-2(i+1)$.

Source: derived here. -/
def weightedMixed (K : ℤ → CochainComplex C ℤ)
    (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p n : ℤ) (i : ℕ) :
    weightedFamily K p n i ⟶ weightedFamily K p (n + 1) (i + 1) :=
  (ε (p + (i : ℤ))).v (n - 2 * (i : ℤ))
      (n + 1 - 2 * ((i + 1 : ℕ) : ℤ)) (by omega) ≫
    eqToHom (congrArg
      (fun w : ℤ => (K w).X (n + 1 - 2 * ((i + 1 : ℕ) : ℤ)))
      (by omega : (p + (i : ℤ)) + 1 = p + ((i + 1 : ℕ) : ℤ)))

/-- **Square of the internal coordinate.**

The two successive internal maps compose to zero by the original cochain
complex equation.

Source: derived here. -/
theorem weightedInternal_comp (K : ℤ → CochainComplex C ℤ) (p n : ℤ) (i : ℕ) :
    weightedInternal K p n i ≫ weightedInternal K p (n + 1) i = 0 :=
  (K (p + (i : ℤ))).d_comp_d _ _ _

/-- **Closed mixed-coordinate identity.**

Closedness of $\epsilon$ gives the sum of incoming-then-internal and
internal-then-incoming maps equal to zero.

Source: derived here. -/
theorem weightedMixed_internal
    (K : ℤ → CochainComplex C ℤ)
    (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
    (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0) (p n : ℤ) (i : ℕ) :
    weightedMixed K ε p n i ≫ weightedInternal K p (n + 1) (i + 1) +
      weightedInternal K p n i ≫ weightedMixed K ε p (n + 1) i = 0 := by
  have hw : p + ((i + 1 : ℕ) : ℤ) = (p + (i : ℤ)) + 1 := by omega
  have h := Cochain.congr_v (hc (p + (i : ℤ)))
    (n - 2 * (i : ℤ)) ((n + 1) + 1 - 2 * ((i + 1 : ℕ) : ℤ)) (by omega)
  rw [δ_v (-1) 0 (by omega) _ (n - 2 * (i : ℤ))
    ((n + 1) + 1 - 2 * ((i + 1 : ℕ) : ℤ)) (by omega)
    (n + 1 - 2 * ((i + 1 : ℕ) : ℤ)) (n + 1 - 2 * (i : ℤ))
    (by omega) (by omega)] at h
  have hsign : (0 : ℤ).negOnePow = 1 := by simp
  simpa only [weightedMixed, weightedInternal, weightedFamily, hw,
    eqToHom_refl, Category.comp_id, Cochain.zero_v, hsign, one_smul] using h

/-- **Square of the incoming mixed coordinate.**

The composite of two incoming maps is the original component of
$\epsilon_{w+1}\epsilon_w$, hence is zero.

Source: derived here. -/
theorem weightedMixed_comp
    (K : ℤ → CochainComplex C ℤ)
    (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
    (hs : ∀ w : ℤ,
      (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
    (p n : ℤ) (i : ℕ) :
    weightedMixed K ε p n i ≫ weightedMixed K ε p (n + 1) (i + 1) = 0 := by
  have hw : p + ((i + 1 : ℕ) : ℤ) = (p + (i : ℤ)) + 1 := by omega
  have hw' : p + (((i + 1 : ℕ) + 1 : ℕ) : ℤ) = ((p + (i : ℤ)) + 1) + 1 := by
    omega
  have h := Cochain.congr_v (hs (p + (i : ℤ))) (n - 2 * (i : ℤ))
    ((n + 1) + 1 - 2 * (((i + 1 : ℕ) + 1 : ℕ) : ℤ)) (by omega)
  rw [Cochain.comp_v _ _ _ (n - 2 * (i : ℤ))
    (n + 1 - 2 * ((i + 1 : ℕ) : ℤ))
    ((n + 1) + 1 - 2 * (((i + 1 : ℕ) + 1 : ℕ) : ℤ)) (by omega) (by omega)] at h
  simpa only [weightedMixed, weightedFamily, hw, hw', eqToHom_refl,
    Category.comp_id, Cochain.zero_v] using h

section ProductComplex

variable (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  (p : ℤ) [∀ n : ℤ, HasProduct (weightedFamily K p n)]

/-- **Actual negative-cyclic product complex.**

The term is $\prod_{i\geq0}K_{p+i}^{n-2i}$ and the differential is the
internal map plus the incoming mixed map. Its square-zero equation is
derived from the original mixed identities.

Source: derived here. -/
def weightedProductComplex : CochainComplex C ℤ :=
  bandedProductComplex (weightedFamily K p) (weightedInternal K p) (weightedMixed K ε p)
    (weightedInternal_comp K p) (weightedMixed_internal K ε hc p) (weightedMixed_comp K ε hs p)

/-- **Original product term of the constructed complex.**

The degree-$n$ object is the categorical product of the original weighted
degree objects.

Source: derived here. -/
theorem weightedProductComplex_X (n : ℤ) :
    (weightedProductComplex K ε hc hs p).X n = ∏ᶜ weightedFamily K p n :=
  rfl

/-- **Original product differential of the constructed complex.**

Its adjacent-degree differential is the two-band lift of the internal and
mixed coordinates.

Source: derived here. -/
@[simp]
theorem weightedProductComplex_d (n : ℤ) :
    (weightedProductComplex K ε hc hs p).d n (n + 1) =
      bandedDifferential (weightedFamily K p) (weightedInternal K p) (weightedMixed K ε p) n :=
  by simp only [weightedProductComplex, bandedProductComplex_d]

/-- **First weighted projection.**

The initial product coordinate is identified with $K_p^n$.

Source: derived here. -/
def weightedFirstProjection (n : ℤ) : ∏ᶜ weightedFamily K p n ⟶ (K p).X n :=
  Pi.π (weightedFamily K p n) 0 ≫ eqToHom (by simp [weightedFamily])

/-- **Initial projection and the differential.**

Column zero has no incoming mixed term, so its projection commutes with
the original differential of $K_p$.

Source: derived here. -/
theorem weightedFirstProjection_d (n : ℤ) :
    bandedDifferential (weightedFamily K p) (weightedInternal K p) (weightedMixed K ε p) n ≫
        weightedFirstProjection K p (n + 1) =
      weightedFirstProjection K p n ≫ (K p).d n (n + 1) := by
  dsimp only [weightedFirstProjection]
  rw [← Category.assoc, bandedDifferential_comp_π]
  simp only [bandedRow, weightedInternal, weightedFamily, Nat.cast_zero, mul_zero,
    add_zero, sub_zero, eqToHom_refl, Category.comp_id]

/-- **Cochain projection to the initial weight.**

The initial coordinate defines a cochain map from the constructed
negative-cyclic product to the original complex $K_p$.

Source: derived here. -/
def weightedProjection : weightedProductComplex K ε hc hs p ⟶ K p :=
  CochainComplex.ofHom (weightedFirstProjection K p) (fun n => by
    simpa only [weightedProductComplex_d] using (weightedFirstProjection_d K ε p n).symm)

/-- **Component of the initial cochain projection.**

In degree $n$ the projection is exactly the first weighted product map.

Source: derived here. -/
@[simp]
theorem weightedProjection_f (n : ℤ) :
    (weightedProjection K ε hc hs p).f n = weightedFirstProjection K p n :=
  rfl

end ProductComplex

section WeightedMaps

variable (K L : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (η : ∀ w : ℤ, Cochain (L w) (L (w + 1)) (-1))
  (f : ∀ w : ℤ, K w ⟶ L w)

/-- **Weighted coordinate of an original cochain map.**

Column $i$ uses the given cochain map in weight $p+i$ and degree $n-2i$.

Source: derived here. -/
def weightedMapFamily (p n : ℤ) (i : ℕ) :
    weightedFamily K p n i ⟶ weightedFamily L p n i :=
  (f (p + (i : ℤ))).f (n - 2 * (i : ℤ))

/-- **Internal naturality of weighted coordinates.**

The original cochain-map square is the internal square in every weighted
column.

Source: derived here. -/
theorem weightedMapFamily_internal (p n : ℤ) (i : ℕ) :
    weightedInternal K p n i ≫ weightedMapFamily K L f p (n + 1) i =
      weightedMapFamily K L f p n i ≫ weightedInternal L p n i :=
  ((f (p + (i : ℤ))).comm _ _).symm

/-- **Mixed naturality of weighted coordinates.**

Compatibility with the original degree-$-1$ cochains gives compatibility
with the incoming weighted map, including its successor-column index.

Source: derived here. -/
theorem weightedMapFamily_mixed
    (hf : ∀ (w a b : ℤ) (h : a + (-1 : ℤ) = b),
      (ε w).v a b h ≫ (f (w + 1)).f b = (f w).f a ≫ (η w).v a b h)
    (p n : ℤ) (i : ℕ) :
    weightedMixed K ε p n i ≫ weightedMapFamily K L f p (n + 1) (i + 1) =
      weightedMapFamily K L f p n i ≫ weightedMixed L η p n i := by
  have hw : p + ((i + 1 : ℕ) : ℤ) = (p + (i : ℤ)) + 1 := by omega
  simpa only [weightedMixed, weightedMapFamily, weightedFamily, hw,
    eqToHom_refl, Category.comp_id] using
    hf (p + (i : ℤ)) (n - 2 * (i : ℤ))
      (n + 1 - 2 * ((i + 1 : ℕ) : ℤ)) (by omega)

/-- **Cochain map of the constructed weighted products.**

The original compatible maps induce the actual product map in each
degree and commute with the constructed negative-cyclic differential.

Source: derived here. -/
def weightedProductComplexMap
    (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
    (hs : ∀ w : ℤ,
      (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
    (hc' : ∀ w : ℤ, δ (-1) 0 (η w) = 0)
    (hs' : ∀ w : ℤ,
      (η w).comp (η (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
    (hf : ∀ (w a b : ℤ) (h : a + (-1 : ℤ) = b),
      (ε w).v a b h ≫ (f (w + 1)).f b = (f w).f a ≫ (η w).v a b h)
    (p : ℤ) [∀ n : ℤ, HasProduct (weightedFamily K p n)]
    [∀ n : ℤ, HasProduct (weightedFamily L p n)] :
    weightedProductComplex K ε hc hs p ⟶ weightedProductComplex L η hc' hs' p :=
  bandedProductComplexMap (weightedFamily K p) (weightedFamily L p)
    (weightedInternal K p) (weightedMixed K ε p) (weightedInternal L p) (weightedMixed L η p)
    (weightedMapFamily K L f p)
    (weightedInternal_comp K p) (weightedMixed_internal K ε hc p) (weightedMixed_comp K ε hs p)
    (weightedInternal_comp L p) (weightedMixed_internal L η hc' p) (weightedMixed_comp L η hs' p)
    (weightedMapFamily_internal K L f p) (weightedMapFamily_mixed K L ε η f hf p)

/-- **Coordinate map in each total degree.**

The cochain-map component is the categorical product of the original
weight and degree components.

Source: derived here. -/
@[simp]
theorem weightedProductComplexMap_f
    (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
    (hs : ∀ w : ℤ,
      (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
    (hc' : ∀ w : ℤ, δ (-1) 0 (η w) = 0)
    (hs' : ∀ w : ℤ,
      (η w).comp (η (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
    (hf : ∀ (w a b : ℤ) (h : a + (-1 : ℤ) = b),
      (ε w).v a b h ≫ (f (w + 1)).f b = (f w).f a ≫ (η w).v a b h)
    (p n : ℤ) [∀ m : ℤ, HasProduct (weightedFamily K p m)]
    [∀ m : ℤ, HasProduct (weightedFamily L p m)] :
    (weightedProductComplexMap K L ε η f hc hs hc' hs' hf p).f n =
      Pi.map (weightedMapFamily K L f p n) :=
  rfl

end WeightedMaps

end CochainComplex.NegativeCyclic
