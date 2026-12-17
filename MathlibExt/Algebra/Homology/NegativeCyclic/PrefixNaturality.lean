/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixTower
public import MathlibExt.Algebra.Homology.NegativeCyclic.Functor
public import MathlibExt.Algebra.Homology.CountableProductPrefixLimitNaturality

/-!
# Original coefficient maps of the negative-cyclic completion

Original weighted cochain diagrams determine their actual negative-cyclic
functor and coordinate diagram. The diagonal product-map formula supplies
the coefficient square for the existing finite-prefix API.

The induced natural-stage tower map preserves every original prefix cone
leg. Its limit map between the original completed complexes is consequently
the original negative-cyclic cochain map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v uJ vJ

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  {J : Type uJ} [Category.{vJ} J]
  (K : ℤ → J ⥤ CochainComplex C ℤ)
  (ε : ∀ (w : ℤ) (j : J), Cochain ((K w).obj j) ((K (w + 1)).obj j) (-1))
  (hc : ∀ (w : ℤ) (j : J), δ (-1) 0 (ε w j) = 0)
  (hs : ∀ (w : ℤ) (j : J),
    (ε w j).comp (ε (w + 1) j) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  (hf : ∀ (w : ℤ) (i j : J) (f : i ⟶ j) (a b : ℤ) (h : a + (-1 : ℤ) = b),
    (ε w i).v a b h ≫ ((K (w + 1)).map f).f b =
      ((K w).map f).f a ≫ (ε w j).v a b h) (p : ℤ)

local notation "F" => weightedProductFunctor K ε hc hs hf p
local notation "Kj" j => fun w : ℤ => (K w).obj j
local notation "εj" j => fun w : ℤ => ε w j
local notation "hcj" j => fun w : ℤ => hc w j
local notation "hsj" j => fun w : ℤ => hs w j
local notation "χ" j => negativeCyclicPrefixChart (Kj j) (εj j) p (hcj j) (hsj j)
local notation "b" j => negativePrefixInternal (Kj j) p
local notation "a" j => negativePrefixEntry (Kj j) (εj j) p
local notation "hr" j => negativeCyclicPrefixRow_chart (Kj j) (εj j) p (hcj j) (hsj j)
local notation "T" j => negativePrefixFunctor (Kj j) (εj j) p (hcj j) (hsj j)
local notation "c" j => negativePrefixCone (Kj j) (εj j) p (hcj j) (hsj j)
local notation "lc" j => negativePrefixConeIsLimit (Kj j) (εj j) p (hcj j) (hsj j)

/-- **Original weighted coordinate diagram.**

Let $C$ be Abelian with countable products, and let $J$ be a category. Natural closed
square-zero mixed cochains on $K_w:J\to\operatorname{Coch}(C)$ define
$N_p(j)^i=\prod_{n\ge0}K_{p+n}(j)^{i-2n}$. Write $F(f):N_p(j)\to N_p(k)$ for the original map
for $f:j\to k$, and $p_N^j:N_p(j)\to P_N(j)$ for projection. Let $\pi^j_{i,n}$ denote coordinate
projection, $\tau_f$ the induced finite-prefix map and $c_f$ the map defined by the earned
limiting cone.

The coordinate diagram has $X(j,i,n)=K_{p+n}(j)^{i-2n}$ and maps $f:j\to k$ by its original
weight-and-degree component.

Source: derived here. -/
def negativePrefixCoordinateFunctor : J ⥤ (ℤ → ℕ → C) where
  obj j i n := weightedFamily (Kj j) p i n
  map {j k} f i n := ((K (p + (n : ℤ))).map f).f (i - 2 * (n : ℤ))
  map_id j := by
    funext i n
    simp only [Functor.map_id, HomologicalComplex.id_f]
  map_comp f g := by
    funext i n
    simp only [Functor.map_comp, HomologicalComplex.comp_f]

local notation "X" => negativePrefixCoordinateFunctor K p

/-- **Original coefficient square in every product coordinate.**

Let $C$ be Abelian with countable products, and let $J$ be a category. Natural closed
square-zero mixed cochains on $K_w:J\to\operatorname{Coch}(C)$ define
$N_p(j)^i=\prod_{n\ge0}K_{p+n}(j)^{i-2n}$. Write $F(f):N_p(j)\to N_p(k)$ for the original map
for $f:j\to k$, and $p_N^j:N_p(j)\to P_N(j)$ for projection. Let $\pi^j_{i,n}$ denote coordinate
projection, $\tau_f$ the induced finite-prefix map and $c_f$ the map defined by the earned
limiting cone.

The original coordinate square is $\pi^k_{i,n}F(f)^i=K_{p+n}(f)^{i-2n}\pi^j_{i,n}$ in every
cochain degree and column.

Source: derived here. -/
theorem negativePrefixCoefficientRows {j k : J} (f : j ⟶ k) (i : ℤ) (n : ℕ) :
    (F.map f).f i ≫ (χ k i).hom ≫ Pi.π (X.obj k i) n =
      (χ j i).hom ≫ Pi.π (X.obj j i) n ≫ X.map f i n := by
  simp only [weightedProductFunctor_map_f, negativeCyclicPrefixChart, Iso.refl_hom,
    Category.id_comp, negativePrefixCoordinateFunctor, Category.assoc, Pi.map_π]

local notation "hφ" => negativePrefixCoefficientRows K ε hc hs hf p

/-- **Actual coefficient map of the original natural prefix towers.**

Let $C$ be Abelian with countable products, and let $J$ be a category. Natural closed
square-zero mixed cochains on $K_w:J\to\operatorname{Coch}(C)$ define
$N_p(j)^i=\prod_{n\ge0}K_{p+n}(j)^{i-2n}$. Write $F(f):N_p(j)\to N_p(k)$ for the original map
for $f:j\to k$, and $p_N^j:N_p(j)\to P_N(j)$ for projection. Let $\pi^j_{i,n}$ denote coordinate
projection, $\tau_f$ the induced finite-prefix map and $c_f$ the map defined by the earned
limiting cone.

The coefficient maps induce $\tau_f:P_\bullet(j)\to P_\bullet(k)$ by restricting their actual
weighted product coordinates to each finite prefix.

Source: derived here. -/
def negativePrefixTowerMap {j k : J} (f : j ⟶ k) : T j ⟶ T k :=
  Functor.whiskerLeft negativePrefixIndex
    (HomologicalComplex.countableProductPrefixCoefficientTowerMap F X χ b a hr hφ f)

/-- **Original completed map preserves every prefix cone leg.**

Let $C$ be Abelian with countable products, and let $J$ be a category. Natural closed
square-zero mixed cochains on $K_w:J\to\operatorname{Coch}(C)$ define
$N_p(j)^i=\prod_{n\ge0}K_{p+n}(j)^{i-2n}$. Write $F(f):N_p(j)\to N_p(k)$ for the original map
for $f:j\to k$, and $p_N^j:N_p(j)\to P_N(j)$ for projection. Let $\pi^j_{i,n}$ denote coordinate
projection, $\tau_f$ the induced finite-prefix map and $c_f$ the map defined by the earned
limiting cone.

The original cone square is $p_N^kF(f)=\tau_f(N)p_N^j$ for every $N\ge0$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixTowerMap_cone {j k : J} (f : j ⟶ k) (N : ℕ) :
    F.map f ≫ (c k).π.app (op N) =
      (c j).π.app (op N) ≫ (negativePrefixTowerMap K ε hc hs hf p f).app (op N) := by
  simpa only [negativePrefixTowerMap, negativePrefixCone, negativePrefixFunctor,
    negativePrefixOrdinalFunctor, Functor.whiskerLeft_app, negativePrefixIndex,
    HomologicalComplex.countableProductPrefixProjectionNatTrans] using
    (HomologicalComplex.countableProductPrefixCoefficientProjection F X χ b a hr hφ N).naturality f

/-- **Original limit map induced by the actual prefix-tower morphism.**

Let $C$ be Abelian with countable products, and let $J$ be a category. Natural closed
square-zero mixed cochains on $K_w:J\to\operatorname{Coch}(C)$ define
$N_p(j)^i=\prod_{n\ge0}K_{p+n}(j)^{i-2n}$. Write $F(f):N_p(j)\to N_p(k)$ for the original map
for $f:j\to k$, and $p_N^j:N_p(j)\to P_N(j)$ for projection. Let $\pi^j_{i,n}$ denote coordinate
projection, $\tau_f$ the induced finite-prefix map and $c_f$ the map defined by the earned
limiting cone.

The earned limiting cone defines the unique $c_f:N_p(j)\to N_p(k)$ with prefix readouts
$\tau_f(N)p_N^j$.

Source: derived here. -/
def negativePrefixOriginalMap {j k : J} (f : j ⟶ k) : (F.obj j) ⟶ F.obj k :=
  (lc k).lift (Cone.mk (F.obj j) ((c j).π ≫ negativePrefixTowerMap K ε hc hs hf p f))

/-- **Original projections of the induced limit map.**

Let $C$ be Abelian with countable products, and let $J$ be a category. Natural closed
square-zero mixed cochains on $K_w:J\to\operatorname{Coch}(C)$ define
$N_p(j)^i=\prod_{n\ge0}K_{p+n}(j)^{i-2n}$. Write $F(f):N_p(j)\to N_p(k)$ for the original map
for $f:j\to k$, and $p_N^j:N_p(j)\to P_N(j)$ for projection. Let $\pi^j_{i,n}$ denote coordinate
projection, $\tau_f$ the induced finite-prefix map and $c_f$ the map defined by the earned
limiting cone.

The limiting-cone map satisfies $p_N^kc_f=\tau_f(N)p_N^j$ for every original finite-prefix leg.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixOriginalMap_π {j k : J} (f : j ⟶ k) (N : ℕ) :
    negativePrefixOriginalMap K ε hc hs hf p f ≫ (c k).π.app (op N) =
      (c j).π.app (op N) ≫ (negativePrefixTowerMap K ε hc hs hf p f).app (op N) :=
  (lc k).fac _ _

/-- **Actual completed negative-cyclic map equals the induced limit map.**

Let $C$ be Abelian with countable products, and let $J$ be a category. Natural closed
square-zero mixed cochains on $K_w:J\to\operatorname{Coch}(C)$ define
$N_p(j)^i=\prod_{n\ge0}K_{p+n}(j)^{i-2n}$. Write $F(f):N_p(j)\to N_p(k)$ for the original map
for $f:j\to k$, and $p_N^j:N_p(j)\to P_N(j)$ for projection. Let $\pi^j_{i,n}$ denote coordinate
projection, $\tau_f$ the induced finite-prefix map and $c_f$ the map defined by the earned
limiting cone.

The actual limiting-cone map equals the original product map, $c_f=F(f)$, by all its original
prefix readouts.

Source: derived here. -/
theorem negativePrefixOriginalMap_eq {j k : J} (f : j ⟶ k) :
    negativePrefixOriginalMap K ε hc hs hf p f = F.map f := by
  apply (lc k).hom_ext
  intro N
  have h := negativePrefixOriginalMap_π K ε hc hs hf p f N.unop
  rw [negativePrefixTowerMap_cone]
  exact h

end CochainComplex.NegativeCyclic
