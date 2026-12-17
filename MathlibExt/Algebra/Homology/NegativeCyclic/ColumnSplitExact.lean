/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnShift
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The original negative-cyclic column short exact sequence

Column insertion identifies the completed product in weight $p+1$ with
the kernel of the initial-weight projection from the two-degree shift of
the completed product in weight $p$. The sequence is split in each
cochain degree by its actual product coordinates.

The splitting is graded: its section need not commute with the mixed
differential. The resulting cochain sequence is nevertheless short exact
and retains the original column map and initial-weight projection.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ) (p : ℤ)

/-- **Original initial-weight coordinate identification.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

The original column-zero identification is $e_{p,n}:K_{p+0}^{n-2\cdot0}\cong K_p^n$.

Source: derived here. -/
def weightedHeadCoordinateIso (n : ℤ) : weightedFamily K p n 0 ≅ (K p).X n :=
  eqToIso (by simp [weightedFamily])

/-- **Original initial projection through its coordinate identification.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

The actual initial projection is $\pi_p^n=e_{p,n}\pi_0$, where $\pi_0$ is the original product
projection to column zero.

Source: derived here. -/
theorem weightedHeadProjection_eq (n : ℤ) :
    weightedFirstProjection K p n =
      Pi.π (weightedFamily K p n) 0 ≫ (weightedHeadCoordinateIso K p n).hom :=
  rfl

/-- **Graded section into the initial weighted column.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

The original graded section $h_{p,n}:K_p^n\to X_p^n$ inserts $e_{p,n}^{-1}$ in column zero and
zero in every later coordinate.

Source: derived here. -/
def weightedHeadSection (n : ℤ) : (K p).X n ⟶ ∏ᶜ weightedFamily K p n :=
  Pi.lift (fun i => match i with
    | 0 => (weightedHeadCoordinateIso K p n).inv
    | _ + 1 => 0)

/-- **Original initial coordinate of the graded section.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

The original head section satisfies $\pi_0h_{p,n}=e_{p,n}^{-1}$ on column zero.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem weightedHeadSection_π_zero (n : ℤ) :
    weightedHeadSection K p n ≫ Pi.π (weightedFamily K p n) 0 =
      (weightedHeadCoordinateIso K p n).inv :=
  Pi.lift_comp_π _ _

/-- **Zero later coordinates of the graded section.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

For $i\ge0$, the original head section satisfies $\pi_{i+1}h_{p,n}=0$ on every later column.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem weightedHeadSection_π_succ (n : ℤ) (i : ℕ) :
    weightedHeadSection K p n ≫ Pi.π (weightedFamily K p n) (i + 1) = 0 :=
  Pi.lift_comp_π _ _

/-- **Original graded section of the initial-weight projection.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

The original graded section satisfies $\pi_p^nh_{p,n}=1_{K_p^n}$. This is a graded statement,
not a cochain section.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem weightedHeadSection_projection (n : ℤ) :
    weightedHeadSection K p n ≫ weightedFirstProjection K p n = 𝟙 _ := by
  rw [weightedHeadProjection_eq, ← Category.assoc, weightedHeadSection_π_zero]
  exact (weightedHeadCoordinateIso K p n).inv_hom_id

/-- **Original retraction of the inserted weighted columns.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

The actual tail retraction $r_{p;a,b}:X_p^b\to X_{p+1}^a$ reads column $i+1$ through the inverse
original weight-degree chart $e_i:K_{p+1+i}^{a-2i}\cong K_{p+i+1}^{b-2(i+1)}$.

Source: derived here. -/
def weightedColumnRetraction (a b : ℤ) (hab : a + 2 = b) :
    ∏ᶜ weightedFamily K p b ⟶ ∏ᶜ weightedFamily K (p + 1) a :=
  Pi.lift (fun i => Pi.π (weightedFamily K p b) (i + 1) ≫
    (weightedColumnIso K p a b hab i).inv)

/-- **Original coordinate of the column retraction.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

For the original chart $e_i$ in the tail retraction, its exact coordinate readout is $\pi_i
r_{p;a,b}=e_i^{-1}\pi_{i+1}$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem weightedColumnRetraction_π (a b : ℤ) (hab : a + 2 = b) (i : ℕ) :
    weightedColumnRetraction K p a b hab ≫ Pi.π (weightedFamily K (p + 1) a) i =
      Pi.π (weightedFamily K p b) (i + 1) ≫ (weightedColumnIso K p a b hab i).inv :=
  Pi.lift_comp_π _ _

/-- **Actual graded left inverse of column insertion.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

The actual original maps satisfy $r_{p;a,b}u_{p;a,b}=1_{X_{p+1}^a}$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem weightedColumnShiftMap_retraction (a b : ℤ) (hab : a + 2 = b) :
    weightedColumnShiftMap K p a b hab ≫ weightedColumnRetraction K p a b hab = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, weightedColumnRetraction_π, ← Category.assoc,
    weightedColumnShiftMap_π_succ]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]

/-- **Original column insertion has zero initial-weight projection.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

The original column map has zero initial readout: $\pi_p^bu_{p;a,b}=0$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem weightedColumnShiftMap_headProjection (a b : ℤ) (hab : a + 2 = b) :
    weightedColumnShiftMap K p a b hab ≫ weightedFirstProjection K p b = 0 := by
  rw [weightedHeadProjection_eq, ← Category.assoc, weightedColumnShiftMap_π_zero,
    CategoryTheory.Limits.zero_comp]

/-- **Actual head-and-tail decomposition of the weighted product.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

For the original tail retraction $r_{p;a,b}$ and head section $h_{p,b}$,
$u_{p;a,b}r_{p;a,b}+h_{p,b}\pi_p^b=1_{X_p^b}$.

Source: derived here. -/
theorem weightedColumn_head_decomposition (a b : ℤ) (hab : a + 2 = b) :
    weightedColumnRetraction K p a b hab ≫ weightedColumnShiftMap K p a b hab +
        weightedFirstProjection K p b ≫ weightedHeadSection K p b = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  cases i with
  | zero =>
      simp only [Preadditive.add_comp, Category.assoc, weightedColumnShiftMap_π_zero,
        CategoryTheory.Limits.comp_zero, weightedHeadSection_π_zero, zero_add,
        weightedHeadProjection_eq, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  | succ i =>
      simp only [Preadditive.add_comp, Category.assoc, weightedColumnShiftMap_π_succ,
        weightedColumnRetraction_π_assoc, weightedHeadSection_π_succ,
        CategoryTheory.Limits.comp_zero, add_zero, Iso.inv_hom_id, Category.comp_id,
        Category.id_comp]

/-- **Original weighted head-and-tail short complex.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

The actual short complex is $X_{p+1}^a\xrightarrow{u_{p;a,b}}X_p^b\xrightarrow{\pi_p^b}K_p^b$,
with $a+2=b$.

Source: derived here. -/
def weightedColumnTermSequence (a b : ℤ) (hab : a + 2 = b) : ShortComplex C :=
  ShortComplex.mk (weightedColumnShiftMap K p a b hab) (weightedFirstProjection K p b)
    (weightedColumnShiftMap_headProjection K p a b hab)

/-- **Earned graded splitting of the original column short complex.**

Let $C$ be preadditive with countable products and let $K_w$ be original cochain complexes for
$w\in\mathbb Z$. Put $X_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Write $u_{p;a,b}:X_{p+1}^a\to X_p^b$
for the original zero-inserting column map when $a+2=b$, and $\pi_p^n:X_p^n\to K_p^n$ for the
initial-weight projection.

The original graded maps $(r_{p;a,b},h_{p,b})$ split this short complex: $r u=1$, $\pi h=1$ and
$u r+h\pi=1$.

Source: derived here. -/
def weightedColumnTermSplitting (a b : ℤ) (hab : a + 2 = b) :
    (weightedColumnTermSequence K p a b hab).Splitting where
  r := weightedColumnRetraction K p a b hab
  s := weightedHeadSection K p b
  f_r := weightedColumnShiftMap_retraction K p a b hab
  s_g := weightedHeadSection_projection K p b
  id := weightedColumn_head_decomposition K p a b hab

section Abelian

variable [Abelian C]
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

/-- **Actual completed negative-cyclic column sequence.**

Let $C$ be Abelian with countable products, and let closed square-zero degree-$-1$ cochains
$\epsilon_w:K_w\to K_{w+1}$ define $N_p^n=\prod_{i\ge0}K_{p+i}^{n-2i}$. Let $u_p:N_{p+1}\to
N_p[2]$ be original column insertion and $\pi_p:N_p\to K_p$ the original initial projection. Put
$S_p=(N_{p+1}\xrightarrow{u_p}N_p[2]\xrightarrow{\pi_p[2]}K_p[2])$.

The actual completed column short complex is exactly $S_p$, with the original $u_p$ and shifted
initial projection $\pi_p[2]$.

Source: derived here. -/
def negativeColumnSequence : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (weightedColumnShiftHom K ε hc hs p)
    ((CochainComplex.shiftFunctor C (2 : ℤ)).map (weightedProjection K ε hc hs p))
    (weightedColumnShiftHom_projection K ε hc hs p)

/-- **Original graded splitting of the completed column sequence.**

Let $C$ be Abelian with countable products, and let closed square-zero degree-$-1$ cochains
$\epsilon_w:K_w\to K_{w+1}$ define $N_p^n=\prod_{i\ge0}K_{p+i}^{n-2i}$. Let $u_p:N_{p+1}\to
N_p[2]$ be original column insertion and $\pi_p:N_p\to K_p$ the original initial projection. Put
$S_p=(N_{p+1}\xrightarrow{u_p}N_p[2]\xrightarrow{\pi_p[2]}K_p[2])$.

In degree $n$, the actual sequence is $X_{p+1}^n\to X_p^{n+2}\to K_p^{n+2}$ and is split by the
original graded tail retraction and head section.

Source: derived here. -/
def negativeColumnSequence_degreeSplitting (n : ℤ) :
    ((negativeColumnSequence K p ε hc hs).map
      (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting :=
  weightedColumnTermSplitting K p n (n + 2) rfl

/-- **Earned short exactness of the original completed column sequence.**

Let $C$ be Abelian with countable products, and let closed square-zero degree-$-1$ cochains
$\epsilon_w:K_w\to K_{w+1}$ define $N_p^n=\prod_{i\ge0}K_{p+i}^{n-2i}$. Let $u_p:N_{p+1}\to
N_p[2]$ be original column insertion and $\pi_p:N_p\to K_p$ the original initial projection. Put
$S_p=(N_{p+1}\xrightarrow{u_p}N_p[2]\xrightarrow{\pi_p[2]}K_p[2])$.

The original completed column sequence is short exact: $0\to
N_{p+1}\xrightarrow{u_p}N_p[2]\xrightarrow{\pi_p[2]}K_p[2]\to0$. No exact-products or
cochain-bound assumption is needed.

Source: derived here. -/
theorem negativeColumnSequence_shortExact : (negativeColumnSequence K p ε hc hs).ShortExact :=
  ShortComplex.shortExact_of_degreewise_shortExact _
    (fun n => (negativeColumnSequence_degreeSplitting K p ε hc hs n).shortExact)

end Abelian

end CochainComplex.NegativeCyclic
