/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnConnecting

/-!
# Original mixed-column readout of the completed connecting lift

Let $C$ be Abelian with countable products. Original closed square-zero
mixed cochains define $N_p^i=\prod_{a\ge0}K_{p+a}^{i-2a}$ and the actual
short exact sequence $N_{p+1}\to N_p[2]\to K_p[2]$.

The graded head lift followed by the differential and original tail
retraction is exactly the original mixed map in column zero of
$N_{p+1}$. All later output columns are zero. This identifies the actual
native connecting class with the original mixed-column cycle.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ) (p : ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "S" => negativeColumnSequence K p ε hc hs
local notation "X" n => weightedFamily K (p + 1) n

/-- **Original mixed map in the initial tail column.**

For original closed square-zero mixed cochains over an Abelian category
with countable products, put $Q=K_p[2]$ and $X_{p+1}^j=\prod_iK_{p+1+i}^{j-2i}$.
The graded map $b_p^n:Q^n\to X_{p+1}^{n+1}$ inserts the original mixed
component through its weight-degree charts in column zero, and zero later.

Source: derived here. -/
def negativeColumnOriginalMixed (n : ℤ) : S.X₃.X n ⟶ S.X₁.X (n + 1) :=
  Pi.lift (fun i => match i with
    | 0 => (weightedHeadCoordinateIso K p (n + 2)).inv ≫
        weightedMixed K ε p (n + 2) 0 ≫
        (weightedColumnIso K p (n + 1) ((n + 2) + 1) (by omega) 0).inv
    | _ + 1 => 0)

/-- **Original initial-coordinate readout of the mixed component.**

For the original mixed cochains, let $e_h$ be the head-coordinate chart,
$e_t$ the original column chart, and $\epsilon_p$ the incoming mixed map.
The actual initial coordinate of $b_p^n$ is $e_t^{-1}\epsilon_pe_h^{-1}$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativeColumnOriginalMixed_π_zero (n : ℤ) :
    negativeColumnOriginalMixed K p ε hc hs n ≫ Pi.π (X (n + 1)) 0 =
      (weightedHeadCoordinateIso K p (n + 2)).inv ≫ weightedMixed K ε p (n + 2) 0 ≫
        (weightedColumnIso K p (n + 1) ((n + 2) + 1) (by omega) 0).inv :=
  Pi.lift_comp_π _ _

/-- **Zero later coordinates of the original mixed component.**

For the original completed column sequence over an Abelian category
with countable products, the original mixed insertion satisfies
$\pi_{i+1}b_p^n=0$ for all $i\ge0$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativeColumnOriginalMixed_π_succ (n : ℤ) (i : ℕ) :
    negativeColumnOriginalMixed K p ε hc hs n ≫ Pi.π (X (n + 1)) (i + 1) = 0 :=
  Pi.lift_comp_π _ _

/-- **Original mixed readout of the differentiated head lift.**

For the original column sequence over an Abelian category with countable
products, let $\beta(x)$ be the head-lift differential followed by its
original tail retraction, for $x:A\to(K_p[2])^n$.
Its initial coordinate is exactly $\pi_0\beta(x)=\pi_0b_p^nx$.

Source: derived here. -/
theorem negativeColumnBoundaryLift_π_zero (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n) :
    negativeColumnBoundaryLift K p ε hc hs n x ≫ Pi.π (X (n + 1)) 0 =
      x ≫ negativeColumnOriginalMixed K p ε hc hs n ≫ Pi.π (X (n + 1)) 0 := by
  have hshift : (2 : ℤ).negOnePow = 1 := by decide
  have hdegree : (n + 1) + 2 = (n + 2) + 1 := by omega
  dsimp only [negativeColumnBoundaryLift, negativeColumnHeadLift,
    negativeColumnSequence_degreeSplitting, weightedColumnTermSplitting]
  change x ≫ weightedHeadSection K p (n + 2) ≫
      ((2 : ℤ).negOnePow •
        (weightedProductComplex K ε hc hs p).d (n + 2) ((n + 1) + 2)) ≫
      weightedColumnRetraction K p (n + 1) ((n + 1) + 2) rfl ≫ Pi.π (X (n + 1)) 0 = _
  rw [hshift, one_smul, hdegree, weightedProductComplex_d]
  simp only [Category.assoc, weightedColumnRetraction_π,
    bandedDifferential_comp_π_assoc, bandedRow, Preadditive.comp_add,
    weightedHeadSection_π_succ_assoc, CategoryTheory.Limits.zero_comp,
    CategoryTheory.Limits.comp_zero, zero_add, weightedHeadSection_π_zero_assoc,
    negativeColumnOriginalMixed_π_zero]

/-- **Zero later readouts of the differentiated original head lift.**

For the original column sequence over an Abelian category with countable
products, the actual differentiated head lift satisfies
$\pi_{i+1}\beta(x)=0$ for all $i\ge0$ and $x:A\to(K_p[2])^n$.

Source: derived here. -/
theorem negativeColumnBoundaryLift_π_succ (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n) (i : ℕ) :
    negativeColumnBoundaryLift K p ε hc hs n x ≫ Pi.π (X (n + 1)) (i + 1) = 0 := by
  have hshift : (2 : ℤ).negOnePow = 1 := by decide
  have hdegree : (n + 1) + 2 = (n + 2) + 1 := by omega
  dsimp only [negativeColumnBoundaryLift, negativeColumnHeadLift,
    negativeColumnSequence_degreeSplitting, weightedColumnTermSplitting]
  change x ≫ weightedHeadSection K p (n + 2) ≫
      ((2 : ℤ).negOnePow • (weightedProductComplex K ε hc hs p).d
        (n + 2) ((n + 1) + 2)) ≫
      weightedColumnRetraction K p (n + 1) ((n + 1) + 2) rfl ≫ Pi.π (X (n + 1)) (i + 1) = 0
  rw [hshift, one_smul, hdegree, weightedProductComplex_d]
  simp only [Category.assoc, weightedColumnRetraction_π,
    bandedDifferential_comp_π_assoc, bandedRow, Preadditive.comp_add,
    weightedHeadSection_π_succ_assoc, CategoryTheory.Limits.zero_comp,
    CategoryTheory.Limits.comp_zero, zero_add]

/-- **Identification of the actual connecting lift with the original mixed map.**

For the original completed column sequence over an Abelian category with
countable products and every $x:A\to(K_p[2])^n$, the exact product readouts
give $\beta(x)=b_p^nx$. No cycle hypothesis is needed for this graded identity.

Source: derived here. -/
theorem negativeColumnBoundaryLift_eq_originalMixed (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n) :
    negativeColumnBoundaryLift K p ε hc hs n x = x ≫ negativeColumnOriginalMixed K p ε hc hs n := by
  apply Pi.hom_ext
  intro i
  cases i with
  | zero => exact negativeColumnBoundaryLift_π_zero K p ε hc hs n x
  | succ i =>
      simp only [negativeColumnBoundaryLift_π_succ, Category.assoc,
        negativeColumnOriginalMixed_π_succ, CategoryTheory.Limits.comp_zero]

/-- **Original mixed insertion is a cycle on quotient cycles.**

For the original column sequence over an Abelian category with countable
products, if $x:A\to(K_p[2])^n$ satisfies $d^nx=0$, then
$d^{n+1}b_p^nx=0$ in the original completed complex $N_{p+1}$.

Source: derived here. -/
theorem negativeColumnOriginalMixed_cycle (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n)
    (hx : x ≫ S.X₃.d n (n + 1) = 0) :
    x ≫ negativeColumnOriginalMixed K p ε hc hs n ≫ S.X₁.d (n + 1) (n + 2) = 0 := by
  rw [← Category.assoc, ← negativeColumnBoundaryLift_eq_originalMixed]
  exact negativeColumnBoundaryLift_cycle K p ε hc hs n x hx

end CochainComplex.NegativeCyclic
