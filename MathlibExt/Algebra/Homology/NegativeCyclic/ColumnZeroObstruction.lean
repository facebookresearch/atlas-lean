/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnMixedBoundary
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# The actual mixed-cycle obstruction to a zero connecting class

For the original completed column sequence, a quotient cycle maps under
the native connecting morphism to its original mixed-column cycle class.
That connecting class is zero exactly when the original mixed-cycle map
factors through the kernel of the canonical homology projection.

This is an actual conditional obstruction criterion. It neither assumes
that all such classes vanish nor changes the original cycle maps.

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

/-- **Original mixed-cycle map of a quotient cycle.**

Let $C$ be Abelian with countable products and let original closed
square-zero mixed cochains define $S_p=(N_{p+1}\to N_p[2]\to K_p[2])$.
For a cycle $x:A\to(K_p[2])^n$, the actual map
$z_B(x):A\to Z^{n+1}(N_{p+1})$ corestricts the original mixed insertion.

Source: derived here. -/
def negativeColumnOriginalMixedCycle (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n)
    (hx : x ≫ S.X₃.d n (n + 1) = 0) : A ⟶ S.X₁.cycles (n + 1) :=
  S.X₁.liftCycles (x ≫ negativeColumnOriginalMixed K p ε hc hs n) (n + 2)
    ((ComplexShape.up ℤ).next_eq'
      (ComplexShape.up_mk (n + 1) (n + 2) (by omega)))
    (negativeColumnOriginalMixed_cycle K p ε hc hs n x hx)

/-- **Original mixed-cycle formula for the native connecting map.**

For the original completed column sequence over an Abelian category with
countable products and a quotient cycle $x:A\to(K_p[2])^n$, let $z(x)$ be
its canonical cycle lift and $z_B(x)$ its original mixed-cycle map.
Then $\delta_p^{n,n+1}\pi_H z(x)=\pi_H z_B(x)$.

Source: derived here. -/
theorem negativeColumnConnecting_eq_originalMixedCycle (n : ℤ) {A : C}
    (x : A ⟶ S.X₃.X n) (hx : x ≫ S.X₃.d n (n + 1) = 0) :
    S.X₃.liftCycles x (n + 1)
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk n (n + 1) rfl)) hx ≫ S.X₃.homologyπ n ≫
        negativeColumnConnecting K p ε hc hs n (n + 1) rfl =
      negativeColumnOriginalMixedCycle K p ε hc hs n x hx ≫ S.X₁.homologyπ (n + 1) := by
  have h := negativeColumnConnecting_eq_lift K p ε hc hs n x hx
  simpa only [negativeColumnOriginalMixedCycle,
    negativeColumnBoundaryLift_eq_originalMixed] using h

/-- **Actual zero connecting-class criterion through the original mixed cycle.**

For the original completed column sequence over an Abelian category with
countable products and a quotient cycle $x$, its native connecting class
is zero exactly when the original mixed-cycle class is zero:
$\delta[ x ]=0\iff\pi_H z_B(x)=0$.

Source: derived here. -/
theorem negativeColumnConnecting_zero_iff_originalMixed (n : ℤ) {A : C}
    (x : A ⟶ S.X₃.X n) (hx : x ≫ S.X₃.d n (n + 1) = 0) :
    (S.X₃.liftCycles x (n + 1)
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk n (n + 1) rfl)) hx ≫ S.X₃.homologyπ n ≫
      negativeColumnConnecting K p ε hc hs n (n + 1) rfl = 0) ↔
    negativeColumnOriginalMixedCycle K p ε hc hs n x hx ≫ S.X₁.homologyπ (n + 1) = 0 := by
  rw [negativeColumnConnecting_eq_originalMixedCycle]

/-- **Actual kernel factor of a zero connecting-class obstruction.**

For the original completed column sequence and quotient cycle $x$, assume
its native connecting class is zero. Then the original mixed-cycle map
$z_B(x)$ has a canonical factor through $\ker(\pi_H)$ in
$Z^{n+1}(N_{p+1})$. This assumption concerns only the stated original class.

Source: derived here. -/
def negativeColumnZeroKernelLift (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n)
    (hx : x ≫ S.X₃.d n (n + 1) = 0)
    (hzero : S.X₃.liftCycles x (n + 1)
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk n (n + 1) rfl)) hx ≫ S.X₃.homologyπ n ≫
      negativeColumnConnecting K p ε hc hs n (n + 1) rfl = 0) :
    A ⟶ kernel (S.X₁.homologyπ (n + 1)) :=
  kernel.lift _ (negativeColumnOriginalMixedCycle K p ε hc hs n x hx)
    ((negativeColumnConnecting_zero_iff_originalMixed K p ε hc hs n x hx).1 hzero)

/-- **Original cycle readout of the kernel factor.**

For a zero native connecting class of the original quotient cycle $x$,
the canonical factor $k_x:A\to\ker(\pi_H)$ retains the actual original
mixed cycle: $\iota_{\ker}k_x=z_B(x)$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativeColumnZeroKernelLift_ι (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n)
    (hx : x ≫ S.X₃.d n (n + 1) = 0)
    (hzero : S.X₃.liftCycles x (n + 1)
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk n (n + 1) rfl)) hx ≫ S.X₃.homologyπ n ≫
      negativeColumnConnecting K p ε hc hs n (n + 1) rfl = 0) :
    negativeColumnZeroKernelLift K p ε hc hs n x hx hzero ≫
        kernel.ι (S.X₁.homologyπ (n + 1)) =
      negativeColumnOriginalMixedCycle K p ε hc hs n x hx :=
  kernel.lift_ι _ _

/-- **Actual kernel-factor criterion for a zero original connecting class.**

For the original completed column sequence and a quotient cycle $x$,
the native connecting class is zero exactly when its original mixed-cycle
map factors through the actual kernel inclusion:
$\delta[x]=0\iff\exists k,\ \iota_{\ker}k=z_B(x)$.

Source: derived here. -/
theorem negativeColumnConnecting_zero_iff_kernelFactor (n : ℤ) {A : C}
    (x : A ⟶ S.X₃.X n) (hx : x ≫ S.X₃.d n (n + 1) = 0) :
    (S.X₃.liftCycles x (n + 1)
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk n (n + 1) rfl)) hx ≫ S.X₃.homologyπ n ≫
      negativeColumnConnecting K p ε hc hs n (n + 1) rfl = 0) ↔
    ∃ k : A ⟶ kernel (S.X₁.homologyπ (n + 1)),
      k ≫ kernel.ι (S.X₁.homologyπ (n + 1)) =
        negativeColumnOriginalMixedCycle K p ε hc hs n x hx := by
  constructor
  · intro hzero
    exact ⟨negativeColumnZeroKernelLift K p ε hc hs n x hx hzero,
      negativeColumnZeroKernelLift_ι K p ε hc hs n x hx hzero⟩
  · rintro ⟨k, hk⟩
    rw [negativeColumnConnecting_eq_originalMixedCycle, ← hk, Category.assoc,
      kernel.condition, CategoryTheory.Limits.comp_zero]

end CochainComplex.NegativeCyclic
