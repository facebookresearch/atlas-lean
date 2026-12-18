/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosHomologyReadout
public import Mathlib.CategoryTheory.Whiskering

/-!
# Actual all-degree native cofinal Roos homology natural isomorphisms

The constructed native cochain homotopy equivalence gives an actual
homology Iso in every integer degree. The original cochain coefficient
square makes these Isos natural in inverse sequences. The inverse component
is the original back-map for every monotone upper choice, by the actual
finite native choice homotopy.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C] [CategoryWithHomology C]

/-- **Actual all-degree native cofinal Roos homology natural Iso.**
$C$ is preadditive with a zero object, countable products and native homology.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding structure and native homology, $s$ is monotone and cofinal,
and $n\in\mathbb Z$. The actual native equivalences give
$H^n\mathcal R(-)\cong H^n\mathcal R(s^*(-))$, natural in arbitrary tower coefficients.
Its components come from the constructed cochain homotopy equivalence, not an assumed model Iso.

Source: derived here.
-/
def nativeRoosCofinalHomologyNatIso (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (n : ℤ) :
    originalRoosComplexFunctor (C := C) ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n ≅
      ((Functor.whiskeringLeft ℕᵒᵖ ℕᵒᵖ C).obj hs.functor.op) ⋙ originalRoosComplexFunctor (C := C) ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n :=
  NatIso.ofComponents (fun A => (nativeRoosCofinalHomotopyEquiv s hs hc A).toHomologyIso n) (by
    intro A B f
    change HomologicalComplex.homologyMap (originalRoosComplexMap f) n ≫
        HomologicalComplex.homologyMap (nativeRoosRestriction s hs B) n =
      HomologicalComplex.homologyMap (nativeRoosRestriction s hs A) n ≫
        HomologicalComplex.homologyMap
          (originalRoosComplexMap (Functor.whiskerLeft hs.functor.op f)) n
    have h := congrArg (fun q => HomologicalComplex.homologyMap q n)
      (nativeRoosRestriction_naturality s hs f)
    simpa only [HomologicalComplex.homologyMap_comp] using h)

/-- **The actual native cofinal homology Iso has the original forward component.**
$C$ is preadditive with a zero object, countable products and native homology.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,s,h_c,n$ have the preceding data and $A$ is an inverse sequence.
The hom component is the actual map $H^n(\rho_s)$ on the original native homology objects.

Source: derived here.
-/
@[simp]
theorem nativeRoosCofinalHomologyNatIso_hom (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (n : ℤ) (A : ℕᵒᵖ ⥤ C) :
    (nativeRoosCofinalHomologyNatIso s hs hc n).hom.app A =
      HomologicalComplex.homologyMap (nativeRoosRestriction s hs A) n := rfl

/-- **The actual native cofinal homology inverse has the original least-above back component.**
$C$ is preadditive with a zero object, countable products and native homology.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,s,h_c,n,A$ have the preceding data and $t$ is the least-above schedule.
The inverse component is $H^n(\beta_{s,t})$ on the actual original native homology objects.

Source: derived here.
-/
@[simp]
theorem nativeRoosCofinalHomologyNatIso_inv (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (n : ℤ) (A : ℕᵒᵖ ⥤ C) :
    (nativeRoosCofinalHomologyNatIso s hs hc n).inv.app A =
      HomologicalComplex.homologyMap
        (nativeRoosBack s (leastCofinalIndex s hc) hs (leastCofinalIndex_monotone s hc)
          (leastCofinalIndex_spec s hc) A) n := rfl

/-- **Every actual upper back-choice gives the same native cofinal homology inverse.**
$C$ is preadditive with a zero object, countable products and native homology.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,s,h_c,n,A$ have the preceding data and $t$ is monotone with $m\le s(t(m))$.
Then the inverse component is $H^n(\beta_{s,t})$, proved by the actual finite choice homotopy.

Source: derived here.
-/
theorem nativeRoosCofinalHomologyNatIso_inv_any (s t : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hc : ∀ n, ∃ k, n ≤ s k)
    (hT : ∀ n, n ≤ s (t n)) (n : ℤ) (A : ℕᵒᵖ ⥤ C) :
    (nativeRoosCofinalHomologyNatIso s hs hc n).inv.app A =
      HomologicalComplex.homologyMap (nativeRoosBack s t hs ht hT A) n := by
  rw [nativeRoosCofinalHomologyNatIso_inv]
  exact (nativeRoosBackChoice_homology s (leastCofinalIndex s hc) t hs
    (leastCofinalIndex_monotone s hc) ht (leastCofinalIndex_spec s hc) hT A n).symm

/-- **Actual arbitrary-choice native cofinal homology back-maps are natural in coefficients.**
$C$ is preadditive with a zero object, countable products and native homology.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,s,t,h_c,h_T,n$ have the preceding data and $f:A\to B$ is an actual tower map.
Then $H^n(s^*f);H^n(\beta_{s,t}^B)=H^n(\beta_{s,t}^A);H^n(f)$ on the original native models.

Source: derived here.
-/
theorem nativeRoosAnyBack_homology_naturality (s t : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hc : ∀ n, ∃ k, n ≤ s k)
    (hT : ∀ n, n ≤ s (t n)) (n : ℤ) {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    HomologicalComplex.homologyMap
          (originalRoosComplexMap (Functor.whiskerLeft hs.functor.op f)) n ≫
        HomologicalComplex.homologyMap (nativeRoosBack s t hs ht hT B) n =
      HomologicalComplex.homologyMap (nativeRoosBack s t hs ht hT A) n ≫
        HomologicalComplex.homologyMap (originalRoosComplexMap f) n := by
  have h := (nativeRoosCofinalHomologyNatIso s hs hc n).inv.naturality f
  change HomologicalComplex.homologyMap
        (originalRoosComplexMap (Functor.whiskerLeft hs.functor.op f)) n ≫
      (nativeRoosCofinalHomologyNatIso s hs hc n).inv.app B =
    (nativeRoosCofinalHomologyNatIso s hs hc n).inv.app A ≫
      HomologicalComplex.homologyMap (originalRoosComplexMap f) n at h
  simpa only [nativeRoosCofinalHomologyNatIso_inv_any s t hs ht hc hT n] using h

end CategoryTheory.Limits
