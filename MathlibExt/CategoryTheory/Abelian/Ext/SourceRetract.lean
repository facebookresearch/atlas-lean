/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Retract

/-!
# Native Ext restriction along an original split source

Let `C` be abelian, with independently chosen object, morphism and Ext universes.
An actual retract `r : Retract X Y` gives maps
\(R:\operatorname{Ext}^n(Y,Z)\to\operatorname{Ext}^n(X,Z)\) and
\(E:\operatorname{Ext}^n(X,Z)\to\operatorname{Ext}^n(Y,Z)\), defined by native
degree-zero Yoneda precomposition with `r.i` and `r.r`. The equality \(RE=1\)
comes from the original equation \(r.r\circ r.i=1_X\).

Every target and degree is retained. Positive-degree right Yoneda products commute
with these maps by native associativity. No resolution comparison is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Abelian.Ext

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z T : C} (r : Retract X Y) (n : ℕ)

/-- **Restriction uses the original split inclusion.**
For an abelian `C`, actual `r : Retract X Y`, target `Z` and degree `n`, set
\(R(\alpha)=[r.i]\mathbin{\smile}\alpha\).

Source: derived here.
-/
def sourceRestriction (Z : C) : Ext.{w} Y Z n →+ Ext.{w} X Z n :=
  (mk₀ r.i).precomp Z (zero_add n)

/-- **Extension uses the original split projection.**
With the same `C`, `r`, `Z` and `n`, set
\(E(\beta)=[r.r]\mathbin{\smile}\beta\).

Source: derived here.
-/
def sourceExtension (Z : C) : Ext.{w} X Z n →+ Ext.{w} Y Z n :=
  (mk₀ r.r).precomp Z (zero_add n)

/-- **The restriction reader is native Yoneda composition.**
For `α : Ext Y Z n`, \(R(\alpha)=[r.i]\smile\alpha\).

Source: derived here.
-/
@[simp]
theorem sourceRestriction_apply (α : Ext.{w} Y Z n) :
    sourceRestriction r n Z α = (mk₀ r.i).comp α (zero_add n) := rfl

/-- **The extension reader is native Yoneda composition.**
For `β : Ext X Z n`, \(E(\beta)=[r.r]\smile\beta\).

Source: derived here.
-/
@[simp]
theorem sourceExtension_apply (β : Ext.{w} X Z n) :
    sourceExtension r n Z β = (mk₀ r.r).comp β (zero_add n) := rfl

/-- **Restriction after extension is identity in every degree.**
For the actual retract and `β : Ext X Z n`, \(R(E\beta)=\beta\).

Source: derived here.
-/
@[simp]
theorem sourceRestriction_extension (β : Ext.{w} X Z n) :
    sourceRestriction r n Z (sourceExtension r n Z β) = β := by
  change (mk₀ r.i).comp ((mk₀ r.r).comp β (zero_add n)) (zero_add n) = β
  rw [mk₀_comp_mk₀_assoc, r.retract, mk₀_id_comp]

/-- **The original restriction is a split surjection.**
For `r`, `Z` and `n`, \(R\circ E=1\) as additive maps.

Source: derived here.
-/
theorem sourceRestriction_comp_extension :
    (sourceRestriction r n Z).comp (sourceExtension r n Z) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro β
  exact sourceRestriction_extension r n β

/-- **Extension is injective without a projectivity assumption.**
The actual left inverse \(R\) makes \(E\) injective for every `Z` and `n`.

Source: derived here.
-/
theorem sourceExtension_injective : Function.Injective (sourceExtension r n Z) :=
  (show Function.LeftInverse (sourceRestriction r n Z) (sourceExtension r n Z) from
    sourceRestriction_extension r n).injective

/-- **Every smaller Ext class has an original larger lift.**
The actual extension gives surjectivity of \(R\) for `r`, `Z` and `n`.

Source: derived here.
-/
theorem sourceRestriction_surjective : Function.Surjective (sourceRestriction r n Z) :=
  (show Function.RightInverse (sourceExtension r n Z) (sourceRestriction r n Z) from
    sourceRestriction_extension r n).surjective

/-- **The original larger projector is extension after restriction.**
For `α : Ext Y Z n`, \(E(R\alpha)=[r.i\circ r.r]\smile\alpha\).
The displayed source morphism uses Lean's diagrammatic order.

Source: derived here.
-/
theorem sourceExtension_restriction (α : Ext.{w} Y Z n) :
    sourceExtension r n Z (sourceRestriction r n Z α) =
      (mk₀ (r.r ≫ r.i)).comp α (zero_add n) := by
  exact mk₀_comp_mk₀_assoc r.r r.i α

/-- **The larger Ext projector is idempotent.**
For `r`, `Z`, `n` and `α`, \((ER)(ER\alpha)=ER\alpha\).

Source: derived here.
-/
theorem sourceProjector_idempotent (α : Ext.{w} Y Z n) :
    sourceExtension r n Z (sourceRestriction r n Z
      (sourceExtension r n Z (sourceRestriction r n Z α))) =
        sourceExtension r n Z (sourceRestriction r n Z α) := by
  rw [sourceRestriction_extension]

/-- **Restriction commutes with every right Yoneda product.**
For `α : Ext Y Z n`, `β : Ext Z T m` and `h : n + m = k`,
\(R(\alpha\smile\beta)=R(\alpha)\smile\beta\).

Source: derived here.
-/
theorem sourceRestriction_comp {m k : ℕ} (α : Ext.{w} Y Z n)
    (β : Ext.{w} Z T m) (h : n + m = k) :
    sourceRestriction r k T (α.comp β h) =
      (sourceRestriction r n Z α).comp β h := by
  exact (comp_assoc (mk₀ r.i) α β (zero_add n) h (by simpa using h)).symm

/-- **Extension commutes with every right Yoneda product.**
For `α : Ext X Z n`, `β : Ext Z T m` and `h : n + m = k`,
\(E(\alpha\smile\beta)=E(\alpha)\smile\beta\).

Source: derived here.
-/
theorem sourceExtension_comp {m k : ℕ} (α : Ext.{w} X Z n)
    (β : Ext.{w} Z T m) (h : n + m = k) :
    sourceExtension r k T (α.comp β h) =
      (sourceExtension r n Z α).comp β h := by
  exact (comp_assoc (mk₀ r.r) α β (zero_add n) h (by simpa using h)).symm

/-- **Restriction vanishes precisely on classes killed by the original inclusion.**
For `α : Ext Y Z n`, \(R\alpha=0\) iff \([r.i]\smile\alpha=0\).

Source: derived here.
-/
theorem sourceRestriction_eq_zero_iff (α : Ext.{w} Y Z n) :
    sourceRestriction r n Z α = 0 ↔ (mk₀ r.i).comp α (zero_add n) = 0 := Iff.rfl

end CategoryTheory.Abelian.Ext
