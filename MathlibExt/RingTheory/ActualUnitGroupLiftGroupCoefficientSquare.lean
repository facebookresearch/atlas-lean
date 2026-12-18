/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ActualUnitGroupLiftClassificationNaturality

/-!
# Original group restriction and actual ring coefficients form a mixed lift square

Restricting the original group representation pulls back its quotient-lift fiber and
crossed ideal coefficients. This actual group operation commutes with coefficient
ring transport and with the original explicit lift classification.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uH uG uR uS

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients

variable {H : Type uH} [Group H] {G : Type uG} [Group G]
variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **Original group restriction pulls back the actual quotient-lift fiber.**
Fix groups \(H,G\), an arbitrary ring \(R\), a two-sided ideal \(I\),
a group map \(k:H\to G\), and \(v:G\to R^\times\).
For a quotient lift \(m\) of \(v\), group restriction gives the actual lift
\(m\circ k\) of \(v\circ k\), with
\[\overline{m(k(y))}=\overline{v(k(y))}\quad(y\in H).\]

Source: derived here.
-/
def restrictedUnitGroupLiftFiber (I : Ideal R) [I.IsTwoSided]
    (k : H →* G) (v : G →* Rˣ) :
    {m : G →* Rˣ // ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)} →
      {m : H →* Rˣ // ∀ y : H, idealUnitReduction I (m y) =
        idealUnitReduction I (v.comp k y)} := fun m =>
  ⟨m.val.comp k, fun y => m.property (k y)⟩

/-- **Original group restriction pulls back actual crossed ideal coefficients.**
Fix groups \(H,G\), an arbitrary ring \(R\), a two-sided ideal \(I\),
\(k:H\to G\), and \(v:G\to R^\times\). A crossed coefficient
\(a:G\to I\) pulls back to \(a\circ k\), retaining
\[(a\circ k)(1)=0,\qquad
(a\circ k)(xy)=(a\circ k)(x)+v(k(x))(a\circ k)(y)v(k(x))^{-1}.\]

Source: derived here.
-/
def restrictedUnitGroupCrossedCoefficientFiber (I : Ideal R) [I.IsTwoSided]
    (k : H →* G) (v : G →* Rˣ) :
    {a : G → I // a 1 = 0 ∧ ∀ x y : G, a (x * y) =
      a x + unitIdealConjugation I (v x) (a y)} →
      {a : H → I // a 1 = 0 ∧ ∀ x y : H, a (x * y) =
        a x + unitIdealConjugation I (v.comp k x) (a y)} := fun a =>
  ⟨fun y => a.val (k y), by simpa only [map_one] using a.property.1,
    fun x y => by simpa only [map_mul, MonoidHom.comp_apply] using
      a.property.2 (k x) (k y)⟩

/-- **Group restriction retains the original recovered ideal coefficient.**
Fix groups \(H,G\), an arbitrary ring \(R\), a two-sided ideal \(I\)
whose pairwise products vanish, and \(k:H\to G\).
For original unit-group maps \(m,v:G\to R^\times\) with equal reductions,
let \(a_{m,v}(x)\in I\) be the original recovered ideal coefficient.
Then
\[a_{m\circ k,v\circ k}(y)=a_{m,v}(k(y)).\]
Both sides retain the actual unit difference \(m(k(y))v(k(y))^{-1}-1\).

Source: derived here.
-/
theorem actualUnitLiftIdealCoefficient_groupRestriction (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (k : H →* G) (m v : G →* Rˣ)
    (hm : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)) (y : H) :
    actualUnitLiftIdealCoefficient I hI (m.comp k) (v.comp k)
        (fun x => hm (k x)) y = actualUnitLiftIdealCoefficient I hI m v hm (k y) := by
  apply Subtype.ext
  rw [actualUnitLiftIdealCoefficient_value, actualUnitLiftIdealCoefficient_value]

/-- **The actual classification square commutes with original group restriction.**
Fix groups \(H,G\), an arbitrary ring \(R\), a two-sided square-zero ideal
\(I\), and \(k:H\to G\). Let \(C_v\) denote the original lift
classification for \(v:G\to R^\times\), and \(L_k,A_k\) the restriction
maps on lifts and crossed coefficients. For every quotient lift \(m\),
\[C_{v\circ k}(L_k(m))=A_k(C_v(m)).\]
This compares the original recovered coefficients, with no assumed commutative-square result.

Source: derived here.
-/
theorem actualUnitGroupLiftCrossedCoefficientEquiv_groupRestriction
    (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (k : H →* G) (v : G →* Rˣ)
    (m : {m : G →* Rˣ // ∀ x : G, idealUnitReduction I (m x) =
      idealUnitReduction I (v x)}) :
    actualUnitGroupLiftCrossedCoefficientEquiv I hI (v.comp k)
        (restrictedUnitGroupLiftFiber I k v m) =
      restrictedUnitGroupCrossedCoefficientFiber I k v
        (actualUnitGroupLiftCrossedCoefficientEquiv I hI v m) := by
  apply Subtype.ext
  funext y
  exact actualUnitLiftIdealCoefficient_groupRestriction I hI k m.val v m.property y

/-- **Actual coefficient ring transport commutes with original group restriction.**
Fix groups \(H,G\), arbitrary rings \(R,S\), two-sided ideals \(I,J\),
\(f:R\to S\) with \(I\subseteq f^{-1}(J)\), and \(k:H\to G\).
Write \(L_f,L_k\) for actual ring transport and original group restriction on
quotient-lift fibers. For \(v:G\to R^\times\) and each original quotient lift \(m\),
\[L_f(L_k(m))=L_k(L_f(m)).\]
The common value is exactly \(\mathrm{Units}(f)\circ m\circ k\).

Source: derived here.
-/
theorem mappedUnitGroupLiftFiber_groupRestriction (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (k : H →* G) (v : G →* Rˣ)
    (m : {m : G →* Rˣ // ∀ x : G, idealUnitReduction I (m x) =
      idealUnitReduction I (v x)}) :
    mappedUnitGroupLiftFiber I J f h (v.comp k) (restrictedUnitGroupLiftFiber I k v m) =
      restrictedUnitGroupLiftFiber J k (mappedUnitGroupBase f v)
        (mappedUnitGroupLiftFiber I J f h v m) := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro y
  rfl

end MathlibExt.UnitGroupLiftReconstruction
