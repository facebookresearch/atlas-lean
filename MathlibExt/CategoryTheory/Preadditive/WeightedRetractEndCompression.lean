/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Endomorphism compression through an actual retract and its centralizer

For an actual retract $X\triangleleft Y$ in a preadditive category, with maps
$s:X\to Y$, $t:Y\to X$ and $t\circ s=1$, compression sends $a$ to $t\circ a\circ s$ and is additive.
It does not preserve arbitrary products. Commutation with the actual projector $p=s\circ t$
earns the multiplication law, and the native centralizer of $p$ therefore acts on $X$
through a genuine ring homomorphism. The condition concerns original morphisms rather
than an expected multiplication outcome, and no commutative endomorphism ring is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y : C} (r : Retract X Y)

/-- **The original inclusion and retraction give an actual projector on the larger object.**
For $s:X\to Y$, $t:Y\to X$ with $t\circ s=1_X$ in a preadditive category, let $p=s\circ t$
as an endomorphism of $Y$. This retains the actual original maps of the given retract.

Source: derived here.
-/
def retractEndProjector : End Y := End.of (r.r ≫ r.i)

/-- **The actual larger-object retract projector is idempotent.**
For an original retract $X\triangleleft Y$ in a preadditive category, the endomorphism
$p=s\circ t$ satisfies $p^2=p$ by the literal equation $t\circ s=1_X$.

Source: derived here.
-/
theorem retractEndProjector_idempotent : retractEndProjector r * retractEndProjector r =
    retractEndProjector r := by
  apply End.ext
  change (r.r ≫ r.i) ≫ (r.r ≫ r.i) = r.r ≫ r.i
  simp only [Category.assoc, Retract.retract_assoc, Category.id_comp]

/-- **Compression along an actual retract is an additive map of endomorphism groups.**
For a retract $X\triangleleft Y$ with original $s,t$ in a preadditive category,
$a\mapsto t\circ a\circ s$ gives $\operatorname{End}(Y)\to\operatorname{End}(X)$ as an
additive homomorphism. The unrestricted multiplication law is not asserted.

Source: derived here.
-/
def retractEndCompression : End Y →+ End X where
  toFun a := End.of (r.i ≫ a.asHom ≫ r.r)
  map_zero' := by
    apply End.ext
    change r.i ≫ (0 : Y ⟶ Y) ≫ r.r = 0
    rw [zero_comp, comp_zero]
  map_add' a b := by
    apply End.ext
    change r.i ≫ (a.asHom + b.asHom) ≫ r.r =
      (r.i ≫ a.asHom ≫ r.r) + (r.i ≫ b.asHom ≫ r.r)
    rw [Preadditive.add_comp, Preadditive.comp_add]

/-- **Compression retains the original three-arrow endomorphism formula.**
For an actual retract $X\triangleleft Y$, the underlying arrow of the compressed
endomorphism $a$ is precisely $t\circ a\circ s$, in that original categorical order.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem retractEndCompression_asHom (a : End Y) :
    (retractEndCompression r a).asHom = r.i ≫ a.asHom ≫ r.r := rfl

/-- **Compression preserves the identity through the actual retract equation.**
For $X\triangleleft Y$ in a preadditive category, compressing $1_Y$ gives $1_X$,
using only the original relation $t\circ s=1_X$.

Source: derived here.
-/
theorem retractEndCompression_one : retractEndCompression r 1 = 1 := by
  apply End.ext
  change r.i ≫ 𝟙 Y ≫ r.r = 𝟙 X
  rw [Category.id_comp, r.retract]

/-- **The actual larger projector compresses to the original identity on the smaller object.**
For the given retract $X\triangleleft Y$, the original projector $p=s\circ t$ satisfies
$t\circ p\circ s=1_X$. Its complementary endomorphism $1-p$ therefore compresses to zero.

Source: derived here.
-/
theorem retractEndCompression_projector :
    retractEndCompression r (retractEndProjector r) = 1 := by
  apply End.ext
  change r.i ≫ (r.r ≫ r.i) ≫ r.r = 𝟙 X
  simp only [Category.assoc, r.retract, Retract.retract_assoc,
    Category.id_comp, Category.comp_id]

/-- **The actual complement of the retract projector compresses to zero.**
For an original retract $X\triangleleft Y$ in a preadditive category, the additive
compression sends $1-s\circ t$ to $1_X-1_X=0$.

Source: derived here.
-/
theorem retractEndCompression_complement :
    retractEndCompression r (1 - retractEndProjector r) = 0 := by
  rw [map_sub, retractEndCompression_one, retractEndCompression_projector, sub_self]

/-- **One actual projector-commutation condition earns the compression multiplication law.**
For $X\triangleleft Y$, let $p=s\circ t$ and let $a,b\in\operatorname{End}(Y)$.
If $a$ commutes with $p$, then $c(ab)=c(a)c(b)$. The second factor $b$ is unrestricted;
the proof moves the original intermediate projector through $a$ and uses $t\circ s=1_X$.

Source: derived here.
-/
theorem retractEndCompression_mul (a b : End Y) (h : Commute a (retractEndProjector r)) :
    retractEndCompression r (a * b) = retractEndCompression r a * retractEndCompression r b := by
  apply End.ext
  change r.i ≫ b.asHom ≫ a.asHom ≫ r.r =
    (r.i ≫ b.asHom ≫ r.r) ≫ (r.i ≫ a.asHom ≫ r.r)
  have hc : (r.r ≫ r.i) ≫ a.asHom = a.asHom ≫ (r.r ≫ r.i) :=
    congrArg End.asHom h.eq
  symm
  calc
    (r.i ≫ b.asHom ≫ r.r) ≫ (r.i ≫ a.asHom ≫ r.r) =
        r.i ≫ b.asHom ≫ ((r.r ≫ r.i) ≫ a.asHom) ≫ r.r := by
      simp only [Category.assoc]
    _ = r.i ≫ b.asHom ≫ (a.asHom ≫ (r.r ≫ r.i)) ≫ r.r := by rw [hc]
    _ = r.i ≫ b.asHom ≫ a.asHom ≫ r.r := by
      simp only [Category.assoc, r.retract, Category.comp_id]

/-- **The native centralizer of the actual retract projector acts by a genuine ring map.**
For $X\triangleleft Y$ in a preadditive category and $p=s\circ t$, compression restricts to
$\operatorname{Cent}(p)\to\operatorname{End}(X)$ as a ring homomorphism. Its
multiplication law is earned from the original commutation relations, not assumed for
arbitrary larger-object endomorphisms.

Source: derived here.
-/
def retractCentralizerAction :
    Subring.centralizer ({retractEndProjector r} : Set (End Y)) →+* End X where
  toFun a := retractEndCompression r a.val
  map_zero' := map_zero _
  map_one' := retractEndCompression_one r
  map_add' a b := map_add _ _ _
  map_mul' a b := by
    apply retractEndCompression_mul r a.val b.val
    exact ((Subring.mem_centralizer_iff.mp a.property)
      (retractEndProjector r) (by simp)).symm

/-- **Compatible original endomorphism powers descend through the actual retract.**
For a retract $X\triangleleft Y$ and $a$ commuting with the actual projector $s\circ t$,
compression satisfies $c(a^n)=c(a)^n$ for every natural $n$. No commutativity of the
endomorphism ring or nilpotence conclusion is assumed.

Source: derived here.
-/
theorem retractEndCompression_pow (a : End Y) (h : Commute a (retractEndProjector r))
    (n : ℕ) : retractEndCompression r (a ^ n) = (retractEndCompression r a) ^ n := by
  induction n with
  | zero => simp only [pow_zero, retractEndCompression_one]
  | succ n ih =>
    rw [pow_succ', retractEndCompression_mul r a (a ^ n) h, ih, pow_succ']

/-- **Nilpotence of a compatible larger coefficient reflects to its compressed action.**
For $a$ commuting with the original projector of $X\triangleleft Y$, if the actual
larger endomorphism satisfies $a^n=0$, then its compressed action satisfies $c(a)^n=0$.
The conclusion is earned from the original power equation and the centralizer action.

Source: derived here.
-/
theorem retractEndCompression_pow_zero (a : End Y) (h : Commute a (retractEndProjector r))
    (n : ℕ) (hz : a ^ n = 0) : (retractEndCompression r a) ^ n = 0 := by
  rw [← retractEndCompression_pow r a h n, hz, map_zero]

end CategoryTheory.Limits.WeightedKernel
