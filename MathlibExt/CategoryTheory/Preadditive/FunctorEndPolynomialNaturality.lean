/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Integer polynomials in categorical endomorphisms

An additive functor between preadditive categories carries the integer polynomial
$p(b)$ in an endomorphism $b$ to the same polynomial in its original image. The
endomorphism rings may be noncommutative; integer coefficients are central.

Source: derived here.
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable (H : C ⥤ D) [H.Additive] (X : C)

/-- **Integer coefficients survive additive transport.** For an additive functor
$H:\mathcal C\to\mathcal D$ between preadditive categories and $X\in\mathcal C$,
the map on endomorphism rings carries the canonical integer coefficient map to
the canonical integer coefficient map at $H(X)$.

Source: derived here.
-/
theorem mapEndRingHom_comp_intCast :
    (H.mapEndRingHom X).comp (Int.castRingHom (End X)) =
      Int.castRingHom (End (H.obj X)) :=
  RingHom.eq_intCast' _

/-- **The polynomial transport formula.** For an additive functor $H$ between
preadditive categories, $b\in\operatorname{End}(X)$ and $p\in\mathbb Z[T]$,
$H(p(b))=p(H(b))$. Polynomial evaluation uses the actual endomorphism rings;
no commutativity of either ring is required.

Source: derived here.
-/
theorem mapEndRingHom_eval₂ (b : End X) (p : Polynomial ℤ) :
    H.mapEndRingHom X (p.eval₂ (Int.castRingHom (End X)) b) =
      p.eval₂ (Int.castRingHom (End (H.obj X))) (H.mapEndRingHom X b) := by
  simpa only [mapEndRingHom_comp_intCast] using
    Polynomial.hom_eval₂ (Int.castRingHom (End X)) (H.mapEndRingHom X) p b

/-- **The transported polynomial is its original component map.** For additive
$H$, an endomorphism $b$ of $X$ and $p\in\mathbb Z[T]$, the underlying map of
$p(H(b))$ is $H$ applied to the underlying map of $p(b)$.

Source: derived here.
-/
theorem map_polynomialEnd_asHom (b : End X) (p : Polynomial ℤ) :
    H.map (p.eval₂ (Int.castRingHom (End X)) b).asHom =
      (p.eval₂ (Int.castRingHom (End (H.obj X))) (H.mapEndRingHom X b)).asHom := by
  change (H.mapEndRingHom X (p.eval₂ (Int.castRingHom (End X)) b)).asHom = _
  rw [mapEndRingHom_eval₂]

end CategoryTheory.Functor

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **The integer endomorphism is the scalar identity.** For an object $X$ of a
preadditive category and $z\in\mathbb Z$, the underlying morphism of the integer
$z\in\operatorname{End}(X)$ is $z\,1_X$.

Source: derived here.
-/
theorem intCastEnd_asHom (X : C) (z : ℤ) :
    (z : End X).asHom = z • 𝟙 X := by
  rw [show (z : End X) = z • (1 : End X) by simp only [zsmul_eq_mul, mul_one]]
  exact map_zsmul (End.addEquiv (X := X)) z (1 : End X)

/-- **Powers preserve an intertwining map.** For endomorphisms $b$ of $X$ and $c$
of $Y$ in a category, an original morphism $f:X\to Y$ satisfying $bf=fc$ also
satisfies $b^k f=f c^k$. Products use the categorical endomorphism convention.

Source: derived here.
-/
theorem powEnd_intertwining {X Y : C} (b : End X) (c : End Y) (f : X ⟶ Y)
    (hf : b.asHom ≫ f = f ≫ c.asHom) (k : ℕ) :
    (b ^ k).asHom ≫ f = f ≫ (c ^ k).asHom := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, End.mul_asHom, Category.assoc]
    rw [ih, ← Category.assoc, hf, Category.assoc]

/-- **Integer polynomials preserve an intertwining map.** For $b\in\operatorname{End}(X)$,
$c\in\operatorname{End}(Y)$ in a preadditive category and an actual morphism
$f:X\to Y$ satisfying $bf=fc$, every integer polynomial satisfies $p(b)f=fp(c)$.
The endomorphism rings need not be commutative.

Source: derived here.
-/
theorem polynomialEnd_intertwining {X Y : C} (b : End X) (c : End Y) (f : X ⟶ Y)
    (hf : b.asHom ≫ f = f ≫ c.asHom) (p : Polynomial ℤ) :
    (p.eval₂ (Int.castRingHom (End X)) b).asHom ≫ f =
      f ≫ (p.eval₂ (Int.castRingHom (End Y)) c).asHom := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add]
    change ((p.eval₂ (Int.castRingHom (End X)) b).asHom +
        (q.eval₂ (Int.castRingHom (End X)) b).asHom) ≫ f =
      f ≫ ((p.eval₂ (Int.castRingHom (End Y)) c).asHom +
        (q.eval₂ (Int.castRingHom (End Y)) c).asHom)
    simp only [Preadditive.add_comp, Preadditive.comp_add, hp, hq]
  | monomial k z =>
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial]
    change ((z : End X) * b ^ k).asHom ≫ f = f ≫ ((z : End Y) * c ^ k).asHom
    simp only [End.mul_asHom, intCastEnd_asHom, Category.assoc,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id,
      Category.id_comp, powEnd_intertwining b c f hf k]

end CategoryTheory
