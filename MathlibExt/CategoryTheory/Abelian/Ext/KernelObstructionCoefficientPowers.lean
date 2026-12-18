/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionCoefficientIntertwining

/-!
# Powers, original inverses and nilpotence of actual obstruction coefficients

The actual diagram coefficient representation acts on every graded quotient
through its original mapped endomorphism. Its zero, negative, powers and
mutual-inverse laws follow from the already-proved ring action equations.
An actual nilpotent coefficient therefore kills its original iterated action.
Original source/coefficients intertwiners transport every such iteration.

No coefficient action or nilpotent output is assumed as a proof premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.KernelObstructionDiagram

universe u v w uA uB

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (r : Retract X Y) {A : Type uA} [Ring A]
  (S : KernelObstructionDiagram C) (ρ : A →+* End S)

/-- **The actual zero coefficient is zero on every original obstruction quotient.**
For actual `r,S,ρ`, degree `m` and `z ∈ Q_rᵐ(S)`, \(0\cdot z=0\).

Source: native ring-map zero and additive quotient-functor zero.
-/
theorem quotientCoefficient_zero (m : ℕ) (z : (quotientFunctor r m).obj S) :
    quotientCoefficient r S ρ m 0 z = 0 := by
  simp [quotientCoefficient]

/-- **The actual coefficient sends the original zero quotient class to zero.**
For actual `r,S,ρ` and `a ∈ A`, \(a\cdot0=0\).

Source: the native additive group homomorphism of the coefficient map.
-/
theorem quotientCoefficient_zero_class (m : ℕ) (a : A) :
    quotientCoefficient r S ρ m a 0 = 0 :=
  (((quotientFunctor r m).map (ρ a).asHom).hom).map_zero

/-- **An actual negative coefficient is the negative original coefficient action.**
For actual `r,S,ρ`, \((-a)\cdot z=-(a\cdot z)\).

Source: native ring-map negation and additive quotient-functor negation.
-/
theorem quotientCoefficient_neg (m : ℕ) (a : A) (z : (quotientFunctor r m).obj S) :
    quotientCoefficient r S ρ m (-a) z = -quotientCoefficient r S ρ m a z := by
  simp [quotientCoefficient]

/-- **Actual coefficient subtraction is subtraction of the original quotient actions.**
For actual `r,S,ρ`, \((a-b)\cdot z=a\cdot z-b\cdot z\).

Source: actual coefficient addition and negation.
-/
theorem quotientCoefficient_sub (m : ℕ) (a b : A) (z : (quotientFunctor r m).obj S) :
    quotientCoefficient r S ρ m (a - b) z =
      quotientCoefficient r S ρ m a z - quotientCoefficient r S ρ m b z := by
  simp only [sub_eq_add_neg, quotientCoefficient_add, quotientCoefficient_neg]

/-- **The original coefficient power is its actual iterated quotient action.**
For actual `r,S,ρ`, degree `m`, `a ∈ A` and `n ∈ ℕ`,
\(a^n\cdot z=(a\cdot-)^{[n]}(z)\).

Source: the actual coefficient unit/multiplication laws and native function iteration.
-/
theorem quotientCoefficient_pow (m : ℕ) (a : A) (n : ℕ)
    (z : (quotientFunctor r m).obj S) :
    quotientCoefficient r S ρ m (a ^ n) z = (quotientCoefficient r S ρ m a)^[n] z := by
  induction n generalizing z with
  | zero => simp only [pow_zero, quotientCoefficient_one, Function.iterate_zero_apply]
  | succ n ih =>
      rw [pow_succ, quotientCoefficient_mul, ih, Function.iterate_succ_apply]

/-- **An actual nilpotent coefficient kills its original iterated quotient action.**
For actual `r,S,ρ`, if \(a^n=0\), then \((a\cdot-)^{[n]}(z)=0\).
Nilpotence is an original ring fact, not an assumed quotient outcome.

Source: the actual coefficient power and zero laws.
-/
theorem quotientCoefficient_iterate_zero_of_nilpotent (m : ℕ) (a : A) (n : ℕ)
    (ha : a ^ n = 0) (z : (quotientFunctor r m).obj S) :
    (quotientCoefficient r S ρ m a)^[n] z = 0 := by
  rw [← quotientCoefficient_pow, ha, quotientCoefficient_zero]

/-- **Original mutual inverse coefficients give actual inverse quotient maps.**
For actual `r,S,ρ`, `a,b ∈ A` with \(ab=ba=1\),
\(a\cdot(b\cdot z)=z\) and \(b\cdot(a\cdot z)=z\).

Source: the original ring inverses and actual coefficient multiplication.
-/
theorem quotientCoefficient_mutual_inverse (m : ℕ) (a b : A)
    (hab : a * b = 1) (hba : b * a = 1) (z : (quotientFunctor r m).obj S) :
    quotientCoefficient r S ρ m a (quotientCoefficient r S ρ m b z) = z ∧
      quotientCoefficient r S ρ m b (quotientCoefficient r S ρ m a z) = z := by
  constructor
  · rw [← quotientCoefficient_mul, hab, quotientCoefficient_one]
  · rw [← quotientCoefficient_mul, hba, quotientCoefficient_one]

/-- **An original invertible coefficient acts bijectively on the actual graded quotient.**
For actual `r,S,ρ`, `a,b` with \(ab=ba=1\), the original action \(a\cdot-\)
is bijective. The inverse is the actual action \(b\cdot-\).

Source: the original mutual inverse equations.
-/
theorem quotientCoefficient_bijective_of_inverse (m : ℕ) (a b : A)
    (hab : a * b = 1) (hba : b * a = 1) :
    Function.Bijective (quotientCoefficient r S ρ m a) := by
  constructor
  · intro z z' h
    have hz := congrArg (quotientCoefficient r S ρ m b) h
    rw [(quotientCoefficient_mutual_inverse r S ρ m a b hab hba z).2,
      (quotientCoefficient_mutual_inverse r S ρ m a b hab hba z').2] at hz
    exact hz
  · intro z
    exact ⟨quotientCoefficient r S ρ m b z,
      (quotientCoefficient_mutual_inverse r S ρ m a b hab hba z).1⟩

/-- **The actual range comparison intertwines every original coefficient iteration.**
For actual `r,S,ρ`, `n₀+1=m`, coefficient `a` and iterate `k`, the image of
\((a\cdot-)^{[k]}z\) is the `k`-fold original range-component action.

Source: the earned range coefficient square and native iteration.
-/
theorem quotientCoefficient_iterate_range {n₀ m : ℕ} (h : n₀ + 1 = m)
    (a : A) (k : ℕ) (z : (quotientFunctor r m).obj S) :
    ((quotientRangeIso r h).hom.app S).hom ((quotientCoefficient r S ρ m a)^[k] z) =
      (((rangeFunctor r h).map (ρ a).asHom).hom)^[k]
        (((quotientRangeIso r h).hom.app S).hom z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply,
        quotientCoefficient_range_square]

end CategoryTheory.Abelian.Ext.KernelObstructionDiagram
