/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionDiagramFunctors
public import MathlibExt.CategoryTheory.Preadditive.FunctorEnd

/-!
# Actual additive and coefficient laws for the graded obstruction quotients

The specific killed, range and quotient functors preserve addition of the
original compatible sequence maps. An actual ring representation in the
endomorphisms of one diagram therefore acts on its obstruction quotient.
The action laws and the coefficient square with the earned range Iso are
proved from actual native functor maps and endomorphism multiplication.

No coefficient map, module law or coefficient comparison is assumed as input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.KernelObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (r : Retract X Y)

/-- **The original killed-class functor is additive in actual sequence morphisms.**
For actual compatible maps `a,b`, \(T(a+b)=T(a)+T(b)\).

Source: native `mk₀` additivity and right coefficient composition.
-/
instance killedFunctor_additive (m : ℕ) : (killedFunctor r m).Additive where
  map_add := fun {S T} {a b} => by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro k
    apply Subtype.ext
    change k.val.val.comp (mk₀ (a.val.1.τ₂ + b.val.1.τ₂)) (add_zero m) =
      k.val.val.comp (mk₀ a.val.1.τ₂) (add_zero m) +
        k.val.val.comp (mk₀ b.val.1.τ₂) (add_zero m)
    rw [mk₀_add, comp_add]

/-- **The original image/boundary range functor is additive in actual sequence morphisms.**
For `n+1=m` and actual compatible `a,b`, \(J(a+b)=J(a)+J(b)\).

Source: native coefficient additivity on the actual image component.
-/
instance rangeFunctor_additive {n m : ℕ} (h : n + 1 = m) : (rangeFunctor r h).Additive where
  map_add := fun {S T} {a b} => by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro k
    apply Subtype.ext
    change k.val.val.comp (mk₀ (a.val.1.τ₃ + b.val.1.τ₃)) (add_zero m) =
      k.val.val.comp (mk₀ a.val.1.τ₃) (add_zero m) +
        k.val.val.comp (mk₀ b.val.1.τ₃) (add_zero m)
    rw [mk₀_add, comp_add]

/-- **The native obstruction quotient functor is additive on actual sequence maps.**
For compatible original `a,b`, \(Q(a+b)=Q(a)+Q(b)\).
The proof uses original quotient representatives and coefficient additivity.

Source: native quotient addition and the actual killed-class map.
-/
instance quotientFunctor_additive (m : ℕ) : (quotientFunctor r m).Additive where
  map_add := fun {S T} {a b} => by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    refine Quotient.inductionOn' z ?_
    intro k
    rw [SourceKernelObstruction.quotientSequenceMap_mk,
      SourceKernelObstruction.quotientSequenceMap_mk,
      SourceKernelObstruction.quotientSequenceMap_mk, ← QuotientAddGroup.mk_add]
    apply congrArg QuotientAddGroup.mk
    apply Subtype.ext
    change k.val.val.comp (mk₀ (a.val.1.τ₂ + b.val.1.τ₂)) (add_zero m) =
      k.val.val.comp (mk₀ a.val.1.τ₂) (add_zero m) +
        k.val.val.comp (mk₀ b.val.1.τ₂) (add_zero m)
    rw [mk₀_add, comp_add]

variable {A : Type uA} [Ring A] (S : KernelObstructionDiagram C) (ρ : A →+* End S)

/-- **The actual diagram coefficient acts by its original mapped quotient endomorphism.**
For a ring `A`, actual `ρ : A → End S`, and `z ∈ Q_rᵐ(S)`,
\(a\cdot z=Q_r^m(\rho(a))(z)\).

Source: the native coefficient-end map of the additive quotient functor.
-/
def quotientCoefficient (m : ℕ) (a : A) (z : (quotientFunctor r m).obj S) :
    (quotientFunctor r m).obj S := ((quotientFunctor r m).map (ρ a).asHom).hom z

/-- **The original unit coefficient is the identity on the obstruction quotient.**
For actual `r,S,ρ`, \(1\cdot z=z\).

Source: the actual ring representation and native functor identity map.
-/
theorem quotientCoefficient_one (m : ℕ) (z : (quotientFunctor r m).obj S) :
    quotientCoefficient r S ρ m 1 z = z := by
  simp [quotientCoefficient]

/-- **Actual coefficient addition distributes on the original quotient.**
For actual `r,S,ρ` and `a,b ∈ A`, \((a+b)\cdot z=a\cdot z+b\cdot z\).

Source: native ring-map and quotient-functor additivity.
-/
theorem quotientCoefficient_add (m : ℕ) (a b : A) (z : (quotientFunctor r m).obj S) :
    quotientCoefficient r S ρ m (a + b) z =
      quotientCoefficient r S ρ m a z + quotientCoefficient r S ρ m b z := by
  simp [quotientCoefficient, Functor.map_add]

/-- **Actual coefficient multiplication retains the original categorical End order.**
For actual `r,S,ρ`, \((ab)\cdot z=a\cdot(b\cdot z)\).
Native End multiplication corresponds to the morphism order `ρ(b) ≫ ρ(a)`.

Source: native End multiplication and quotient-functor composition.
-/
theorem quotientCoefficient_mul (m : ℕ) (a b : A) (z : (quotientFunctor r m).obj S) :
    quotientCoefficient r S ρ m (a * b) z =
      quotientCoefficient r S ρ m a (quotientCoefficient r S ρ m b z) := by
  simp [quotientCoefficient, Functor.map_comp]

/-- **An actual coefficient endomorphism is additive on original quotient classes.**
For actual `r,S,ρ`, \(a\cdot(z+z')=a\cdot z+a\cdot z'\).

Source: the native additive group homomorphism of the original quotient map.
-/
theorem quotientCoefficient_add_class (m : ℕ) (a : A)
    (z z' : (quotientFunctor r m).obj S) :
    quotientCoefficient r S ρ m a (z + z') =
      quotientCoefficient r S ρ m a z + quotientCoefficient r S ρ m a z' :=
  (((quotientFunctor r m).map (ρ a).asHom).hom).map_add z z'

/-- **The earned range equivalence intertwines the actual diagram coefficient action.**
For actual `r,S,ρ`, `n+1=m` and `z ∈ Q_rᵐ(S)`,
\(\bar\omega(a\cdot z)=J_r^{n,m}(\rho(a))(\bar\omega(z))\).
This follows from the original sequence-map naturality, without a coefficient-square premise.

Source: the earned quotient/range natural isomorphism.
-/
theorem quotientCoefficient_range_square {n m : ℕ} (h : n + 1 = m)
    (a : A) (z : (quotientFunctor r m).obj S) :
    ((quotientRangeIso r h).hom.app S).hom (quotientCoefficient r S ρ m a z) =
      ((rangeFunctor r h).map (ρ a).asHom).hom (((quotientRangeIso r h).hom.app S).hom z) := by
  have hn := congrArg (fun f : (quotientFunctor r m).obj S ⟶ (rangeFunctor r h).obj S =>
    f.hom z) ((quotientRangeIso r h).hom.naturality (ρ a).asHom)
  exact hn

end CategoryTheory.Abelian.Ext.KernelObstructionDiagram
