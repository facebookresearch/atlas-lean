/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEndReadout
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Ordered endomorphisms and finite integer polynomials on coefficient readouts

The native coefficient-arrow square intertwines the original source component with
the actual target homology endomorphism. Its powers, finite integer polynomials and
ordered noncommuting pairs therefore retain the readout equation. Endomorphism
multiplication keeps its native opposite-to-composition convention; the displayed
ordered composites use categorical composition explicitly. No new ring-action or
comparison-isomorphism factory is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD

private lemma intertwine_native_end_pow {D : Type uD} [Category.{vD} D]
    {X Y : D} (f : X ⟶ Y) (s : End X) (t : End Y)
    (h : f ≫ t.asHom = s.asHom ≫ f) (k : ℕ) :
    f ≫ (t ^ k).asHom = (s ^ k).asHom ≫ f := by
  induction k with
  | zero => rw [pow_zero, pow_zero, End.one_asHom, End.one_asHom,
      Category.comp_id, Category.id_comp]
  | succ k ih =>
      rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom]
      calc
        _ = (f ≫ t.asHom) ≫ (t ^ k).asHom := by rw [Category.assoc]
        _ = (s.asHom ≫ f) ≫ (t ^ k).asHom := by rw [h]
        _ = s.asHom ≫ (f ≫ (t ^ k).asHom) := by rw [Category.assoc]
        _ = s.asHom ≫ ((s ^ k).asHom ≫ f) := by rw [ih]
        _ = _ := by rw [Category.assoc]

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive]
  (τ : Φ ⟶ Ψ) (P : C) (K : CochainComplex C ℤ) (n : ℤ)

/-- **All native endomorphism powers retain the coefficient readout equation.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, natural
$\tau:\Phi\to\Psi$, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$,
$a\in\operatorname{End}(\operatorname{Arrow.mk}\tau)$ and original class $x$.
Let $S=(a_L)_P$ and $T=H^n((a_R)_K)$ be native endomorphisms.
For every $k\in\mathbb N$, $r_\tau(x);T^k=S^k;r_\tau(x)$.
The original structural coefficient square proves the equation; no invertibility
or commutativity of unrelated coefficient endomorphisms is assumed.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd_pow (a : End (Arrow.mk τ)) (k : ℕ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ k).asHom =
      ((End.of (a.asHom.left.app P)) ^ k).asHom ≫
        coefficientHomologyReadout Φ Ψ τ P K n x :=
  intertwine_native_end_pow _ _ _ (coefficientHomologyReadout_arrowEnd Φ Ψ τ P K n a x) k

/-- **A finite integer polynomial in the native endomorphism retains the readout.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, natural $\tau$,
arbitrary $P$, integer complex $K$, $n\in\mathbb Z$, native arrow endomorphism
$a$, original class $x$, finite $A\subset\mathbb N$ and $c:\mathbb N\to\mathbb Z$,
write $S=(a_L)_P$ and $T=H^n((a_R)_K)$. Then
$r_\tau(x);\sum_{i\in A}c_iT^i=(\sum_{i\in A}c_iS^i);r_\tau(x)$.
The integer coefficients retain their signs and require no extra linear-functor
assumption. The expression includes actual finite norm and difference operators.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd_integer_polynomial
    (a : End (Arrow.mk τ)) (A : Finset ℕ) (c : ℕ → ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) =
      (∑ i ∈ A, c i • ((End.of (a.asHom.left.app P)) ^ i).asHom) ≫
        coefficientHomologyReadout Φ Ψ τ P K n x := by
  rw [comp_sum, sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [comp_zsmul, zsmul_comp, coefficientHomologyReadout_arrowEnd_pow]

/-- **Two native coefficient endomorphisms retain their actual composition order.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, natural $\tau$,
arbitrary $P$, integer complex $K$, $n\in\mathbb Z$, native coefficient-arrow
endomorphisms $a,b$ and original class $x$. With source components $S_a,S_b$
and target homology components $T_a,T_b$,
$r_\tau(x);T_a;T_b=S_a;S_b;r_\tau(x)$.
The equation keeps the written categorical order, even when the two coefficient
endomorphisms do not commute.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd_ordered_pair
    (a b : End (Arrow.mk τ))
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n ≫
        HomologicalComplex.homologyMap
          ((b.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n =
      (a.asHom.left.app P ≫ b.asHom.left.app P) ≫
        coefficientHomologyReadout Φ Ψ τ P K n x := by
  rw [← Category.assoc, coefficientHomologyReadout_arrowEnd,
    Category.assoc, coefficientHomologyReadout_arrowEnd, ← Category.assoc]

/-- **The actual coefficient commutator is retained by the homology readout.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, natural $\tau$,
arbitrary $P$, integer complex $K$, $n\in\mathbb Z$, native arrow endomorphisms
$a,b$ and original class $x$, let $S_a,S_b$ be their source components and
$T_a,T_b$ their target homology components. Then
$r_\tau(x);(T_aT_b-T_bT_a)=(S_aS_b-S_bS_a);r_\tau(x)$,
where every product is the displayed categorical composition.
No unearned commutativity is imposed on the coefficient transformations.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd_commutator
    (a b : End (Arrow.mk τ))
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
      (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n ≫
        HomologicalComplex.homologyMap
          ((b.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n -
      HomologicalComplex.homologyMap
          ((b.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n ≫
        HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n) =
      (a.asHom.left.app P ≫ b.asHom.left.app P -
        b.asHom.left.app P ≫ a.asHom.left.app P) ≫
        coefficientHomologyReadout Φ Ψ τ P K n x := by
  rw [comp_sub, sub_comp,
    coefficientHomologyReadout_arrowEnd_ordered_pair,
    coefficientHomologyReadout_arrowEnd_ordered_pair]

end CochainComplex.HomComplex
