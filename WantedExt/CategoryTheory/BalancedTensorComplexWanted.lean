/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor

set_option autoImplicit false

@[expose] public noncomputable section

namespace WantedExt.CategoryTheory.BalancedTensorComplexWanted

open _root_.CategoryTheory
open scoped DirectSum

universe u v w

/-- The balanced tensor of the two degree objects, over the integer ground ring. -/
abbrev component (R : Type u) [Ring R]
    (M : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℤ)
    (N : CochainComplex (ModuleCat.{w} R) ℤ) (p q : ℤ) :=
  ((ModuleCat.BalancedTensor.functor ℤ R (M.X p).carrier).obj (N.X q)).carrier

/-- The direct sum of balanced components in total degree `n`. -/
abbrev degree (R : Type u) [Ring R]
    (M : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℤ)
    (N : CochainComplex (ModuleCat.{w} R) ℤ) (n : ℤ) :=
  ⨁ i : {pq : ℤ × ℤ // pq.1 + pq.2 = n}, component R M N i.1.1 i.1.2

/-- For $m\in M^p$, $x\in N^q$ and $p+q=n$, this is the element of the degree-$n$ direct sum
with $m\otimes_R x$ in summand $(p,q)$ and zero in every other summand. -/
def pure (R : Type u) [Ring R]
    (M : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℤ)
    (N : CochainComplex (ModuleCat.{w} R) ℤ) (p q n : ℤ) (h : p + q = n)
    (m : (M.X p).carrier) (x : (N.X q).carrier) : degree R M N n := by
  letI : Module ℤ (N.X q).carrier :=
    Module.compHom (N.X q).carrier (algebraMap ℤ R)
  exact DirectSum.lof ℤ _ _ ⟨(p, q), h⟩
    (TensorProduct.Balanced.mk ℤ R (M.X p).carrier (N.X q).carrier m x)

/-- The balanced tensor complex of integer-graded right and left modules over an arbitrary
ring. Its degree objects are the direct sums of the existing balancing quotients, and its
differential on a pure tensor with first degree `p` is `d_M m ⊗ x + (-1)^p m ⊗ d_N x`.
The input differentials are module-linear; the requested differential is a well-defined
map of abelian groups and squares to zero, as required by `CochainComplex`.
No commutativity, flatness, or boundedness hypothesis is needed for this construction.

Sources: Cartan and Eilenberg, *Homological Algebra* (1956), “Homology” and “Derived Functors
of Tensor Product and Hom”, https://doi.org/10.1515/9781400883844; Weibel,
*An Introduction to Homological Algebra* (1994), “Derived Functors”,
https://doi.org/10.1017/CBO9781139644136. -/
def_wanted balancedTensorComplex (R : Type u) [Ring R]
    (M : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℤ)
    (N : CochainComplex (ModuleCat.{w} R) ℤ) :
    Σ C : CochainComplex (ModuleCat.{max v w} ℤ) ℤ,
      {e : ∀ n : ℤ, degree R M N n ≃ₗ[ℤ] (C.X n).carrier //
        ∀ (p q n : ℤ) (h : p + q = n)
          (m : (M.X p).carrier) (x : (N.X q).carrier),
          (C.d n (n + 1)).hom (e n (pure R M N p q n h m x)) =
            e (n + 1)
              (pure R M N (p + 1) q (n + 1) (by omega)
                ((M.d p (p + 1)).hom m) x) +
            p.negOnePow • e (n + 1)
              (pure R M N p (q + 1) (n + 1) (by omega)
                m ((N.d q (q + 1)).hom x))}

end WantedExt.CategoryTheory.BalancedTensorComplexWanted
