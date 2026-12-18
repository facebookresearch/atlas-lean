/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExtTest.CategoryTheory.Abelian.ZModFourYonedaMatrixData
public import Mathlib.Algebra.BigOperators.Fin

/-!
**Ordered coefficient actions on positive Ext matrices over the integers modulo four.**

Let $R=\mathbb Z/4$, $k=\mathbb Z/2$ and $P=k\oplus k$ with
the original reduction action. For source-index-first matrices $a,b,c\in M_2(k)$,
the original arrows satisfy $U(a);U(b)=U(ab)$. The periodic classes
retain both coefficient actions:
$U(b)^*A_n(a)=A_n(ba)$ and $U(b)_*A_n(a)=A_n(ab)$.

Thus simultaneous coefficient transport is $A_n(cab)$ with the displayed
order. Every equality uses original degree-zero Yoneda maps and original
classes in degree $n+1$, including noninvertible matrices and the nonflat
residue module. No positive-by-positive product formula is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Ext
open MathlibExtTest.ZModFourPeriodic
open scoped BigOperators

namespace MathlibExtTest.ZModFourYonedaMatrix

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

local notation "B" => biproduct.bicone (fun _ : Fin 2 => residue)
local notation "hB" => biproduct.isBilimit (fun _ : Fin 2 => residue)

/-- **Original residue coefficient arrows add with their scalars.**

On $k=\mathbb Z/2$, multiplication by $x+y$ equals the sum of
the original multiplication arrows by $x$ and $y$.

Source: derived here.
-/
private theorem coefficient_add (x y : k) :
    coefficient (x + y) = coefficient x + coefficient y := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (x + y) * z = x * z + y * z
  exact add_mul x y z

/-- **The finite two-term coefficient sum retains its original endomorphism.**

For $a:\operatorname{Fin}(2)\to k$, multiplication by $\sum_j a_j$
is the sum of the original residue coefficient arrows.

Source: derived here.
-/
private theorem coefficient_sum (a : Fin 2 → k) :
    coefficient (∑ j, a j) = ∑ j, coefficient (a j) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, coefficient_add]

/-- **The original degree-zero Ext map is injective at the stated small universe.**

The native $\operatorname{Ext}^0_R(P,P)$ reader identifies actual
endomorphisms of the original residue pair $P$.

Source: derived here.
-/
private theorem residuePair_mk₀_injective :
    Function.Injective (fun f : residuePair ⟶ residuePair =>
      (Ext.mk₀ f : Ext.{0} residuePair residuePair 0)) :=
  (Ext.mk₀_bijective residuePair residuePair).injective

/-- **The original residue-pair arrows compose in source-index-first matrix order.**

For $a,b\in M_2(k)$, applying $U(a)$ and then $U(b)$ gives
$U(ab)$; its $(i,l)$ component is $\sum_j a_{ij}b_{jl}$.

Source: derived here.
-/
theorem residueMatrixArrow_comp (a b : Matrix (Fin 2) (Fin 2) k) :
    residueMatrixArrow a ≫ residueMatrixArrow b = residueMatrixArrow (a * b) := by
  apply residuePair_mk₀_injective
  apply finiteBiproductMatrix_ext hB hB 0
  intro i l
  rw [← Ext.mk₀_comp_mk₀ (residueMatrixArrow a) (residueMatrixArrow b),
    finiteBiproductMatrixAddEquiv_comp hB hB hB]
  simp only [residueMatrixArrow_ext_entry, Ext.mk₀_comp_mk₀, coefficient_comp]
  rw [← Ext.mk₀_sum, ← coefficient_sum, Matrix.mul_apply]

/-- **The zero matrix gives the original zero endomorphism of the residue pair.**

Every coefficient entry of $U(0)$ is the original zero residue arrow.

Source: derived here.
-/
theorem residueMatrixArrow_zero : residueMatrixArrow 0 = 0 := by
  apply residuePair_mk₀_injective
  apply finiteBiproductMatrix_ext hB hB 0
  intro i j
  simp only [residueMatrixArrow_ext_entry, Pi.zero_apply, coefficient_zero,
    Ext.mk₀_zero, map_zero]

/-- **The identity matrix gives the original identity of the residue pair.**

The diagonal entries of $U(1)$ are identity residue arrows and all
off-diagonal entries vanish.

Source: derived here.
-/
theorem residueMatrixArrow_one : residueMatrixArrow 1 = 𝟙 residuePair := by
  apply residuePair_mk₀_injective
  apply finiteBiproductMatrix_ext hB hB 0
  intro i j
  rw [residueMatrixArrow_ext_entry, finiteBiproductMatrixAddEquiv_mk₀]
  simp only [Category.id_comp]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.one_apply, if_pos rfl, coefficient_one, bicone_ι_π_self]
  · rw [Matrix.one_apply, if_neg hij, coefficient_zero, Ext.mk₀_zero,
      bicone_ι_π_ne B hij, Ext.mk₀_zero]

/-- **The original residue-pair arrow preserves matrix addition.**

For $a,b\in M_2(k)$, $U(a+b)=U(a)+U(b)$ on the original
two-copy coefficient object.

Source: derived here.
-/
theorem residueMatrixArrow_add (a b : Matrix (Fin 2) (Fin 2) k) :
    residueMatrixArrow (a + b) = residueMatrixArrow a + residueMatrixArrow b := by
  apply residuePair_mk₀_injective
  apply finiteBiproductMatrix_ext hB hB 0
  intro i j
  simp only [residueMatrixArrow_ext_entry, Pi.add_apply, coefficient_add, Ext.mk₀_add, map_add]

/-- **All residue coefficient maps act on the original positive Ext classes by source pullback.**

For $x,y\in k$, the original source coefficient map gives
$\operatorname{coeff}(y)^*\chi_n(x)=\chi_n(yx)$.
Every residue scalar is zero or one, so the native zero and identity
Yoneda laws give this equality in every positive degree.

Source: derived here.
-/
theorem positiveClass_precomp_residue (n : ℕ) (x y : k) :
    (Ext.mk₀ (coefficient y)).comp (positiveClass n x) (zero_add (n + 1)) =
      positiveClass n (y * x) := by
  rcases (show ∀ y : k, y = 0 ∨ y = 1 from by decide) y with rfl | rfl
  · simp only [coefficient_zero, Ext.mk₀_zero, Ext.zero_comp,
      zero_mul, positiveClass_zero]
  · simp only [coefficient_one, Ext.mk₀_id_comp, one_mul]

/-- **Target coefficient matrices multiply the original positive Ext matrix on the right.**

For every $n\ge0$, postcomposing $A_n(a)$ by $U(b)$ gives
$A_n(ab)$ in degree $n+1$.

Source: derived here.
-/
theorem residueMatrixClass_postcomp (n : ℕ) (a b : Matrix (Fin 2) (Fin 2) k) :
    (residueMatrixClass n a).comp (Ext.mk₀ (residueMatrixArrow b)) (add_zero (n + 1)) =
      residueMatrixClass n (a * b) := by
  apply finiteBiproductMatrix_ext hB hB (n + 1)
  intro i l
  rw [finiteBiproductMatrixAddEquiv_comp hB hB hB, residueMatrixClass_entry]
  simp only [residueMatrixClass_entry, residueMatrixArrow_ext_entry,
    positiveClass_comp_coefficient]
  rw [Matrix.mul_apply]
  exact (map_sum (positiveClassMap n) (fun j : Fin 2 => a i j * b j l) Finset.univ).symm

/-- **Source coefficient matrices multiply the original positive Ext matrix on the left.**

For every $n\ge0$, pulling $A_n(a)$ back by $U(b)$ gives
$A_n(ba)$ in degree $n+1$.

Source: derived here.
-/
theorem residueMatrixClass_precomp (n : ℕ) (b a : Matrix (Fin 2) (Fin 2) k) :
    (Ext.mk₀ (residueMatrixArrow b)).comp (residueMatrixClass n a) (zero_add (n + 1)) =
      residueMatrixClass n (b * a) := by
  apply finiteBiproductMatrix_ext hB hB (n + 1)
  intro i l
  rw [finiteBiproductMatrixAddEquiv_comp hB hB hB, residueMatrixClass_entry]
  simp only [residueMatrixArrow_ext_entry, residueMatrixClass_entry,
    positiveClass_precomp_residue]
  rw [Matrix.mul_apply]
  exact (map_sum (positiveClassMap n) (fun j : Fin 2 => b i j * a j l) Finset.univ).symm

/-- **Simultaneous source and target coefficient matrices retain their noncommutative order.**

For $u,a,v\in M_2(k)$, the original two-sided transport of
$A_n(a)$ is $A_n((ua)v)$ in degree $n+1$.

Source: derived here.
-/
theorem residueMatrixClass_two_sided (n : ℕ) (u a v : Matrix (Fin 2) (Fin 2) k) :
    ((Ext.mk₀ (residueMatrixArrow u)).comp (residueMatrixClass n a)
        (zero_add (n + 1))).comp (Ext.mk₀ (residueMatrixArrow v)) (add_zero (n + 1)) =
      residueMatrixClass n ((u * a) * v) := by
  rw [residueMatrixClass_precomp, residueMatrixClass_postcomp]

/-- **Successive target coefficient maps compose on the original positive Ext class.**

Postcomposition by $U(b)$ followed by $U(c)$ gives $A_n((ab)c)$,
retaining both original noninvertible coefficient arrows.

Source: derived here.
-/
theorem residueMatrixClass_postcomp_twice (n : ℕ) (a b c : Matrix (Fin 2) (Fin 2) k) :
    ((residueMatrixClass n a).comp (Ext.mk₀ (residueMatrixArrow b))
        (add_zero (n + 1))).comp (Ext.mk₀ (residueMatrixArrow c)) (add_zero (n + 1)) =
      residueMatrixClass n ((a * b) * c) := by
  rw [residueMatrixClass_postcomp, residueMatrixClass_postcomp]

/-- **Successive source coefficient maps compose in the original contravariant order.**

Pullback by $U(b)$ followed by $U(c)$ gives $A_n(c(ba))$,
retaining the original order of both source maps.

Source: derived here.
-/
theorem residueMatrixClass_precomp_twice (n : ℕ) (c b a : Matrix (Fin 2) (Fin 2) k) :
    (Ext.mk₀ (residueMatrixArrow c)).comp
        ((Ext.mk₀ (residueMatrixArrow b)).comp (residueMatrixClass n a)
          (zero_add (n + 1))) (zero_add (n + 1)) =
      residueMatrixClass n (c * (b * a)) := by
  rw [residueMatrixClass_precomp, residueMatrixClass_precomp]

end MathlibExtTest.ZModFourYonedaMatrix
