/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteBiproductYonedaBalancedMaps
public import MathlibExtTest.Algebra.Homology.ZModFourPeriodicExtTests
public import Mathlib.Data.Matrix.Basis

/-!
**Finite coefficient matrices on the nonflat residue of the integers modulo four.**

Let $R=\mathbb Z/4$ and $k=\mathbb Z/2$ with the original reduction
action, and put $P=k\oplus k$ in $R$-modules. A matrix
$a\in M_2(k)$ acts from source index $i$ to target index $j$ by
multiplication by $a_{ij}$. This index convention is the transpose of
the usual column-vector convention, so successive arrows multiply in
the displayed order $a b$.

The existing periodic resolution of $k$ supplies the original classes
$\chi_n(x)\in\operatorname{Ext}^{n+1}_R(k,k)$. Finite reconstruction
defines $A_n(a)\in\operatorname{Ext}^{n+1}_R(P,P)$ with entries
$\chi_n(a_{ij})$. Its entries detect equality and nonvanishing.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Ext
open MathlibExtTest.ZModFourPeriodic
open scoped BigOperators

namespace MathlibExtTest.ZModFourYonedaMatrix

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- **The original two-copy residue coefficient object.**

For $R=\mathbb Z/4$ and its original residue module $k=\mathbb Z/2$,
$P$ is the native finite biproduct $k\oplus k$ in $R$-modules.

Source: derived here.
-/
abbrev residuePair : ModuleCat.{0} R := biproduct (fun _ : Fin 2 => residue)

local notation "B" => biproduct.bicone (fun _ : Fin 2 => residue)
local notation "hB" => biproduct.isBilimit (fun _ : Fin 2 => residue)

/-- **A coefficient matrix gives an original endomorphism of the residue pair.**

For $a\in M_2(k)$, the $(i,j)$ component of $U(a):P\to P$ is
multiplication by $a_{ij}$ on the original residue module.

Source: derived here.
-/
def residueMatrixArrow (a : Matrix (Fin 2) (Fin 2) k) : residuePair ⟶ residuePair :=
  biproduct.lift (fun j => biproduct.desc (fun i => coefficient (a i j)))

/-- **Each original summand reads the stated coefficient action.**

For $U(a):P\to P$, the original source inclusion and target projection
give $\pi_j\circ U(a)\circ\iota_i=\operatorname{coeff}(a_{ij})$.

Source: derived here.
-/
theorem residueMatrixArrow_entry (a : Matrix (Fin 2) (Fin 2) k) (i j : Fin 2) :
    B.ι i ≫ residueMatrixArrow a ≫ B.π j = coefficient (a i j) := by
  rw [residueMatrixArrow, biproduct.lift_π, biproduct.ι_desc]

/-- **The native degree-zero Ext reader retains the original coefficient matrix.**

The $(i,j)$ entry of $[U(a)]\in\operatorname{Ext}^0_R(P,P)$ is
$[\operatorname{coeff}(a_{ij})]$.

Source: derived here.
-/
theorem residueMatrixArrow_ext_entry (a : Matrix (Fin 2) (Fin 2) k) (i j : Fin 2) :
    finiteBiproductMatrixAddEquiv hB hB 0 (Ext.mk₀ (residueMatrixArrow a)) i j =
      Ext.mk₀ (coefficient (a i j)) := by
  rw [finiteBiproductMatrixAddEquiv_mk₀, residueMatrixArrow_entry]

/-- **The original residue coefficient map is faithful on its scalar.**

Multiplication by $x$ and by $y$ on $k$ agree only when $x=y$,
as evaluation at the original residue unit detects both scalars.

Source: derived here.
-/
theorem residueCoefficient_injective : Function.Injective coefficient := by
  intro x y h
  simpa only [coefficient_apply, mul_one] using ConcreteCategory.congr_hom h (1 : k)

/-- **The original endomorphism of the residue pair detects its entire matrix.**

If $U(a)=U(b)$, the source inclusions and target projections detect
every scalar $a_{ij}=b_{ij}$.

Source: derived here.
-/
theorem residueMatrixArrow_injective : Function.Injective residueMatrixArrow := by
  intro a b h
  funext i j
  apply residueCoefficient_injective
  simpa only [residueMatrixArrow_entry] using
    congrArg (fun f => B.ι i ≫ f ≫ B.π j) h

/-- **The original periodic Ext classes form a finite residue matrix.**

For $n\ge0$, define $A_n(a)\in\operatorname{Ext}^{n+1}_R(P,P)$
by native finite reconstruction of the entries $\chi_n(a_{ij})$.

Source: derived here.
-/
def residueMatrixClass (n : ℕ) (a : Matrix (Fin 2) (Fin 2) k) :
    Ext.{0} residuePair residuePair (n + 1) :=
  (finiteBiproductMatrixAddEquiv hB hB (n + 1)).symm
    (fun i j => positiveClass n (a i j))

/-- **Each finite component is the original periodic Ext representative.**

The $(i,j)$ entry of $A_n(a)$ is exactly $\chi_n(a_{ij})$ from
the original supplied periodic projective resolution of $k$.

Source: derived here.
-/
theorem residueMatrixClass_entry (n : ℕ) (a : Matrix (Fin 2) (Fin 2) k) (i j : Fin 2) :
    finiteBiproductMatrixAddEquiv hB hB (n + 1) (residueMatrixClass n a) i j =
      positiveClass n (a i j) := by
  exact congrFun (congrFun ((finiteBiproductMatrixAddEquiv hB hB (n + 1)).apply_symm_apply
    (fun i j => positiveClass n (a i j))) i) j

/-- **Positive Ext matrices detect every original residue coefficient.**

For every $n\ge0$, equality of $A_n(a)$ and $A_n(b)$ implies
equality of their coefficient matrices, by the original injective periodic readers.

Source: derived here.
-/
theorem residueMatrixClass_injective (n : ℕ) : Function.Injective (residueMatrixClass n) := by
  intro a b h
  funext i j
  apply positiveClass_injective n
  simpa only [residueMatrixClass_entry] using
    congrArg (fun e => finiteBiproductMatrixAddEquiv hB hB (n + 1) e i j) h

/-- **The zero residue matrix gives the original zero positive Ext class.**

All original entries $\chi_n(0)$ vanish, so finite reconstruction gives
$A_n(0)=0$ in degree $n+1$.

Source: derived here.
-/
theorem residueMatrixClass_zero (n : ℕ) : residueMatrixClass n 0 = 0 := by
  have h : (fun i j : Fin 2 => positiveClass n ((0 : Matrix (Fin 2) (Fin 2) k) i j)) =
      0 := by
    funext i j
    exact positiveClass_zero n
  rw [residueMatrixClass, h]
  exact (finiteBiproductMatrixAddEquiv hB hB (n + 1)).symm.map_zero

/-- **Positive Ext matrix reconstruction respects coefficient addition.**

For $a,b\in M_2(k)$, the original additive periodic class maps give
$A_n(a+b)=A_n(a)+A_n(b)$.

Source: derived here.
-/
theorem residueMatrixClass_add (n : ℕ) (a b : Matrix (Fin 2) (Fin 2) k) :
    residueMatrixClass n (a + b) = residueMatrixClass n a + residueMatrixClass n b := by
  simp only [residueMatrixClass, Pi.add_apply, positiveClass_add]
  rw [← map_add] <;> rfl

/-- **Zero and nonzero positive Ext matrices are detected by their residue matrices.**

For every $n\ge0$, $A_n(a)=0$ if and only if $a=0$.

Source: derived here.
-/
theorem residueMatrixClass_eq_zero_iff (n : ℕ) (a : Matrix (Fin 2) (Fin 2) k) :
    residueMatrixClass n a = 0 ↔ a = 0 := by
  constructor
  · intro h
    exact residueMatrixClass_injective n (h.trans (residueMatrixClass_zero n).symm)
  · rintro rfl
    exact residueMatrixClass_zero n

/-- **A nonzero original matrix entry detects a nonzero positive Ext class.**

If $a_{ij}\ne0$, then $A_n(a)\ne0$ in every original degree $n+1$.

Source: derived here.
-/
theorem residueMatrixClass_ne_zero_of_entry (n : ℕ) (a : Matrix (Fin 2) (Fin 2) k)
    (i j : Fin 2) (h : a i j ≠ 0) : residueMatrixClass n a ≠ 0 := by
  intro hz
  have ha := (residueMatrixClass_eq_zero_iff n a).1 hz
  exact h (congrFun (congrFun ha i) j)

end MathlibExtTest.ZModFourYonedaMatrix
