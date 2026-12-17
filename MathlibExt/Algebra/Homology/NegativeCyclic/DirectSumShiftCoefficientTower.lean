/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Functor.OfSequence
meta import Lean.Elab.Tactic.Omega

/-!
# The actual direct-sum shift coefficient tower

For a commutative ring $k$, let $V=\bigoplus_{i\ge0}k$ and let
$s:V\to V$ send $e_i$ to $e_{i+1}$. The native inverse diagram has every object
$V$ and every successor bond $s$. Its sequential difference is the original map
$D(x)_N=x_N-sx_{N+1}$ on the chosen product.

The coefficient vector $y_a=(ae_0)_N$ is an actual element of that product, using
the native categorical product Iso. A difference preimage would force the zeroth
row to have coefficient $a$ in every coordinate. This provides the unbounded
coefficient pattern needed for a genuine nonzero comparison-kernel client.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Actual original shift on the direct-sum coefficient module.**

For $V=\mathbb N\to_0k$, the map $s:V\to V$ is the native linear map induced
by the injective index shift $i\mapsto i+1$. It preserves finite support.

Source: derived here. -/
def directSumCoefficientShift : (ℕ →₀ k) →ₗ[k] ℕ →₀ k :=
  Finsupp.lmapDomain k k Nat.succ

/-- **Original zeroth coordinate of the actual direct-sum shift.**

For every finitely supported coefficient vector $v$, the original shift satisfies
$(sv)_0=0$, since zero is outside the successor image.

Source: derived here. -/
@[simp]
theorem directSumCoefficientShift_zero (v : ℕ →₀ k) : directSumCoefficientShift k v 0 = 0 := by
  change Finsupp.mapDomain Nat.succ v 0 = 0
  apply Finsupp.mapDomain_of_notMem_image_support
  rintro ⟨i, hi, hzero⟩
  exact Nat.succ_ne_zero i hzero

/-- **Original successor coordinates of the actual direct-sum shift.**

For every coefficient vector $v$ and $i\ge0$, the original shift satisfies
$(sv)_{i+1}=v_i$. This is the native injective-domain projection equation.

Source: derived here. -/
@[simp]
theorem directSumCoefficientShift_succ (v : ℕ →₀ k) (i : ℕ) :
    directSumCoefficientShift k v (i + 1) = v i :=
  Finsupp.mapDomain_apply_of_injective Nat.succ_injective v i

/-- **Injectivity of the original direct-sum coefficient shift.**

For the actual shift $s$, equality $sv=sw$ implies $v=w$ by the original
successor coordinates. No finite-dimensionality or splitting condition is a premise.

Source: derived here. -/
theorem directSumCoefficientShift_injective : Function.Injective (directSumCoefficientShift k) :=
  Finsupp.mapDomain_injective Nat.succ_injective

/-- **Original basis-vector readout of the direct-sum shift.**

For each $i\ge0$ and coefficient $a$, the actual shift satisfies
$s(ae_i)=ae_{i+1}$, preserving the original basis index and coefficient.

Source: derived here. -/
@[simp]
theorem directSumCoefficientShift_single (i : ℕ) (a : k) :
    directSumCoefficientShift k (Finsupp.single i a) = Finsupp.single (i + 1) a :=
  Finsupp.mapDomain_single

/-- **Native inverse tower with the original direct-sum shift bonds.**

For the actual coefficient module $V$, the native inverse diagram has
$A_N=V$ and $a_N=s$ for every successor bond. No inverse of $s$ is chosen.

Source: derived here. -/
def directSumCoefficientTower : ℕᵒᵖ ⥤ ModuleCat.{u} k :=
  Functor.ofOpSequence (X := fun _ : ℕ => ModuleCat.of k (ℕ →₀ k))
    (fun _ => ModuleCat.ofHom (directSumCoefficientShift k))

/-- **The original successor bond of the native direct-sum coefficient tower.**

For every $N$, the actual tower map $A_{N+1}\to A_N$ is exactly the
native module morphism of the original shift $s$.

Source: derived here. -/
@[simp]
theorem directSumCoefficientTower_bond (N : ℕ) :
    (directSumCoefficientTower k).map (homOfLE (Nat.le_succ N)).op =
      ModuleCat.ofHom (directSumCoefficientShift k) :=
  Functor.ofOpSequence_map_homOfLE_succ _ N

/-- **Actual original coefficient element in the chosen tower product.**

For $a\in k$, the element $y_a\in\prod_NA_N$ has original coordinate
$ae_0$ in every row. The native module product Iso identifies the actual categorical
product with the family of coefficient vectors.

Source: derived here. -/
def directSumCoefficientProductElement (a : k) : sequentialProduct (directSumCoefficientTower k) :=
  (ModuleCat.piIsoPi (fun N : ℕ => (directSumCoefficientTower k).obj (op N))).inv
    (fun _ => Finsupp.single 0 a)

/-- **Original row projection of the chosen-product coefficient element.**

For the actual element $y_a$, every original product projection gives
$\pi_N(y_a)=ae_0$. The equation retains the same chosen product and native Iso.

Source: derived here. -/
theorem directSumCoefficientProductElement_π (a : k) (N : ℕ) :
    Pi.π (fun N : ℕ => (directSumCoefficientTower k).obj (op N)) N
      (directSumCoefficientProductElement k a) = Finsupp.single 0 a := by
  have h := congrArg (fun f => f (fun _ : ℕ => Finsupp.single 0 a))
    (ModuleCat.piIsoPi_inv_kernel_ι (fun N : ℕ => (directSumCoefficientTower k).obj (op N)) N)
  exact h

end CochainComplex.NegativeCyclic
