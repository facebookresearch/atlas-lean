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

/-!
# Original direct-sum shift tower for arbitrary coefficient modules

Let $R$ be a ring and $M$ an $R$-module. Put $V=\bigoplus_{i\ge0}M$
and let $s:V\to V$ be the native linear map induced by $i\mapsto i+1$.
The inverse diagram has every term $V$ and every successor bond $s$.
Its original native Roos difference is $D(x)_N=x_N-sx_{N+1}$.

For $m\in M$, the actual chosen-product vector $y_m$ has row $me_0$
at every stage. The construction uses only module structure; the
coefficient module need not be a ring, finitely generated, or projective.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CochainComplex.NegativeCyclic

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- **Native original shift on an arbitrary direct-sum coefficient module.**

For $V=\mathbb N\to_0M$, the original shift $s$ sends $me_i$ to
$me_{i+1}$ through the native injective-domain linear map.

Source: derived here. -/
def moduleDirectSumShift : (ℕ →₀ M) →ₗ[R] ℕ →₀ M :=
  Finsupp.lmapDomain M R Nat.succ

/-- **Original zero coordinate of the arbitrary-module shift.**

For every finitely supported vector $x$, the original shift has
$(sx)_0=0$ because zero is outside the successor image.

Source: derived here. -/
@[simp]
theorem moduleDirectSumShift_zero (x : ℕ →₀ M) : moduleDirectSumShift R M x 0 = 0 := by
  change Finsupp.mapDomain Nat.succ x 0 = 0
  apply Finsupp.mapDomain_of_notMem_image_support
  rintro ⟨i, hi, hzero⟩
  exact Nat.succ_ne_zero i hzero

/-- **Original successor coordinates of the arbitrary-module shift.**

For every original vector $x$ and index $i$, the shift satisfies
$(sx)_{i+1}=x_i$, retaining the coefficient in $M$.

Source: derived here. -/
@[simp]
theorem moduleDirectSumShift_succ (x : ℕ →₀ M) (i : ℕ) :
    moduleDirectSumShift R M x (i + 1) = x i :=
  Finsupp.mapDomain_apply_of_injective Nat.succ_injective x i

/-- **Injectivity of the arbitrary-module shift.**

The original shift $s$ is injective on $\bigoplus_iM$ by its native
injective-domain construction. No inverse of the shift is selected.

Source: derived here. -/
theorem moduleDirectSumShift_injective : Function.Injective (moduleDirectSumShift R M) :=
  Finsupp.mapDomain_injective Nat.succ_injective

/-- **Original basis-vector equation for the arbitrary-module shift.**

For $m\in M$, the actual shift satisfies $s(me_i)=me_{i+1}$.
The module coefficient and original basis index are retained.

Source: derived here. -/
@[simp]
theorem moduleDirectSumShift_single (i : ℕ) (m : M) :
    moduleDirectSumShift R M (Finsupp.single i m) = Finsupp.single (i + 1) m :=
  Finsupp.mapDomain_single

/-- **Actual native inverse diagram of the arbitrary-module shift.**

The inverse diagram has $A_N=V$ and successor bond $s$ for every
$N$. It is a native functor on $\mathbb N^{\mathrm{op}}$.

Source: derived here. -/
def moduleDirectSumShiftTower : ℕᵒᵖ ⥤ ModuleCat.{v} R :=
  Functor.ofOpSequence (X := fun _ : ℕ => ModuleCat.of R (ℕ →₀ M))
    (fun _ => ModuleCat.ofHom (moduleDirectSumShift R M))

/-- **Original successor bond of the arbitrary-module inverse diagram.**

The actual native map $A_{N+1}\to A_N$ is exactly the original
module morphism of the shift $s$.

Source: derived here. -/
@[simp]
theorem moduleDirectSumShiftTower_bond (N : ℕ) :
    (moduleDirectSumShiftTower R M).map (homOfLE (Nat.le_succ N)).op =
      ModuleCat.ofHom (moduleDirectSumShift R M) :=
  Functor.ofOpSequence_map_homOfLE_succ _ N

/-- **Actual constant coefficient vector in the original chosen product.**

For $m\in M$, the vector $y_m\in\prod_NA_N$ has row $me_0$ at
every original stage. The native product isomorphism gives the actual
chosen-product element.

Source: derived here. -/
def moduleDirectSumShiftProductElement (m : M) :
    sequentialProduct (moduleDirectSumShiftTower R M) :=
  (ModuleCat.piIsoPi (fun N : ℕ => (moduleDirectSumShiftTower R M).obj (op N))).inv
    (fun _ => Finsupp.single 0 m)

/-- **Original row readout of the actual arbitrary-module coefficient vector.**

Each original product projection of $y_m$ is the same vector $me_0$.
The equation refers to the original categorical product and native chart.

Source: derived here. -/
theorem moduleDirectSumShiftProductElement_π (m : M) (N : ℕ) :
    Pi.π (fun N : ℕ => (moduleDirectSumShiftTower R M).obj (op N)) N
      (moduleDirectSumShiftProductElement R M m) = Finsupp.single 0 m :=
  congrArg (fun f => f (fun _ : ℕ => Finsupp.single 0 m))
    (ModuleCat.piIsoPi_inv_kernel_ι
      (fun N : ℕ => (moduleDirectSumShiftTower R M).obj (op N)) N)

end CochainComplex.NegativeCyclic
