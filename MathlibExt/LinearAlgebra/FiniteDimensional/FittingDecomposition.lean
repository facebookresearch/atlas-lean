/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fitting decomposition at the dimension of the space

For an endomorphism of an $n$-dimensional space, the kernel and image of its $n$th power are
complementary. In particular the exponent can be chosen independently of the operator.
-/

@[expose] public section

namespace Module.End

open LinearMap

/-- **Fitting decomposition at the dimension exponent.** Let $T$ be an endomorphism of a vector
space $V$ of finite dimension $n$ over a division ring $K$. The subspaces $\ker(T^n)$ and
$T^n(V)$ are complementary: every vector in $V$ admits a unique expression as the sum of a
vector in the kernel and a vector in the image. When $n=0$, the power $T^0$ is the identity.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §8A, 8.4, p. 299
(https://linear.axler.net/LADR4e.pdf), for nonzero real or complex spaces (chapter assumptions,
p. 297). The zero-space case and the extension to arbitrary division rings are derived here. -/
theorem isCompl_ker_pow_finrank_range_pow_finrank {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V) :
    IsCompl (ker (T ^ finrank K V)) (range (T ^ finrank K V)) := by
  let n := finrank K V
  apply IsCompl.symm
  refine (Submodule.isCompl_iff_disjoint _ _ (T ^ n).finrank_range_add_finrank_ker.ge).mpr ?_
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨y, rfl⟩ hy
  have h : y ∈ ker (T ^ (n + n)) := by
    simpa only [pow_add, mem_ker, mul_apply_eq_comp] using hy
  exact ker_pow_le_ker_pow_finrank T (n + n) h

end Module.End
