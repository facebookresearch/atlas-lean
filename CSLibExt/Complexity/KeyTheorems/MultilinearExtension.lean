/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Pi

/-!
# Multilinear extension of a Boolean function

The multilinear extension of a Boolean function on `{0, 1} ^ n` over a field: the unique polynomial
that is affine in each variable and agrees with the function on `{0, 1} ^ n`, written as a sum over
the Boolean points. The algebrization barrier of Aaronson and Wigderson and the lookup-table
arguments of Lasso and Jolt use it.

Source: S. Aaronson and A. Wigderson, "Algebrization: A new barrier in complexity theory",
Proceedings of the Fortieth Annual ACM Symposium on Theory of Computing (STOC 2008), 731-740.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Algebrization

/-- **Multilinear extension of a Boolean function.** Identify the booleans true and false with $1$
and $0$. Let $F$ be a field, $n$ a natural number and $f : \{0,1\}^n \to \{0,1\}$.
The multilinear extension of $f$ at a point $x = (x_0, \dots, x_{n-1}) \in F^n$ is
$$\sum_{a \in \{0,1\}^n} f(a) \prod_{i=0}^{n-1} \ell_{a_i}(x_i),$$
where $f(a) \in \{0, 1\}$ is read in $F$, $\ell_1(t) = t$ and $\ell_0(t) = 1 - t$. -/
noncomputable def multilinearExt {n : ℕ} {F : Type*} [Field F]
    (f : (Fin n → Bool) → Bool) (x : Fin n → F) : F :=
  ∑ a : Fin n → Bool, (if f a then 1 else 0) *
    ∏ i : Fin n, (if a i then x i else 1 - x i)

end MetaMathlibExt.Complexity.KeyTheorems.Algebrization
