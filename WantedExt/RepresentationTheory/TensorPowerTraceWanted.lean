/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.SchurWeyl
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Order.Interval.Finset.Basic

@[expose] public section

namespace MathlibExt.RepresentationTheory.TensorPowerTraceWanted

open scoped TensorProduct
open MathlibExt.GroupTheory.SchurWeylWanted.RepresentationTheory

/-- **Trace of a permutation followed by a diagonal tensor action.** Let $k$ be an algebraically
closed field of characteristic zero and $V$ a finite-dimensional $k$-vector space. Let
$g \in \mathrm{GL}(V)$ and let $\sigma \in S_n$ act by permuting the factors of $V^{\otimes n}$.
If $i_m$ is the number of cycles of length $m$ in $\sigma$, fixed points included, then
$\operatorname{tr}_{V^{\otimes n}}(g^{\otimes n}\sigma)
=\prod_{m\ge1}\operatorname{tr}_V(g^m)^{i_m}$.

Here $g^{\otimes n}$ is `glAction k V n g`, $\sigma$ is `symAction k V n σ`, and $i_m$ is
`σ.partition.parts.count m`, the multiplicity of $m$ in the full cycle type. The product
ranges over `1 ≤ m ≤ n`, which contains every possible cycle length of $\sigma$.

Source: P. Etingof et al., *Introduction to Representation Theory*
(https://math.mit.edu/~etingof/reprbook.pdf), §5.22, trace calculation preceding
Theorem 5.22.1, p. 132. -/
public theorem_wanted trace_glAction_mul_symAction
    {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (n : ℕ) (g : (V →ₗ[k] V)ˣ) (σ : Equiv.Perm (Fin n)) :
    LinearMap.trace k (⨂[k]^n V) (glAction k V n g * symAction k V n σ) =
      ∏ m ∈ Finset.Icc 1 n,
        (LinearMap.trace k V ((g ^ m : (V →ₗ[k] V)ˣ) : V →ₗ[k] V)) ^
          (σ.partition.parts.count m)

end MathlibExt.RepresentationTheory.TensorPowerTraceWanted
