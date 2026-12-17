/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Gauss's primitive-root product

Inversion pairs distinct units in every fixed order greater than two. Unlike the corresponding
sum, the product requires no arithmetic of the modulus.

## References

* H. Zhong and T. Cai, *A generalization of a result of Gauss on primitive root*, Theorems 1.1
  and 1.5, pp. 1–2 and 5, [arXiv:1911.08176v1](https://arxiv.org/abs/1911.08176v1).
-/

namespace MathlibExt.NumberTheory

open Finset

/-- **Product of units of fixed order.** For a positive modulus $n$ and $d>2$, the product of
all units of order $d$ modulo $n$ equals one, including when there are no such units.

Source: H. Zhong and T. Cai, *A generalization of a result of Gauss on primitive root*,
Theorem 1.5, pp. 2 and 5, [arXiv:1911.08176v1](https://arxiv.org/abs/1911.08176v1),
the case of orders greater than two. -/
public theorem prod_units_of_order {n d : ℕ} [NeZero n] (hd : 2 < d) :
    ∏ x ∈ univ.filter (fun x : (ZMod n)ˣ ↦ orderOf x = d), x = 1 := by
  classical
  apply prod_involution (fun x _ ↦ x⁻¹) (fun x _ ↦ mul_inv_cancel x)
  · intro x hx _ he
    have h2 : x ^ 2 = 1 := by calc
      x^2 = x * x⁻¹ := by rw [he, sq]
      _ = 1 := mul_inv_cancel x
    have H := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one h2)
    have hxd : orderOf x = d := (mem_filter.mp hx).2
    omega
  · intro x _; exact inv_inv x
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _, (orderOf_inv _).trans (mem_filter.mp hx).2⟩

/-- **Gauss's product of primitive roots.** If $p>3$ is prime, the product of all generators
of the multiplicative group modulo $p$ equals one.

Source: H. Zhong and T. Cai, *A generalization of a result of Gauss on primitive root*,
Theorem 1.1, p. 1, [arXiv:1911.08176v1](https://arxiv.org/abs/1911.08176v1). -/
public theorem gauss_prod_primitiveRoots {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ∏ x ∈ univ.filter (fun x : (ZMod p)ˣ ↦ orderOf x = p - 1), x = 1 :=
  prod_units_of_order (by omega)

end MathlibExt.NumberTheory
