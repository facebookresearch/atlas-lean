/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Pohlig–Hellman exponent splitting

A bounded exponent has two mixed-radix digits. Projecting to a subgroup recovers the low
digit; removing its contribution leaves a power of the high-digit base. No search procedure
or claim about the cost of finding either digit is needed for the uniqueness statement.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2, §11.2.3,
  pp. 331–332, Algorithm RDL and the preceding equations, <https://shoup.net/ntb/ntb-v2.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **Pohlig–Hellman digit split.** Let $g$ be an element of order $AB$ in a group, where
$A,B$ are positive integers, and let $\alpha=g^x$ for an integer $x$ with $0\le x<AB$. The bases
$g^B,g^A$ have orders $A,B$. Among integers $u,v$ with $0\le u<A$ and $0\le v<B$, the equations
$(g^B)^u=\alpha^B$ and $(g^A)^v=\alpha/g^u$ hold precisely at $u=x\bmod A$, $v=\lfloor x/A\rfloor$.

Source: Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2,
§11.2.3, pp. 331–332, Algorithm RDL, <https://shoup.net/ntb/ntb-v2.pdf>. The product-order
formulation for arbitrary positive $A,B$ is derived here from the source's prime-power split. -/
public theorem pohlig_hellman_split {G : Type*} [Group G] (g : G) {A B x : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hg : orderOf g = A * B) (hx : x < A * B) :
    orderOf (g ^ B) = A ∧ orderOf (g ^ A) = B ∧
      ∀ u < A, ∀ v < B, ((g ^ B) ^ u = (g ^ x) ^ B ∧ (g ^ A) ^ v = g ^ x / g ^ u) ↔
        u = x % A ∧ v = x / A := by
  have h₁ : orderOf (g ^ B) = A := by
    rw [orderOf_pow_of_dvd hB.ne' (hg ▸ dvd_mul_left B A), hg, Nat.mul_div_cancel _ hB]
  have h₂ : orderOf (g ^ A) = B := by
    rw [orderOf_pow_of_dvd hA.ne' (hg ▸ dvd_mul_right A B), hg, Nat.mul_div_cancel_left _ hA]
  have hlow : (g ^ B) ^ (x % A) = (g ^ x) ^ B := by
    rw [← h₁, pow_mod_orderOf, pow_right_comm]
  have hhigh : (g ^ A) ^ (x / A) = g ^ x / g ^ (x % A) := by
    have hp : (g ^ A) ^ (x / A) * g ^ (x % A) = g ^ x := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [← hp, mul_div_cancel_right]
  refine ⟨h₁,h₂,fun u hu v hv ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨h,h'⟩
    have he : u = x % A := pow_injOn_Iio_orderOf (x := g^B)
      (by change u < _; rwa [h₁]) (by change x % A < _; rw [h₁]; exact Nat.mod_lt x hA)
      (h.trans hlow.symm)
    rw [he] at h'
    have hv' : x / A < B := (Nat.div_lt_iff_lt_mul hA).mpr (by simpa [Nat.mul_comm] using hx)
    exact ⟨he, pow_injOn_Iio_orderOf (x := g^A) (by change v < _; rwa [h₂])
      (by change x / A < _; rwa [h₂]) (h'.trans hhigh.symm)⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨hlow,hhigh⟩

end MathlibExt.NumberTheory
