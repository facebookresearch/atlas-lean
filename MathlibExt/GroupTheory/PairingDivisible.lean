/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Torsion

/-!
# A pairing kills divisible elements when the other side is torsion

If `P : M →+ N →+ T` is a biadditive pairing of abelian groups and `N` is torsion, then
`P a a' = 0` whenever `a` is divisible in `M`: if `n • a' = 0` with `n ≥ 1` and `a = n • y`, then
`P a a' = n • P y a' = P y (n • a') = 0`. Applied to `P.flip`, the same holds for elements of `N`
divisible in `N` when `M` is torsion.

With `D` the maximal divisible subgroup, this is the statement that the Cassels–Tate pairing kills
the divisible subgroups: J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I,
Theorem 6.13(a) (p. 82) and its proof (p. 88); printed page numbers ("because the groups are
torsion, the pairing must kill the divisible subgroups"). The divisibility hypothesis asks for a
divisor in `M`, as in the definition of the maximal divisible subgroup in B. Poonen and M. Stoll,
*The Cassels-Tate pairing on polarized abelian varieties*, Ann. of Math. (2) 150 (1999),
1109–1149, §2, p. 1112.
-/

set_option autoImplicit false

namespace AddMonoidHom

/-- **A pairing into an abelian group kills a divisible subgroup when the other side is
torsion.** Let $P \colon M \times N \to T$ be a biadditive map of abelian groups, given as
`P : M →+ N →+ T`, with $N$ a torsion group, and let $D$ be a subgroup of $M$ whose elements are
divisible in $M$: for every $x \in D$ and every natural number $n > 0$ there is $y \in M$ with
$n y = x$. Then $P(a, a') = 0$ for every $a \in D$ and every $a' \in N$. -/
public theorem pairing_eq_zero_of_mem_divisible {M N T : Type*} [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup T] (P : M →+ N →+ T) (D : AddSubgroup M)
    (hN : IsAddTorsion N) (hD : ∀ x ∈ D, ∀ n : ℕ, 0 < n → ∃ y : M, n • y = x) :
    ∀ a ∈ D, ∀ a' : N, P a a' = 0 := by
  intro a ha a'
  obtain ⟨n, hn, hna'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hN a')
  obtain ⟨y, rfl⟩ := hD a ha n hn
  rw [map_nsmul, nsmul_apply, ← map_nsmul (P y), hna', map_zero]

end AddMonoidHom
