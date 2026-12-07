/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Elements divisible by every power of `m` modulo a finite `m`-primary quotient

If a subgroup `D` of an abelian group `M` has a finite quotient `M ⧸ D` killed elementwise by
powers of `m`, then one power `m ^ N` kills all of `M ⧸ D`, so an element of `M` that is divisible
by every power of `m` lies in `D`.

This is the last step in the proof that the left kernel of the Cassels–Tate pairing on the
`m`-primary part of the Shafarevich–Tate group is its maximal divisible subgroup: J. S. Milne,
*Arithmetic Duality Theorems*, 2nd ed., Chapter I, Theorem 6.13(a) (p. 82) and its proof (p. 88);
printed page numbers. The structure of the `m`-primary part (a finite group extended by a
divisible group) is Remark 6.7 (p. 77) there.
-/

set_option autoImplicit false

namespace AddSubgroup

/-- **An element divisible by every power of `m` lies in a subgroup with finite `m`-primary
quotient.** Let $D$ be a subgroup of an abelian group $M$ such that the quotient $M/D$ is finite
and every $z \in M/D$ satisfies $m^n z = 0$ for some $n \in \mathbb{N}$, where $m$ is a natural
number. If $x \in M$ is divisible in $M$ by every power of $m$, that is, for every
$n \in \mathbb{N}$ there is $y \in M$ with $m^n y = x$, then $x \in D$. -/
public theorem mem_of_forall_exists_pow_nsmul_eq {M : Type*} [AddCommGroup M]
    (D : AddSubgroup M) [Finite (M ⧸ D)] (m : ℕ) (hm : ∀ z : M ⧸ D, ∃ n : ℕ, m ^ n • z = 0)
    {x : M} (hx : ∀ n : ℕ, ∃ y : M, m ^ n • y = x) : x ∈ D := by
  classical
  choose f hf using hm
  have : Fintype (M ⧸ D) := Fintype.ofFinite _
  have hN : ∀ z : M ⧸ D, m ^ (Finset.univ.sup f) • z = 0 := by
    intro z
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := f) (Finset.mem_univ z))
    rw [hk, pow_add, mul_comm, mul_nsmul', hf z, nsmul_zero]
  obtain ⟨y, hy⟩ := hx (Finset.univ.sup f)
  rw [← QuotientAddGroup.eq_zero_iff, ← hy, QuotientAddGroup.mk_nsmul, hN]

end AddSubgroup
