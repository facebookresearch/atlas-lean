/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.FiniteGroupTopology.Eight
import Mathlib.Tactic

/-!
# Marking a homeomorphism that is not a homomorphism
-/

public noncomputable section
open Set Function Topology
namespace Topology.FiniteGroupTopology

local notation "G" => Multiplicative (ZMod 4) × Multiplicative (ZMod 2)

/-- **Point of $C_4\times C_2$.** The element with coordinates $u$ and $v$, written
multiplicatively. -/
@[expose]
def point (u : ZMod 4) (v : ZMod 2) : G := (Multiplicative.ofAdd u,Multiplicative.ofAdd v)

/-- **Shuffle permutation.** The permutation of $C_4\times C_2$ that swaps $(2,0)$ with $(0,1)$ and
$(3,0)$ with $(1,1)$ and fixes the other points. -/
@[expose]
def shuffle : Equiv.Perm G := (Equiv.swap (point 2 0) (point 0 1)).trans
  (Equiv.swap (point 3 0) (point 1 1))

lemma shuffle_blocks (x y : G) : x⁻¹*y ∈ squareKernel.val ↔
    (shuffle x)⁻¹*shuffle y ∈ shortKernel.val := by
  change parity (x⁻¹*y) = 1 ↔ ((shuffle x)⁻¹*shuffle y).1 = 1
  revert x y; decide

lemma shuffle_point : shuffle (point 1 0) = point 1 0 ∧ shuffle (point 2 0) = point 0 1 := by decide

/-- **A homeomorphism of the two order-eight spaces fixes the identity but not multiplication.**
For the coset topologies on $C_4\times C_2$ with square subgroup and short cyclic factor as
kernels, respectively, exchange $(2,0)$ with $(0,1)$ and $(3,0)$ with $(1,1)$, fixing the other
points. This permutation is a homeomorphism. It fixes $(1,0)$ but does not preserve its square,
so even an identity-preserving homeomorphism need not preserve the group law.

Source: Derived here from the finite-group correspondence posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.18x, printed p. 149.
-/
theorem marked_shuffle :
    (∃ e : @Homeomorph G G (partition squareKernel).1 (partition shortKernel).1,
      ∀ x, e x = shuffle x) ∧
    shuffle 1 = 1 ∧ shuffle ((point 1 0)^2) ≠ (shuffle (point 1 0))^2 := by
  obtain ⟨a,b⟩ := (block_iso squareKernel shortKernel shuffle).mpr shuffle_blocks
  exact ⟨⟨@Homeomorph.mk G G (partition squareKernel).1 (partition shortKernel).1 shuffle a b,
    fun _ => rfl⟩,by decide,by decide⟩

lemma incomparable : ¬ partition squareKernel ≤ partition shortKernel ∧
    ¬ partition shortKernel ≤ partition squareKernel := by
  rw [part_le,part_le]; constructor
  · intro h; exact (by decide : (point 2 0).1 ≠ 1) (h (show parity (point 2 0) = 1 by decide))
  · intro h; exact (by decide : parity (point 0 1) ≠ 1) (h (show (point 0 1).1 = 1 by decide))

end Topology.FiniteGroupTopology
