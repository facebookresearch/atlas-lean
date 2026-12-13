/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.DiskSymmetry.Reflection
public import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic

/-!
# The three disk quotients and the general dihedral quotient
-/

public noncomputable section
open Set Metric Function Complex
open scoped ComplexConjugate
namespace Topology.DiskSymmetry
local notation "D" => closedBall (0 : ℂ) 1
local notation "H" => {x : D // 0 ≤ Complex.im (Subtype.val x)}

/-- **The dihedral quotient of a closed disk is the folded half-disk.**
Generate identifications on the disk by one primitive rotation of order $n\ge1$ and reflection
across the real axis. The quotient is homeomorphic to the upper half of the disk; a point maps
to its radius-preserving angular power followed by folding across the real axis.

Source: Derived here for the individual disk symmetries posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.9(1–3), printed p. 121. -/
def dihedralHalf {n : ℕ} (hn : n ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    Quot (fun x y : D => y.val = ζ * x.val ∨ y.val = conj x.val) ≃ₜ H := by
  let R (x y : D) := y.val = ζ * x.val ∨ y.val = conj x.val
  refine present R (folding.comp (spinning n)) (folding_onto.comp (spinning_onto hn)) ?_ ?_
  · intro x y e; apply Subtype.ext; apply Subtype.ext
    apply (fold_eq ..).mpr; rcases e with h | h
    · left; apply (angular_eq hn ..).mpr; rw [h, mul_pow, hζ.pow_eq_one, one_mul]
    · right; change angular n y.val = conj (angular n x.val)
      rw [h, angular_conj]
  · intro x y e; have h := congrArg (fun b : H => b.val.val) e
    rcases (folded_fiber hn hζ x.val y.val).mp h with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
    · exact powers_identified (hζ.norm'_eq_one hn) R (fun _ _ => Or.inl) x y j hj
    · let w : D := ⟨conj x.val, by simpa [mem_closedBall_zero_iff] using
                                  (mem_closedBall_zero_iff.mp x.property)⟩
      exact (Quot.sound (show R x w from Or.inr rfl)).trans
        (powers_identified (hζ.norm'_eq_one hn) R (fun _ _ => Or.inl) w y j hj)

lemma dihedral_read {n : ℕ} (hn : n ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (x : D) :
    (dihedralHalf hn hζ (Quot.mk _ x)).val.val = fold (angular n x.val) := by
  simp only [dihedralHalf, present_read]; rfl

/-- **The half-turn, diameter reflection and quarter-turn disk quotients are all disks.**
Start with $D^2$. In three separate quotients identify each point $(x,y)$ with $(-x,-y)$, with
$(x,-y)$, or with $(-y,x)$, respectively. Each quotient is homeomorphic to $D^2$.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.9(1–3), printed p. 121. -/
theorem disk_models :
    Nonempty (Quot (fun x y : D => y.val = -x.val) ≃ₜ D) ∧
    Nonempty (Quot (fun x y : D => y.val = conj x.val) ≃ₜ D) ∧
    Nonempty (Quot (fun x y : D => y.val = Complex.I * x.val) ≃ₜ D) := by
  refine ⟨⟨(Homeomorph.Quot.congrRight (r' := fun x y : D => y.val = (-1 : ℂ) * x.val)
    (fun _ _ => by simp)).trans
      (rotationDisk (by decide : 2 ≠ 0) (IsPrimitiveRoot.neg_one 0 (by decide)))⟩,
    ⟨reflectionDisk⟩, ⟨rotationDisk (by decide : 4 ≠ 0) Complex.isPrimitiveRoot_I⟩⟩

end Topology.DiskSymmetry
