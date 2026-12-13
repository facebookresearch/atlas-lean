/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.DiskSymmetry.Fibers
public import MathlibExt.Topology.Quotient.DiskSymmetry.Transverse
import Mathlib.Tactic

/-!
# Axis and mirror multiplicities with transverse coordinates
-/

public noncomputable section
open Set Metric Complex Function
namespace Topology.DiskSymmetry
variable {E : Type*} [NormedAddCommGroup E]
local notation "B" => closedBall (0 : WithLp 2 (E × ℂ)) 1
local notation "D" => closedBall (0 : ℂ) 1

private def diskPart (x : B) : D := ⟨x.val.snd, mem_closedBall_zero_iff.mpr
  ((WithLp.norm_snd_le E x.val).trans (mem_closedBall_zero_iff.mp x.property))⟩

private def fiberEquiv (x : B) (f : ℂ → ℂ) (hf : ∀ z, ‖f z‖ = ‖z‖) :
    {y : B // (y.val.fst, f y.val.snd) = (x.val.fst, f x.val.snd)} ≃
      {w : D // f w.val = f x.val.snd} where
  toFun y := ⟨diskPart y.val, congrArg Prod.snd y.property⟩
  invFun w := ⟨⟨WithLp.toLp 2 (x.val.fst, w.val.val), replace_mem x
    ((hf _).symm.trans ((congrArg norm w.property).trans (hf _)))⟩, Prod.ext rfl w.property⟩
  left_inv y := Subtype.ext (Subtype.ext ((WithLp.equiv 2 _).injective
    (Prod.ext (congrArg Prod.fst y.property).symm rfl)))
  right_inv _ := rfl

/-- **Axis, mirror and other fiber sizes are unchanged by transverse ball coordinates.**
In the closed square-sum unit ball with coordinates $(v,z)$, fix $v$ and multiply the angular
coordinate of $z$ by $n\ge1$. On $z=0$ both the cyclic and folded projections have singleton
fibers. Off that axis the cyclic fiber has $n$ points. The folded fiber has $n$ points where the
angular image is real and $2n$ elsewhere, also on the outer sphere.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problems 22.9 and 22.10, printed p. 121. -/
theorem axis_counts {n : ℕ} (hn : n ≠ 0) (x : B) :
    Nat.card {y : B // (y.val.fst, angular n y.val.snd) = (x.val.fst, angular n x.val.snd)} =
        (if x.val.snd = 0 then 1 else n) ∧
    Nat.card {y : B // (y.val.fst, fold (angular n y.val.snd)) =
        (x.val.fst, fold (angular n x.val.snd))} =
      (if x.val.snd = 0 then 1 else if (angular n x.val.snd).im = 0 then n else 2 * n) := by
  constructor
  · refine (Nat.card_congr (fiberEquiv x (angular n) (norm_angular n))).trans ?_
    refine Eq.trans ?_ (rotation_count hn (diskPart x))
    apply Nat.card_congr; apply Equiv.subtypeEquivProp; funext y; apply propext
    exact (Subtype.ext_iff (a1 := spinning n y) (a2 := spinning n (diskPart x))).symm
  · let f := fun z => fold (angular n z)
    have hf (z : ℂ) : ‖f z‖ = ‖z‖ := (fold_norm _).trans (norm_angular n z)
    refine (Nat.card_congr (fiberEquiv x f hf)).trans ?_
    refine Eq.trans ?_ (dihedral_count hn (diskPart x))
    apply Nat.card_congr; apply Equiv.subtypeEquivProp; funext y; apply propext
    change _ ↔ folding (spinning n y) = folding (spinning n (diskPart x))
    rw [Subtype.ext_iff, Subtype.ext_iff]; rfl

end Topology.DiskSymmetry
