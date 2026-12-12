/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RationalQuotientTor.Naturality
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Marked cyclic classes for the fixed coefficient group of rational residues
-/

@[expose] public noncomputable section
open CategoryTheory
open scoped nonZeroDivisors
namespace ModuleCat.RationalQuotientTor

private lemma cyclicTorsion (n : ℕ) [NeZero n] (z : ZMod n) :
    z ∈ Submodule.torsion ℤ (ModuleCat.of ℤ (ZMod n)) := by
  refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast NeZero.ne n)⟩, ?_⟩
  change (n : ℤ) • z = 0; simp [zsmul_eq_mul]

/-- **Over a finite cyclic input the rational quotient boundary is the cyclic coordinate.**
If $n>0$, the boundary from first Tor of $\mathbb Z/n$ with $\mathbb Q/\mathbb Z$ is an
isomorphism to $\mathbb Z/n$. In particular the inverse image of the residue of $1$ is a
specified class, not a choice of an abstract generator.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 2, printed p. 267, for the general Tor computation. The marked cyclic coordinate
is derived here. -/
def cyclic (n : ℕ) [NeZero n] : ((Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ZMod n))).obj
    (ModuleCat.of ℤ (AddCircle (1 : ℚ))) ≃+ ZMod n :=
  AddEquiv.ofBijective (boundary (ModuleCat.of ℤ (ZMod n))).hom.toAddMonoidHom
    ⟨boundary_injective _, fun z => by
      change z ∈ (boundary (ModuleCat.of ℤ (ZMod n))).hom.range
      rw [range_boundary]; exact cyclicTorsion n z⟩

lemma cyclic_read (n : ℕ) [NeZero n] (z) : cyclic n z = boundary (ModuleCat.of ℤ (ZMod n)) z := rfl

abbrev generator (n : ℕ) [NeZero n] := (cyclic n).symm 1
lemma generator_order (n : ℕ) [NeZero n] : addOrderOf (generator n) = n := by
  rw [generator, AddEquiv.addOrderOf_eq, ZMod.addOrderOf_one]

/-- **A homomorphism out of a cyclic group sends the marked Tor class to its chosen element.**
For $n>0$ and a homomorphism $f:\mathbb Z/n\to A$, change the first input on first Tor with
$\mathbb Q/\mathbb Z$. Under the boundary the image of the marked class is exactly $f(1)$.
Thus the formula remembers the homomorphism and its sign, not just the order of its image.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 2, printed p. 267, for the torsion identification. The marked map is derived here. -/
lemma generator_map {A : ModuleCat.{0} ℤ} (n : ℕ) [NeZero n] (f : ModuleCat.of ℤ (ZMod n) ⟶ A) :
    boundary A (((Tor (ModuleCat.{0} ℤ) 1).map f).app (ModuleCat.of ℤ (AddCircle (1 : ℚ)))
      (generator n)) = f 1 := by
  have h := ConcreteCategory.congr_hom (boundary_natural f) (generator n)
  apply h.trans; exact congrArg f ((cyclic n).apply_symm_apply 1)

end ModuleCat.RationalQuotientTor
