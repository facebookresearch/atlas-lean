/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteCyclic
public import MathlibExt.CategoryTheory.Abelian.Ext.IntegralDefects.Boundary
public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Tactic

/-!
# The torsion subgroup of integral Ext
-/

public noncomputable section
open CategoryTheory CategoryTheory.Abelian
open scoped AddSubgroup
namespace AddCommGrpCat.IntegralDefects
universe w
variable (n : ℕ) (A : Type) [AddCommGroup A]

def reduction : (A →+ ℤ) →+ (A →+ ZMod n) where
  toFun f := (Int.castAddHom (ZMod n)).comp f
  map_zero' := AddMonoidHom.comp_zero _
  map_add' _ _ := AddMonoidHom.ext fun _ => Int.cast_add ..

variable [HasExt.{w} AddCommGrpCat.{0}]

private lemma push_mul (e : Ext.{w} (of A) (of ℤ) 1) :
    e.comp (Ext.mk₀ (intModSequence n).f) (add_zero 1) = n • e := by
  have f : (intModSequence n).f = n • 𝟙 (of ℤ) := by
    apply ConcreteCategory.hom_ext; intro x; rfl
  rw [f]; change e.precomp (of ℤ) (add_zero 1) (Ext.addEquiv₀.symm (n • 𝟙 (of ℤ))) = _
  rw [map_nsmul, map_nsmul]; exact congrArg (n • ·) (Ext.comp_mk₀_id e)

private def residueBoundary (hn : 0 < n) : (A →+ ZMod n) →+
    AddSubgroup.torsionBy (Ext.{w} (of A) (of ℤ) 1) n :=
  (boundary (intModSequence_exact n hn) A).codRestrict _ fun f =>
    AddSubgroup.torsionBy.nsmul_iff.mpr ((push_mul ..).symm.trans
      ((boundary_range (intModSequence_exact n hn) _).mp ⟨f, rfl⟩))

private lemma residue_onto (hn : 0 < n) : Function.Surjective (residueBoundary.{w} n A hn) := by
  intro x
  obtain ⟨c, hc⟩ := (boundary_range (intModSequence_exact n hn) x.val).mpr
    ((push_mul n A x.val).trans (AddSubgroup.torsionBy.nsmul_iff.mp x.property))
  exact ⟨c, Subtype.ext hc⟩

private lemma residue_ker (hn : 0 < n) :
    (residueBoundary.{w} n A hn).ker = (reduction n A).range := by
  ext c
  change residueBoundary n A hn c = 0 ↔ ∃ f, (Int.castAddHom (ZMod n)).comp f = c
  rw [← Subtype.coe_inj]; exact boundary_zero (intModSequence_exact n hn) c

/-- **The torsion in integral Ext consists of residue characters modulo integral lifts.**
For any abelian group $A$ and $n>0$, the kernel of multiplication by $n$ on
$\operatorname{Ext}^1(A,\mathbb Z)$ is additively isomorphic to the homomorphisms
$A\to\mathbb Z/n$ modulo the reductions of homomorphisms $A\to\mathbb Z$.
The inverse sends a residue character to the pullback of the multiplication extension.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 9(a, b), printed pp. 320–321, for the divisibility and torsion criteria.
The explicit residue-character isomorphism is derived here. -/
def torsionEquiv (hn : 0 < n) : AddSubgroup.torsionBy (Ext.{w} (of A) (of ℤ) 1) n ≃+
    (A →+ ZMod n) ⧸ (reduction n A).range :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (residue_onto n A hn)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (residue_ker n A hn))

lemma torsionEquiv_inverse (hn : 0 < n) (c : A →+ ZMod n) :
    ((torsionEquiv.{w} n A hn).symm (QuotientAddGroup.mk c)).val =
      boundary (intModSequence_exact n hn) A c := by
  unfold torsionEquiv; rfl

end AddCommGrpCat.IntegralDefects
