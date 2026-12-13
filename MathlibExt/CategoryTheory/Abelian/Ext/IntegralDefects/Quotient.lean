/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.IntegralDefects.Boundary
public import MathlibExt.CategoryTheory.Abelian.Ext.IntegralDefects.Characters
import Mathlib.Tactic

/-!
# The quotient of integral Ext by multiplication
-/

public noncomputable section
open CategoryTheory CategoryTheory.Abelian
open scoped AddSubgroup
namespace AddCommGrpCat.IntegralDefects
universe w
variable (n : ℕ) (A : Type) [AddCommGroup A] [HasExt.{w} AddCommGrpCat.{0}]
local notation "D" => AddCircle (1 : ℚ)
private def presented : (A →+ D) →+
    Ext.{w} (of A) (of ℤ) 1 ⧸ (nsmulAddMonoidHom (α := Ext.{w} (of A) (of ℤ) 1) n).range :=
  (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := Ext.{w} (of A) (of ℤ) 1) n).range).comp
    (boundary rational_exact A)

private lemma presented_onto : Function.Surjective (presented.{w} n A) :=
  (QuotientAddGroup.mk'_surjective _).comp (rational_onto A)

private lemma presented_ker (hn : 0 < n) : (presented.{w} n A).ker =
    (nsmulAddMonoidHom (α := A →+ D) n).range := by
  ext c
  change (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := Ext.{w} (of A) (of ℤ) 1) n).range)
    (boundary rational_exact A c) = 0 ↔ ∃ b : A →+ D, n • b = c
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; constructor
  · rintro ⟨e, he⟩
    obtain ⟨b, rfl⟩ := rational_onto A e
    have hz : boundary rational_exact A (c - n • b) = 0 := by
      rw [map_sub, map_nsmul]; exact sub_eq_zero.mpr he.symm
    obtain ⟨q, hq⟩ := (boundary_zero rational_exact _).mp hz
    apply (character_multiple n A c).mpr; intro a
    have h := DFunLike.congr_fun hq a.val
    have qa : q a = 0 := by
      have hna : n • q a = 0 := by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp a.property, map_zero]
      have hmul : (n : ℚ) * q a = 0 := by simpa only [nsmul_eq_mul] using hna
      exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    change rationalRow.g.hom (q a) = c a - n • b a at h
    rw [qa, map_zero, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp a.property,
      map_zero, sub_zero] at h
    exact h.symm
  · rintro ⟨b, rfl⟩; exact ⟨boundary rational_exact A b, (map_nsmul _ _ _).symm⟩

/-- **Restrictions to source torsion calculate integral Ext modulo multiples.**
For $n>0$, restricting a rational-circle character of $A$ to $A[n]$ identifies
$\operatorname{Ext}^1(A,\mathbb Z)/n$ with $\operatorname{Hom}(A[n],\mathbb Q/\mathbb Z)$.
The restriction is independent of the character presenting the extension class, and every
character of the torsion subgroup occurs. No finite-generation hypothesis is needed.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 9(a, b), printed pp. 320–321, for the criteria. This character form of the
quotient obstruction is derived here. -/
def quotientCharacters (hn : 0 < n) :
    (Ext.{w} (of A) (of ℤ) 1 ⧸ (nsmulAddMonoidHom (α := Ext.{w} (of A) (of ℤ) 1) n).range) ≃+
    (A[n] →+ D) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (presented_onto n A)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (presented_ker n A hn)).trans (restrictionEquiv n A))

lemma quotientCharacters_boundary (hn : 0 < n) (c : A →+ D) (a : A[n]) :
    quotientCharacters n A hn (QuotientAddGroup.mk (boundary rational_exact A c)) a = c a := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective _ (presented_onto.{w} n A)
  change restrictionEquiv n A ((QuotientAddGroup.quotientAddEquivOfEq (presented_ker.{w} n A hn))
    (e.symm (e (QuotientAddGroup.mk c)))) a = _
  rw [e.symm_apply_apply]; exact restrictionEquiv_mk n A c a

end AddCommGrpCat.IntegralDefects
