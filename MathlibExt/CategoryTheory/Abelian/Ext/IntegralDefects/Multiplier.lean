/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.IntegralDefects.Quotient
public import MathlibExt.CategoryTheory.Abelian.Ext.IntegralDefects.Torsion
import Mathlib.Tactic

/-!
# Detecting torsion and divisibility with one multiplier
-/

public noncomputable section
open CategoryTheory CategoryTheory.Abelian
open scoped AddSubgroup
namespace AddCommGrpCat.IntegralDefects
universe w
variable (n : ℕ) (G : Type*) [AddCommGroup G]

lemma torsion_subsingleton :
    Subsingleton G[n] ↔ Function.Injective (nsmulAddMonoidHom (α := G) n) := by
  rw [injective_iff_map_eq_zero]; constructor
  · intro h a ha
    exact congrArg Subtype.val (h.elim (⟨a, AddSubgroup.torsionBy.nsmul_iff.mpr ha⟩ : G[n]) 0)
  · intro h; refine ⟨fun x y => ?_⟩; apply Subtype.ext
    have z (a : G[n]) : a.val = 0 := h a.val (AddSubgroup.torsionBy.nsmul_iff.mp a.property)
    exact (z x).trans (z y).symm

private lemma characters_trivial (B : Type*) [AddCommGroup B] :
    Subsingleton (B →+ AddCircle (1 : ℚ)) ↔ Subsingleton B := by
  constructor
  · intro h; refine ⟨fun a b => sub_eq_zero.mp ?_⟩
    apply CharacterModule.eq_zero_of_character_apply; intro c
    exact DFunLike.congr_fun (h.elim c 0) (a-b)
  · intro h; exact ⟨fun c d => AddMonoidHom.ext fun a => by rw [h.elim a 0, map_zero, map_zero]⟩

lemma residues_trivial (hn : 0 < n) : Subsingleton (G →+ ZMod n) ↔
    Function.Surjective (nsmulAddMonoidHom (α := G) n) := by
  constructor
  · intro h
    let M := (nsmulAddMonoidHom (α := G) n).range
    let q := QuotientAddGroup.mk' M
    have killed (x : G ⧸ M) : n • x = 0 := by
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective M x
      rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; exact ⟨b, rfl⟩
    have hh : Subsingleton ((G ⧸ M) →+ ZMod n) := ⟨fun f g => AddMonoidHom.ext fun x => by
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective M x
      exact DFunLike.congr_fun (h.elim (f.comp q) (g.comp q)) a⟩
    have hc := (boundedValues n hn killed).injective.subsingleton
    exact AddMonoidHom.range_eq_top.mp (QuotientAddGroup.subsingleton_iff.mp
      ((characters_trivial _).mp hc))
  · intro h; refine ⟨fun c d => AddMonoidHom.ext fun x => ?_⟩
    obtain ⟨a, rfl⟩ := h x
    change c (n • a) = d (n • a)
    rw [map_nsmul, map_nsmul, ZModModule.char_nsmul_eq_zero, ZModModule.char_nsmul_eq_zero]

variable (A : Type) [AddCommGroup A] [HasExt.{w} AddCommGrpCat.{0}]

/-- **The quotient of integral Ext by a prime is the residue dual of source prime torsion.**
For every prime $p$, $\operatorname{Ext}^1(A,\mathbb Z)/p$ is isomorphic as a group to
$\operatorname{Hom}(A[p],\mathbb Z/p)$. The comparison takes an extension represented by a
rational-circle character, restricts it to $A[p]$, and reads $j/p$ modulo $\mathbb Z$ as $j$.
The formula in fact holds with any positive integer in place of $p$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 9(a, b), printed pp. 320–321, for the criteria. This explicit prime-defect
isomorphism and its extension to positive integers are derived here. -/
def quotientEquiv (hn : 0 < n) :
    (Ext.{w} (of A) (of ℤ) 1 ⧸ (nsmulAddMonoidHom (α := Ext.{w} (of A) (of ℤ) 1) n).range) ≃+
    (A[n] →+ ZMod n) :=
  (quotientCharacters n A hn).trans (boundedValues n hn AddSubgroup.torsionBy.nsmul)

lemma quotientEquiv_boundary (hn : 0 < n) (c : A →+ AddCircle (1 : ℚ)) (a : A[n]) :
    (residueEquiv n hn (quotientEquiv.{w} n A hn (QuotientAddGroup.mk
      (boundary rational_exact A c)) a)).val = c a :=
  (boundedValues_read ..).trans (quotientCharacters_boundary n A hn c a)

lemma ext_surjective_iff (hn : 0 < n) :
    Function.Surjective (nsmulAddMonoidHom (α := Ext.{w} (of A) (of ℤ) 1) n) ↔
      Function.Injective (nsmulAddMonoidHom (α := A) n) := by
  rw [← AddMonoidHom.range_eq_top, ← QuotientAddGroup.subsingleton_iff, ← torsion_subsingleton,
    ← characters_trivial A[n]]
  exact (quotientCharacters.{w} n A hn).toEquiv.subsingleton_congr

lemma ext_injective_iff (hn : 0 < n) :
    Function.Injective (nsmulAddMonoidHom (α := Ext.{w} (of A) (of ℤ) 1) n) ↔
      Function.Surjective (reduction n A) := by
  rw [← torsion_subsingleton, ← AddMonoidHom.range_eq_top, ← QuotientAddGroup.subsingleton_iff]
  exact (torsionEquiv.{w} n A hn).toEquiv.subsingleton_congr

end AddCommGrpCat.IntegralDefects
