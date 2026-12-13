/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

/-!
# The multiplication extension of the Prüfer group
-/

@[expose] public noncomputable section
open CategoryTheory AddCommGroup
namespace AddCommGrpCat.PruferBounded
variable (p r : ℕ)

abbrev sequenceRow : ShortComplex AddCommGrpCat.{0} :=
  let q := ZMod.lift (p ^ r) ⟨CharacterModule.int.divByNat _, CharacterModule.int.divByNat_self _⟩
  let f : ZMod (p ^ r) →+ primaryComponent (AddCircle (1 : ℚ)) p :=
    q.codRestrict _ fun a => ⟨r, by
      rw [← map_nsmul, ZModModule.char_nsmul_eq_zero (p ^ r), map_zero]⟩
  ShortComplex.mk (ofHom f) (p ^ r • 𝟙 _) (by
    apply ConcreteCategory.hom_ext; intro a; change p ^ r • f a = 0
    rw [← map_nsmul, ZModModule.char_nsmul_eq_zero (p ^ r), map_zero])

private def residue : ZMod (p ^ r) →+ AddCircle (1 : ℚ) :=
  ZMod.lift (p ^ r) ⟨CharacterModule.int.divByNat _, CharacterModule.int.divByNat_self _⟩

private lemma residue_cast (j : ℤ) : residue p r j = ((j / (p ^ r) : ℚ) : AddCircle (1 : ℚ)) := by
  rw [residue, ZMod.lift_coe]
  change j • (↑((↑(p ^ r) : ℚ)⁻¹) : AddCircle (1 : ℚ)) = _
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Nat.cast_pow, div_eq_mul_inv]

private abbrev stage := (sequenceRow p r).f.hom

private lemma stage_injective [NeZero p] : Function.Injective (stage p r) := by
  rw [injective_iff_map_eq_zero]; intro a ha
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective a
  have h := congrArg Subtype.val ha
  change residue p r (j : ZMod _) = 0 at h
  rw [residue, ZMod.lift_coe] at h
  change j • (↑((↑(p ^ r) : ℚ)⁻¹) : AddCircle (1 : ℚ)) = 0 at h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
  have e := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := p ^ r) (pow_pos (NeZero.pos p) r)
  rw [one_div] at e
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h
  rw [e] at hd; exact hd

private lemma stage_range [NeZero p] : (stage p r).range =
    (nsmulAddMonoidHom (α := primaryComponent (AddCircle (1 : ℚ)) p) (p ^ r)).ker := by
  ext x; constructor
  · rintro ⟨a, rfl⟩
    change p ^ r • stage p r a = 0
    rw [← map_nsmul, ZModModule.char_nsmul_eq_zero (p ^ r), map_zero]
  · intro h
    have hx : p ^ r • x.val = 0 := congrArg Subtype.val h
    obtain ⟨m, _, hm⟩ :=
      (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) (pow_pos (NeZero.pos p) r)).mp hx
    refine ⟨((m : ℤ) : ZMod (p ^ r)), Subtype.ext ?_⟩
    exact (residue_cast p r m).trans (by
      simpa only [Int.cast_natCast, Nat.cast_pow, mul_one] using hm)

/-- **Power multiplication is onto on the corresponding rational residue subgroup.**
For $p>0$, each rational residue killed by some power of $p$ is a $p^r$-fold multiple of
an element of the same subgroup of $\mathbb Q/\mathbb Z$. For prime $p$ this is the Prüfer group.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 6, printed p. 320, for the Ext calculation with $\mathbb Z/p$ coefficients.
Example 3F.2, printed p. 311, identifies the prime-power residues with the Prüfer group.
The division property is derived here. -/
lemma multiply_surjective [NeZero p] : Function.Surjective
    (nsmulAddMonoidHom (α := primaryComponent (AddCircle (1 : ℚ)) p) (p ^ r)) := by
  intro x
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x.val
  let y : AddCircle (1 : ℚ) := ↑(q / (p ^ r : ℚ))
  have hy : p ^ r • y = x.val := by
    change p ^ r • (↑(q / (p ^ r : ℚ)) : AddCircle (1 : ℚ)) = _
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow, mul_comm,
      div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p)))]
    exact hq
  obtain ⟨k, hk⟩ := x.property
  exact ⟨⟨y, k + r, by rw [pow_add, mul_smul, hy]; exact hk⟩, Subtype.ext hy⟩

/-- **The multiplication extension has cyclic kernel in the Prüfer group.**
For $p>0$, let $P$ be the subgroup of rational residues killed by some power of $p$; for prime
$p$ it is the Prüfer group. Embed the cyclic group of order $p^r$ in $P$ by sending $j$ to
$j/p^r$ modulo the integers. Follow this by multiplication by $p^r$ on $P$. The sequence is
short exact.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 6, printed p. 320, for the prime-coefficient Ext computation. The marked
sequence for all $r$ is derived here; Example 3F.2, printed p. 311, identifies the
prime-power denominator model. -/
lemma shortExact [NeZero p] : (sequenceRow p r).ShortExact where
  exact := ShortComplex.ab_exact_iff_range_eq_ker.mpr (by
    exact stage_range p r)
  mono_f := (mono_iff_injective _).mpr (stage_injective p r)
  epi_g := (epi_iff_surjective _).mpr (multiply_surjective p r)

lemma left_value (j : ℤ) : ((sequenceRow p r).f (j : ZMod (p ^ r))).val =
    ((j / (p ^ r) : ℚ) : AddCircle (1 : ℚ)) :=
  residue_cast p r j
lemma right_value (x : primaryComponent (AddCircle (1 : ℚ)) p) :
    (sequenceRow p r).g x = p ^ r • x := by rfl

end AddCommGrpCat.PruferBounded
