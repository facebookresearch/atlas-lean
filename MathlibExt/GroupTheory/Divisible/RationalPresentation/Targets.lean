/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Divisible.RationalPresentation.Reduced
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

/-!
# Bounded targets and a torsion quotient of rational summands
-/

public noncomputable section
namespace AddCommGroup.RationalPresentation
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

lemma part_eq_top [DivisibleBy G ℤ] : part G = ⊤ :=
  AddMonoidHom.range_eq_top.mpr (evaluation_onto.mpr ⟨inferInstance⟩)

/-- **The divisible part of a group of bounded exponent is zero.** If a single positive
integer annihilates $G$, the rational-summand evaluation map into $G$ has zero image.
This does not hold for torsion groups of unbounded exponent in general.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320, for divisible groups and rational presentations.
The bounded-target obstruction is derived here. -/
lemma part_eq_bot_of_killed (n : ℕ) (hn : 0 < n) (hk : ∀ x : G, n • x = 0) : part G = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨f, rfl⟩ := (mem_part x).mp hx
  have e : n • ((n : ℚ)⁻¹) = 1 := by simp [nsmul_eq_mul, Nat.ne_of_gt hn]
  exact ((congrArg f e).symm.trans (f.map_nsmul n _)).trans (hk _)

lemma prod_mem_part (x : G × H) : x ∈ part (G × H) ↔ x.1 ∈ part G ∧ x.2 ∈ part H := by
  constructor
  · intro hx; exact ⟨mapsTo_part (AddMonoidHom.fst G H) hx, mapsTo_part (AddMonoidHom.snd G H) hx⟩
  · rintro ⟨hg, hh⟩
    obtain ⟨f, hf⟩ := (mem_part x.1).mp hg; obtain ⟨g, hg'⟩ := (mem_part x.2).mp hh
    exact (mem_part x).mpr ⟨f.prod g, Prod.ext hf hg'⟩

/-- **The kernel of a rational presentation need not be a rational subspace.**
For the canonical presentation of $\mathbb Q/\mathbb Z$, the kernel contains a vector whose
half does not belong to the kernel. The presentation is by additive groups, not a quotient
in the category of rational vector spaces.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320, for the quotient of abelian groups. This obstruction for
the canonical presentation of rational residues is derived here. -/
lemma kernel_not_closed_under_halving : ∃ v ∈ (evaluation (AddCircle (1 : ℚ))).ker,
    (1 / 2 : ℚ) • v ∉ (evaluation (AddCircle (1 : ℚ))).ker := by
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
  refine ⟨Finsupp.single f 1, ?_, ?_⟩
  · change evaluation _ (.single f 1) = 0
    rw [evaluation_single]; exact AddCircle.coe_period (1 : ℚ)
  · rw [Finsupp.smul_single]; change evaluation _ (.single f _) ≠ 0
    rw [evaluation_single]; change (((1 / 2 : ℚ) * 1 : ℚ) : AddCircle (1 : ℚ)) ≠ 0
    rw [mul_one]; intro hz
    have e := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := 2) (by decide)
    norm_num at e; rw [hz, addOrderOf_zero] at e; omega

end AddCommGroup.RationalPresentation
