/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# The three branch permutations at full level seven

## References

* J. S. Milne, *Modular Functions and Modular Forms*, Theorem 2.22 and Example 2.23.
-/

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
namespace Matrix.ProjectiveSpecialLinearGroup

private instance flscInst1 : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev G := SL(2,ZMod 7)
private abbrev P := PSL(2,ZMod 7)
private abbrev s : G := ⟨!![0,-1;1,0],by decide +kernel⟩
private abbrev t : G := ⟨!![1,1;0,1],by decide +kernel⟩

private lemma center7 (A : G) : A∈Subgroup.center G ↔ A=1 ∨ A= -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]; constructor
  · rintro ⟨r,hr,he⟩; rw [Fintype.card_fin] at hr
    rcases (by decide +kernel : ∀ r : ZMod 7, r^2=1 → r=1 ∨ r= -1) r hr with rfl|rfl
    · left; apply Subtype.ext; simpa using he.symm
    · right; apply Subtype.ext; exact he.symm.trans (by decide +kernel)
  · rintro (rfl|rfl)
    · exact ⟨1,by decide +kernel,by decide +kernel⟩
    · exact ⟨-1,by decide +kernel,by decide +kernel⟩

private lemma size : Nat.card P=168 := by
  classical
  have Gc := Matrix.card_SL_field (𝔽 := ZMod 7) 2
  norm_num [Fin.prod_univ_two] at Gc
  have Cc : Nat.card (Subgroup.center G)=2 := by
    let S : Finset G := {1,-1}
    have mem (a : G) : a∈Subgroup.center G ↔ a∈S := by simp [center7,S]
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem),Nat.card_eq_fintype_card,Fintype.card_coe]
    decide +kernel
  have D := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
  change Nat.card G=Nat.card P*Nat.card (Subgroup.center G) at D
  rw [Cc,Nat.card_eq_fintype_card (α := G),Gc] at D; omega

private lemma cycleData {A : G} {l : ℕ} [Fact l.Prime] (pow : A ^ l = 1 ∨ A ^ l = -1)
    (nz : ¬ (A=1 ∨ A= -1)) :
    let g : P := QuotientGroup.mk A
    (∀ x : P, ∀ k : ℕ, x*g^k=x ↔ l ∣ k) ∧ Nat.card (P ⧸ Subgroup.zpowers g)=168/l := by
  intro g
  have e : orderOf g=l := by
    apply orderOf_eq_prime
    · change (QuotientGroup.mk' (Subgroup.center G) A)^l=1
      rw [←map_pow]; exact (QuotientGroup.eq_one_iff _).mpr ((center7 _).mpr pow)
    · intro h; exact nz ((center7 _).mp ((QuotientGroup.eq_one_iff _).mp h))
  constructor
  · intro x k; rw [mul_eq_left,←orderOf_dvd_iff_pow_eq_one,e]
  · have := Fintype.ofFinite P
    have c := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers g)
    rw [size,Nat.card_eq_fintype_card (α := ↥(Subgroup.zpowers g)),Fintype.card_zpowers,e] at c
    exact Nat.eq_div_of_mul_eq_left (Fact.out : l.Prime).ne_zero c.symm

/-- **Branch cycles for the full-level-seven projective fiber.**
Right translation by the images of $S$, $ST$ and $T$ has orbit lengths $2,3,7$ respectively.
The counts of the cycles are $84,56,24$; the last number counts cusp cycles of width seven.
Their contributions in Riemann–Hurwitz give genus three.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, Theorem 2.22 and Example 2.23, pp. 37–38. The permutation partitions and their contributions are derived here from the printed level-seven index and genus calculation. -/
public theorem full_level_seven_projective_branch_cycles :
    let s : SL(2,ZMod 7) := ⟨!![0,-1;1,0],by decide +kernel⟩
    let t : SL(2,ZMod 7) := ⟨!![1,1;0,1],by decide +kernel⟩
    let A := [((QuotientGroup.mk s : PSL(2,ZMod 7)),2,84),
      (QuotientGroup.mk (s*t),3,56),(QuotientGroup.mk t,7,24)]
    Nat.card (PSL(2,ZMod 7))=168 ∧ (∀ (r : PSL(2,ZMod 7) × ℕ × ℕ), r ∈ A →
      (∀ x : PSL(2,ZMod 7), ∀ k : ℕ, x*r.1^k=x ↔ r.2.1∣k) ∧
      Nat.card (PSL(2,ZMod 7) ⧸ Subgroup.zpowers r.1)=r.2.2) ∧
      ∀ genus : ℤ, 2*genus-2= -2*168+84*(2-1)+56*(3-1)+24*(7-1) ↔ genus=3 := by
  intro S T A; refine ⟨size,?_,by intro genus; omega⟩
  intro r hr; simp only [A,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact cycleData (A := s) (l := 2) (Or.inr (by decide +kernel)) (by decide +kernel)
  · exact cycleData (A := s*t) (l := 3) (Or.inr (by decide +kernel)) (by decide +kernel)
  · exact cycleData (A := t) (l := 7) (Or.inl (by decide +kernel)) (by decide +kernel)

end Matrix.ProjectiveSpecialLinearGroup
