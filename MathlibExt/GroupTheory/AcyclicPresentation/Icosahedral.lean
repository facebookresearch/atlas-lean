/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The two-relator acyclic presentation

We use the two oriented relations $a^5=b^3$ and $b^3=(ab)^2$. To detect the common
power itself, retain signs in a two-dimensional representation over the field of five elements.
-/

@[expose] public section

namespace AcyclicPresentation

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

abbrev W := FreeGroup Bool
abbrev a : W := FreeGroup.of false
abbrev b : W := FreeGroup.of true

def rel : Bool → W
  | false => a ^ 5 * (b ^ 3)⁻¹
  | true => b ^ 3 * ((a * b) ^ 2)⁻¹

abbrev MarkedGroup := PresentedGroup (Set.range rel)
abbrev gen (x : Bool) : MarkedGroup := PresentedGroup.of x

lemma relations : gen false ^ 5 = gen true ^ 3 ∧ gen true ^ 3 = (gen false * gen true) ^ 2 := by
  constructor <;> apply mul_inv_eq_one.mp
  · simpa [gen, PresentedGroup.of, rel] using PresentedGroup.one_of_mem (Set.mem_range_self false :
      rel false ∈ Set.range rel)
  · simpa [gen, PresentedGroup.of, rel] using PresentedGroup.one_of_mem (Set.mem_range_self true :
      rel true ∈ Set.range rel)

abbrev power := gen false ^ 5

lemma power_central : power ∈ Subgroup.center MarkedGroup := by
  rw [Subgroup.mem_center_iff]; intro x
  have h : ∀ i, gen i ∈ Subgroup.centralizer ({power} : Set MarkedGroup) := by
    intro i; rw [Subgroup.mem_centralizer_singleton_iff]; cases i
    · exact Commute.self_pow _ _
    · rw [show power = gen true ^ 3 from relations.1]; exact Commute.self_pow _ _
  exact (Subgroup.mem_centralizer_singleton_iff.mp (PresentedGroup.generated_by _ _ h x)).eq

/-- **Abelian quotients of the two-relator presentation are trivial.** For the relations
$a^5=b^3=(ab)^2$, every homomorphism into an abelian group is trivial. In particular,
abelianization cannot detect a nontrivial loop in this presentation.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the unimodular exponent
matrix. The homomorphism formulation is derived here. -/
theorem abelian_image {H : Type*} [CommGroup H] (f : MarkedGroup →* H) : f = 1 := by
  have h := congrArg f relations.1; have k := congrArg f relations.2
  simp only [map_pow, map_mul, mul_pow] at h k
  have hb : f (gen true) = f (gen false) ^ 2 := by
    exact mul_right_cancel ((pow_succ' (f (gen true)) 2).symm.trans k)
  rw [hb, ← pow_mul] at h
  have ha : f (gen false) = 1 := by
    have e : f (gen false) ^ 5 * 1 = f (gen false) ^ 5 * f (gen false) := by
      simpa only [mul_one, ← pow_succ] using h
    exact (mul_left_cancel e).symm
  apply PresentedGroup.ext; intro i; change f (gen i) = 1; cases i <;> simp [hb, ha]

instance perfect : Group.IsPerfect MarkedGroup := by
  apply Group.subsingleton_abelianization_iff_isPerfect.mp
  have h := abelian_image (Group.Abelianization.of : MarkedGroup →* _)
  constructor; intro x y
  obtain ⟨u,rfl⟩ := Group.Abelianization.surjective_of MarkedGroup x
  obtain ⟨v,rfl⟩ := Group.Abelianization.surjective_of MarkedGroup y
  rw [h]; rfl

private instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev Sheet := SL(2, ZMod 5)

def A : Sheet := ⟨!![-1,-1;0,-1], by norm_num [Matrix.det_fin_two]⟩
def B : Sheet := ⟨!![0,1;-1,1], by norm_num [Matrix.det_fin_two]⟩

def step : Bool → Sheet | false => A | true => B

private lemma entries {x y : Sheet} (h : ∀ i j, x.1 i j = y.1 i j) : x = y :=
  Subtype.ext (Matrix.ext h)

lemma binary_relations : A ^ 5 = -1 ∧ B ^ 3 = -1 ∧ (A * B) ^ 2 = -1 := by
  refine ⟨entries ?_, entries ?_, entries ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    decide +kernel

/-- **A binary icosahedral representation of the acyclic presentation.** Over the field
of five elements the determinant-one matrices with rows $(-1,-1),(0,-1)$ and $(0,1),(-1,1)$
satisfy the two relators. Sending the marked generators to these matrices defines a
homomorphism from the presented group.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the dodecahedral quotient
and its central lift. The explicit finite-field matrices are derived here. -/
def binary : MarkedGroup →* Sheet := PresentedGroup.toGroup (f := step) (by
  rintro w ⟨i,rfl⟩; cases i <;> simp [rel, FreeGroup.lift_apply_of, step,
    binary_relations.1, binary_relations.2.1, binary_relations.2.2])

lemma binary_gen (i) : binary (gen i) = step i := PresentedGroup.toGroup.of ..

lemma binary_power : binary power = -1 := by
  rw [power, map_pow, binary_gen]; exact binary_relations.1

private lemma upper : SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide)
    (1 : ZMod 5) = A ^ 6 := by
  apply entries; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

private lemma lower : SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide)
    (1 : ZMod 5) = B * A ^ 24 * B⁻¹ := by
  apply entries; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

/-- **The two matrices generate the full binary icosahedral quotient.** The homomorphism
from the two-relator presentation onto the determinant-one matrices over the field of five
elements is surjective. Both elementary shear directions are already in its image.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the order-$120$ group and
its rotational quotient. Generation in this matrix model is derived here. -/
theorem binary_onto : Function.Surjective binary := by
  have ha : A ∈ binary.range := ⟨gen false, binary_gen false⟩
  have hb : B ∈ binary.range := ⟨gen true, binary_gen true⟩
  intro x; change x ∈ binary.range
  apply Matrix.SL2.transvection_induction (· ∈ binary.range) _ _ x
  · intro i j h c
    have hu : SpecialLinearGroup.transvection h (1 : ZMod 5) ∈ binary.range := by
      fin_cases i <;> fin_cases j
      · exact (h rfl).elim
      · rw [upper]; exact binary.range.pow_mem ha _
      · rw [lower]; exact binary.range.mul_mem (binary.range.mul_mem hb (binary.range.pow_mem ha _))
          (binary.range.inv_mem hb)
      · exact (h rfl).elim
    let S : Multiplicative (ZMod 5) →* Sheet :=
      { toFun := fun t => SpecialLinearGroup.transvection h t.toAdd
        map_one' := by simp
        map_mul' := fun t u => SpecialLinearGroup.transvection_add h _ _ }
    have hp := binary.range.pow_mem hu c.val
    change (S (Multiplicative.ofAdd 1)) ^ c.val ∈ binary.range at hp
    rw [← map_pow] at hp; convert hp using 1
    congr 1; change c = c.val • (1 : ZMod 5); simp [nsmul_eq_mul]
  · exact fun _ _ => binary.range.mul_mem

lemma card_sheet : Nat.card Sheet = 120 := by
  rw [Matrix.card_SL_field (𝔽 := ZMod 5) 2]; norm_num [Fin.prod_univ_two, Nat.card_eq_fintype_card]

abbrev projective : MarkedGroup →* PSL(2, ZMod 5) :=
  (QuotientGroup.mk' (Subgroup.center Sheet)).comp binary

/-- **The projective image and the central sign.** The projective image of the marked
presentation is the full group of order $60$. The common power has trivial projective
image but nontrivial determinant-one image. In particular the presented group has a
nontrivial central element even though every abelian image is trivial.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the order-$60$ quotient and
the common central power. The projective matrix realization is derived here. -/
theorem projective_image : Function.Surjective projective ∧ Nat.card (PSL(2, ZMod 5)) = 60 ∧
    projective power = 1 ∧ binary power ≠ 1 := by
  have hc : Nat.card (Subgroup.center Sheet) = 2 := by
    rw [Nat.card_congr (center_equiv_rootsOfUnity' (R := ZMod 5) (0 : Fin 2)).toEquiv]
    simpa using (IsPrimitiveRoot.neg_one 5 (by decide : 5 ≠ 2)).card_rootsOfUnity (R := ZMod 5)
  have hn := (Subgroup.center Sheet).card_eq_card_quotient_mul_card_subgroup
  rw [card_sheet, hc] at hn
  change 120 = Nat.card (PSL(2, ZMod 5)) * 2 at hn
  refine ⟨(QuotientGroup.mk'_surjective _).comp binary_onto, by omega, ?_, ?_⟩
  · change QuotientGroup.mk' _ (binary power) = 1
    apply (QuotientGroup.eq_one_iff _).mpr; rw [binary_power, Subgroup.mem_center_iff]
    intro g; apply Subtype.ext; simp
  · rw [binary_power]; decide +kernel

end AcyclicPresentation
