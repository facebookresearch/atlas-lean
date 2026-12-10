/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GenusCharacters
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Compute the proper classes and genera at discriminant −56

## References

* F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §4.2, Proposition 4.8, p. 64, and §4.3, Proposition 4.14, pp. 72–73.
-/

namespace BinaryQuadraticForm.FormClass

open MetaMathlibExt

@[expose] public local instance : Fact (¬ IsSquare (-56 : ℤ)) :=
  ⟨by rintro ⟨x, hx⟩; nlinarith [sq_nonneg x]⟩

@[expose] public local instance : Fact ((-56 : ℤ) % 4 = 0 ∨ (-56 : ℤ) % 4 = 1) := ⟨by decide⟩

private lemma fundamental_neg56 : IsFundamentalDiscriminant (-56) :=
  Or.inr ⟨-14, rfl, by rw [← Int.squarefree_natAbs]; decide +kernel, by decide⟩

/-- **A generator at discriminant $-56$.** The positive proper form class group is cyclic
of order four. The class of $(3,2,5)$ has order four, with square the class of $(2,0,7)$.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §4.2, Proposition 4.8, p. 64, and §4.3, Proposition 4.14, pp. 72–73. The computation at $-56$ is derived here by aligning and reducing forms. -/
public theorem posDef_class_group_neg56 :
    let G := mk (D := (-56)) 3 2 5 (by decide) (by decide)
    let T := mk (D := (-56)) 2 0 7 (by decide) (by decide)
    G ^ 2 = T ∧ orderOf G = 4 ∧ Nat.card (posDefSubgroup (-56) (by decide)) = 4 ∧
      IsCyclic (posDefSubgroup (-56) (by decide)) := by
  intro G T
  have hsq : G ^ 2 = T := by
    have he : G = mk (D := (-56)) 3 (-4) 6 (by decide) (by decide) :=
      mk_eq_mk_iff.mpr (properlyEquivalent_iff_exists.mpr ⟨1, -1, 0, 1, by decide, by decide⟩)
    have hm : mk (D := (-56)) 3 (-4) 6 (by decide) (by decide) ^ 2 =
        mk (D := (-56)) 9 (-4) 2 (by decide) (by decide) := by
      rw [pow_two]
      exact mk_mul_mk (D := -56) (a₁ := 3) (a₂ := 3) (b := -4) (j := 2)
        (c₁ := 6) (c₂ := 6) (hd₁ := by decide) (hp₁ := by decide)
        (hd₂ := by decide) (hp₂ := by decide) (hd := by decide) (hp := by decide) rfl rfl
    rw [he, hm]
    exact mk_eq_mk_iff.mpr (properlyEquivalent_iff_exists.mpr ⟨0, -1, 1, -1, by decide, by decide⟩)
  have hT : T ≠ 1 := by
    intro e
    change mk (D := (-56)) 2 0 7 (by decide) (by decide) =
      mk (D := (-56)) 1 0 14 (by decide) (by decide) at e
    have h := GaussClassNumberTotient.eq_of_equiv_of_reduced (F := (2,0,7)) (G := (1,0,14))
      (by norm_num [IsGaussReduced, discrim]) (by norm_num [IsGaussReduced, discrim])
      (mk_eq_mk_iff.mp e)
    exact (by decide : (2 : ℤ) ≠ 1) (congrArg Prod.fst h)
  have h₄ : G ^ 4 = 1 := by
    have hi : T = T⁻¹ := rfl
    calc G ^ 4 = (G ^ 2) ^ 2 := pow_mul G 2 2
         _ = T * T := by rw [hsq, pow_two]
         _ = 1 := by nth_rw 2 [hi]; exact mul_inv_cancel T
  have ho : orderOf G = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
    (fun e ↦ hT (hsq.symm.trans e)) h₄
  have hc : Nat.card (posDefSubgroup (-56) (by decide)) = 4 :=
    (card_posDefSubgroup (by decide : (-56 : ℤ) < 0)).trans (by decide +kernel)
  let H := posDefSubgroup (-56) (by decide)
  have : Finite H := finite_posDefSubgroup (by decide : (-56 : ℤ) < 0)
  let g : H := ⟨G, (mk_mem_posDefSubgroup (by decide)).mpr (by decide)⟩
  have ho' : orderOf g = 4 := (orderOf_injective H.subtype Subtype.val_injective g).symm.trans ho
  exact ⟨hsq, ho, hc, isCyclic_of_orderOf_eq_card g (ho'.trans hc.symm)⟩

private lemma factors_neg56 : (-56 : ℤ).natAbs.primeFactors = {2, 7} := by decide +kernel

private lemma seven_mem_neg56 : 7 ∈ (-56 : ℤ).natAbs.primeFactors := by
  rw [factors_neg56]; decide

private lemma characters_neg56 {x : FormClass (-56)} (hx : x ∈ posDefSubgroup (-56) (by decide)) :
    genusCharacter x 2 = genusCharacter x 7 := by
  have h := prod_genusCharacter_eq_one (by decide) fundamental_neg56 hx
  rw [factors_neg56, Finset.prod_insert (by decide), Finset.prod_singleton] at h
  rcases genusCharacter_eq_one_or_neg_one fundamental_neg56 x seven_mem_neg56 with e | e <;>
    rw [e] at h ⊢ <;> linarith

/-- **The two genera at discriminant $-56$.** Two positive classes are in the same genus
exactly when their characters at $7$ agree. On the principal class and $(2,0,7)$ this
character is $+1$; on $(3,2,5)$ and $(3,-2,5)$ it is $-1$.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §4.2, Proposition 4.8, p. 64, and §4.3, Proposition 4.14, pp. 72–73. The genus partition is derived here using the genus-character criterion on
the four reduced representatives. -/
public theorem genera_neg56 :
    let T := mk (D := (-56)) 2 0 7 (by decide) (by decide)
    let G := mk (D := (-56)) 3 2 5 (by decide) (by decide)
    let J := mk (D := (-56)) 3 (-2) 5 (by decide) (by decide)
    (∀ x ∈ posDefSubgroup (-56) (by decide), ∀ y ∈ posDefSubgroup (-56) (by decide),
      SameGenus x y ↔
      genusCharacter x 7 = genusCharacter y 7) ∧
    genusCharacter (1 : FormClass (-56)) 7 = 1 ∧ genusCharacter T 7 = 1 ∧
      genusCharacter G 7 = -1 ∧ genusCharacter J 7 = -1 := by
  intro T G J
  have h₇ := seven_mem_neg56
  have h₃ : IsCoprime (3 : ℤ) (-56) := ⟨19, 1, by decide⟩
  have h₉ : IsCoprime (9 : ℤ) (-56) := ⟨25, 4, by decide⟩
  have hT : (9 : ℤ) ∈ intValues T := mem_intValues_mk.mpr ⟨1, 1, by decide⟩
  have hG : (3 : ℤ) ∈ intValues G := mem_intValues_mk.mpr ⟨1, 0, by decide⟩
  have hJ : (3 : ℤ) ∈ intValues J := mem_intValues_mk.mpr ⟨1, 0, by decide⟩
  refine ⟨?_, genusCharacter_one fundamental_neg56 h₇, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [sameGenus_iff_genusCharacter_eq (by decide) fundamental_neg56 hx hy]
    refine ⟨fun h ↦ h 7 h₇, fun he p hp ↦ ?_⟩
    rw [factors_neg56, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [characters_neg56 hx, characters_neg56 hy, he]
    · exact he
  · rw [genusCharacter_eq fundamental_neg56 hT h₉ h₇]; decide +kernel
  · rw [genusCharacter_eq fundamental_neg56 hG h₃ h₇]; decide +kernel
  · rw [genusCharacter_eq fundamental_neg56 hJ h₃ h₇]; decide +kernel

end BinaryQuadraticForm.FormClass
