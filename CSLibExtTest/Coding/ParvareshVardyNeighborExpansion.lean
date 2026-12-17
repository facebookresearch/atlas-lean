/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ParvareshVardyNeighborExpansion
public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic

open Cslib.CodingTheory.PVExpansion Polynomial Finset

namespace CSLibExtTest.Coding.ParvareshVardyNeighborExpansion

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
private abbrev F := ZMod 19

/-- **Three messages in a box of four digit monomials.** Over the nineteen-element field,
take $E=Y^2+1$, $h=m=2$ and messages $0,Y,-Y$. Each vertex emits nineteen edges, but the
last two have the same neighbor at label zero. The neighborhood has exactly 56 vertices,
against the theorem's lower bound 33 and the sharpened lower bound 51. Here $K=3<2^2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.4, Theorem 5.34, pp. 156–157, covers K<h^m as well as equality. This F₁₉ example is supplied
here: three messages give 56 neighbors, versus 33 from the source factor and 51 from the sharper
loss. -/
public theorem nineteen_labels :
    let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    let E := X ^ 2 - C (-1 : ZMod 19)
    let S : Finset (ZMod 19)[X] := {0, X, -X}
    let T := neighborhood E 2 2 S
    Irreducible E ∧ S.card = 3 ∧ 33 ≤ T.card ∧ 51 ≤ T.card ∧ T.card = 56 := by
  intro _ E S T
  have hm : E.Monic := monic_X_pow_sub_C _ (by decide)
  have hi : Irreducible E := irreducible_X_pow_sub_C_of_prime (by decide) (by decide)
  have hd : E.degree = 2 := degree_X_pow_sub_C (by decide : 0 < 2) _
  have hn : (X : F[X]) ≠ -X := by
    intro he
    have h := congrArg (fun p : F[X] ↦ p.coeff 1) he
    simp only [coeff_X_one, coeff_neg] at h
    exact (by decide : (1 : F) ≠ -1) h
  have hcard : S.card = 3 := by simp [S, hn, Ne.symm (X_ne_zero (R := F))]
  have hpow : X ^ 2 %ₘ E = (-1 : F[X]) := by
    have h := modByMonic_eq_of_dvd_sub (p₁ := X ^ 2) (p₂ := -1) hm (by simp [E])
    rw [h, modByMonic_eq_self_iff hm]; simp [hd]
  have hX : X %ₘ E = X := (modByMonic_eq_self_iff hm).mpr (by simp [hd])
  have hneg : (-X : F[X]) %ₘ E = -X := (modByMonic_eq_self_iff hm).mpr (by simp [hd])
  have h₀ : neighbor E 2 2 0 = fun y : F ↦ (y, (![0,0] : Fin 2 → F)) := by
    funext y; refine Prod.ext rfl ?_; funext i; fin_cases i <;> simp [neighbor]
  have h₁ : neighbor E 2 2 X = fun y : F ↦ (y, (![y,-1] : Fin 2 → F)) := by
    funext y; refine Prod.ext rfl ?_; funext i; fin_cases i <;> simp [neighbor, hX, hpow]
  have h₂ : neighbor E 2 2 (-X) = fun y : F ↦ (y, (![-y,-1] : Fin 2 → F)) := by
    funext y; refine Prod.ext rfl ?_; funext i; fin_cases i <;> simp [neighbor, hneg, hpow]
  have hex : T.card = 56 := by
    change (neighborhood E 2 2 S).card = 56
    simp only [neighborhood, S, biUnion_insert, singleton_biUnion, h₀, h₁, h₂]
    decide +kernel
  have h := (expansion hm hi 2 2 S (by rw [hcard]; decide) (by
    intro f hf
    simp only [S, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · rw [degree_zero, hd]; decide
    · simp [hd]
    · simp [hd])).2
  rw [hcard, ZMod.card, show E.natDegree = 2 from natDegree_X_pow_sub_C _] at h
  exact ⟨hi, hcard, h.2, h.1, hex⟩

-- An irreducible linear modulus *does* have a field root. The rank proof still works,
-- even at that label: here there is no loss at all, independently of which messages are used.
example {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h m : ℕ) (S : Finset F[X])
    (hk : S.card ≤ h ^ m) (hS : ∀ f ∈ S, f.degree < 1) :
    (neighborhood (X : F[X]) h m S).card = S.card * Fintype.card F := by
  have hex := expansion (monic_X (R := F)) irreducible_X h m S hk (by simpa using hS)
  apply le_antisymm
  · apply (card_biUnion_le (s := S) (t := fun f ↦ univ.image (neighbor X h m f))).trans_eq
    simp only [hex.1, sum_const, Nat.nsmul_eq_mul]
  · simpa only [natDegree_X, Nat.sub_self, Nat.mul_zero, Nat.sub_zero] using hex.2.1

end CSLibExtTest.Coding.ParvareshVardyNeighborExpansion
