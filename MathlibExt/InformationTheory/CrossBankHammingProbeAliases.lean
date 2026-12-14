/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Rectangular two-flip distance probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed word agreement, pp. 132–134. Vadhan defines relative Hamming distance. This
restricted probe experiment uses unnormalized counts and proves its complete ambiguity condition.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CrossBankHammingProbeAliases
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Distance to a probe that toggles one bit in each bank.** Encode each unknown
word relative to a fixed reference: ones are precisely its differing coordinates. Starting
from its weight, toggling one reference bit changes distance by plus or minus one according
to whether that unknown bit was zero or one. This is an integer count, not a relative distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed word agreement, pp. 132–134. Vadhan compares indexed words by the fraction of
unequal sites. This two-bank integer probe reading is defined here. -/
def readout (x : I → ℤ) (y : J → ℤ) (i : I) (j : J) :=
  (∑ k,x k)+(∑ k,y k)+2-2*(x i+y j)

/-- **Two-bank distance readings have exactly two coupled constant-shift freedoms.**
Assume both banks are nonempty and four candidate arrays have binary entries. Sharing all
cross-bank two-flip distances is equivalent to a constant difference in each bank, coupled
by the bank sizes minus two. Each nonzero shift requires that whole bank to switch between
uniform zero and uniform one. If the bank sizes differ and both exceed two, the readings
identify both arrays. For equal banks an all-one bank can exchange roles with an all-zero bank.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed word agreement, pp. 132–134. Vadhan defines coordinatewise Hamming comparison. The
rectangular probe fiber and size-dependent identifiability are proved here. -/
theorem fibers (i₀ : I) (j₀ : J) (x X : I → ℤ) (y Y : J → ℤ)
    (hx : ∀ i, (x i = 0 ∨ x i = 1) ∧ (X i = 0 ∨ X i = 1))
    (hy : ∀ j, (y j = 0 ∨ y j = 1) ∧ (Y j = 0 ∨ Y j = 1)) :
    let m := (Fintype.card I:ℤ); let n := (Fintype.card J:ℤ)
    let u := X i₀-x i₀; let v := Y j₀-y j₀
    ((∀ i j,readout x y i j=readout X Y i j) ↔
      (∀ i,X i=x i+u) ∧ (∀ j,Y j=y j+v) ∧ (m-2)*u+(n-2)*v=0) ∧
      (2 < m → 2 < n → m≠n → (∀ i j,readout x y i j=readout X Y i j) → x=X ∧ y=Y) ∧
      (m=n → ∀ i : I,∀ j : J,readout (fun _ ↦ 1) (fun _ ↦ 0) i j=
        readout (fun _ ↦ 0) (fun _ ↦ 1) i j) := by
  classical
  intro m n u v
  have formula (a : I → ℤ) (b : J → ℤ) (u v : ℤ) i j :
      readout (fun k ↦ a k+u) (fun k ↦ b k+v) i j=readout a b i j+(m-2)*u+(n-2)*v := by
    simp only [readout,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]; dsimp only [m,n]; ring
  have fiber : (∀ i j,readout x y i j=readout X Y i j) ↔
      (∀ i,X i=x i+u) ∧ (∀ j,Y j=y j+v) ∧ (m-2)*u+(n-2)*v=0 := by
    constructor
    · intro same; have origin := same i₀ j₀
      have row i : X i=x i+u := by
        have h := same i j₀; dsimp [readout] at h origin; dsimp [u]; omega
      have col j : Y j=y j+v := by
        have h := same i₀ j; dsimp [readout] at h origin; dsimp [v]; omega
      refine ⟨row,col,?_⟩; rw [funext row,funext col,formula] at origin; omega
    · rintro ⟨row,col,h⟩ i j; rw [funext row,funext col,formula]; omega
  refine ⟨fiber,?_,?_⟩
  · intro hm hn different same; obtain ⟨row,col,h⟩ := fiber.mp same
    have cases' (a b : ℤ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) : b-a=0 ∨ b-a=1 ∨ b-a= -1 := by omega
    have a := cases' _ _ (hx i₀).1 (hx i₀).2; have b := cases' _ _ (hy j₀).1 (hy j₀).2
    change u=0 ∨ u=1 ∨ u= -1 at a; change v=0 ∨ v=1 ∨ v= -1 at b
    have z : u=0 ∧ v=0 := by
      rcases a with a|a|a <;> rcases b with b|b|b <;> rw [a,b] at h ⊢ <;> omega
    exact ⟨funext (fun i ↦ by rw [row,z.1,add_zero]),funext (fun j ↦ by rw [col,z.2,add_zero])⟩
  · intro eq i j; dsimp [readout]; simp only [sum_const,card_univ,nsmul_eq_mul]
    dsimp [m,n] at eq; omega

end MathlibExt.InformationTheory.CrossBankHammingProbeAliases
