/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Agreement spectra with a forbidden ordered color pair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan defines pairwise independence of hash values. The fixed
inventories, forbidden ordered pair and integer disagreement spectrum are local.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.ForbiddenColorAgreementSpectrum

/-- **Feasible disagreement count for a directed color assignment.**
Two inventories have the same three multiplicities $A,B,C$. A nonnegative integer table
records the number of positions of each ordered color pair and has those row and column
totals. The cell from the first to the second color must vanish. The count $k$ is the
sum outside the diagonal, not the chance of a match under independent draws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan defines independence of two hash outputs. This
fixed-inventory assignment predicate is defined here. -/
def admits (A B C k : ℕ) : Prop := ∃ T : Fin 3 → Fin 3 → ℕ,
  (∀ i, ∑ j, T i j = ![A,B,C] i) ∧ (∀ j, ∑ i, T i j = ![A,B,C] j) ∧
  T 0 1 = 0 ∧ k + (∑ i, T i i) = A + B + C

private theorem triangle (A B C k : ℕ) : admits A B C k ↔
    ∃ u v w : ℕ, u ≤ A ∧ v ≤ B ∧ w ≤ C ∧ u ≤ w ∧ v ≤ w ∧ w ≤ u+v ∧ k = u+v+w := by
  constructor
  · rintro ⟨T,r,c,z,h⟩
    have a := r 0; have b := r 1; have d := r 2
    have f := c 0; have g := c 1; have l := c 2
    simp [Fin.sum_univ_three,z] at a b d f g l h
    exact ⟨T 0 2, T 1 0 + T 1 2, T 2 0 + T 2 1, by omega, by omega, by omega,
      by omega,by omega,by omega,by omega⟩
  · rintro ⟨u,v,w,ua,vb,wc,uw,vw,lim,rfl⟩
    let T : Fin 3 → Fin 3 → ℕ :=
      ![![A-u,0,u], ![u+v-w,B-v,w-u], ![w-v,v,C-w]]
    refine ⟨T,?_,?_,by simp [T],?_⟩
    · intro i; fin_cases i <;> simp [T,Fin.sum_univ_three] <;> omega
    · intro j; fin_cases j <;> simp [T,Fin.sum_univ_three] <;> omega
    · simp [T,Fin.sum_univ_three]; omega

/-- **The forced reverse-direction traffic has a parity-constrained interval.**
Give the three colors strictly positive multiplicities $A,B,C$. For $k$ disagreements and
$q$ transitions from color two to color one, with no transitions in the other direction,
a table exists exactly when $q≤A,B$, $3q≤k$, $k≤2C+q$, and $k+q≤2(A+B)$,
with $k$ and $q$ of the same parity. The totals for the incoming and outgoing inventories
are fixed separately, and all three colors occur in both inventories.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan specifies joint hash output probabilities. The attainable
integer traffic with an excluded direction is proved here. -/
theorem reverseTraffic (A B C k q : ℕ) (_ha : 0 < A) (_hb : 0 < B) (_hc : 0 < C) :
    (∃ T : Fin 3 → Fin 3 → ℕ, (∀ i, ∑ j, T i j = ![A,B,C] i) ∧
      (∀ j, ∑ i, T i j = ![A,B,C] j) ∧ T 0 1 = 0 ∧ T 1 0 = q ∧
      k + (∑ i,T i i) = A+B+C) ↔ q ≤ A ∧ q ≤ B ∧ 3*q ≤ k ∧ k ≤ 2*C+q ∧
      k+q ≤ 2*(A+B) ∧ k%2 = q%2 := by
  constructor
  · rintro ⟨T,r,c,z,back,h⟩; have a := r 0; have b := r 1; have d := r 2
    have f := c 0; have g := c 1; have l := c 2
    simp [Fin.sum_univ_three,z] at a b d f g l h
    repeat' constructor <;> omega
  · rintro ⟨qa,qb,lo,hi,lim,par⟩
    let w := (k-q)/2; let u := min A w; let v := w+q-u
    have bounds : u ≤ A ∧ v ≤ B ∧ w ≤ C ∧ q ≤ u ∧ q ≤ v ∧ u ≤ w ∧ v ≤ w ∧
        u+v = w+q ∧ k = u+v+w := by dsimp [v,u,w]; repeat' constructor <;> omega
    obtain ⟨ua,vb,wc,qu,qv,uw,vw,bal,tot⟩ := bounds
    let T : Fin 3 → Fin 3 → ℕ := ![![A-u,0,u], ![q,B-v,w-u], ![w-v,v,C-w]]
    refine ⟨T,?_,?_,by simp [T],by simp [T],?_⟩
    · intro i; fin_cases i <;> simp [T,Fin.sum_univ_three] <;> omega
    · intro j; fin_cases j <;> simp [T,Fin.sum_univ_three] <;> omega
    · simp [T,Fin.sum_univ_three]; omega

/-- **A forbidden directed color pair leaves no interior holes above one disagreement.**
Use three strictly positive integer multiplicities $A,B,C$. Put $W=\min(C,A+B)$ and
$M=W+\min(A,W)+\min(B,W)$. In a ternary assignment with those multiplicities on both
sides and with no first-to-second assignment, exactly zero and the integers from two
through $M$ are achievable disagreement counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan defines pairwise independence of hash outputs. The
spectrum under the missing assignment is proved here. -/
theorem spectrum (A B C k : ℕ) (ha : 0 < A) (hb : 0 < B) (_hc : 0 < C) :
    let W := min C (A+B)
    admits A B C k ↔ k = 0 ∨ (2 ≤ k ∧ k ≤ W + min A W + min B W) := by
  dsimp only; rw [triangle]; constructor
  · rintro ⟨u,v,w,hu,hv,hw,uw,vw,lim,e⟩
    by_cases z : k = 0
    · exact Or.inl z
    · right; constructor <;> omega
  · rintro (rfl | ⟨lo,hi⟩)
    · exact ⟨0,0,0,by omega,by omega,by omega,by omega,by omega,by omega,rfl⟩
    · let w := min (min C (A+B)) (k/2)
      let u := min A w
      let v := k-w-u
      refine ⟨u,v,w,?_⟩; dsimp [v,u,w]
      repeat' constructor <;> omega

end MathlibExt.Combinatorics.ForbiddenColorAgreementSpectrum
