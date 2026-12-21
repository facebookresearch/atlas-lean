/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Simultaneous exact Hamming shells for four binary words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7,
Nos. 1–3 (2011), 1–336, §5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a
fraction. The exact integer shell spectrum for a common received word is proved here.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.EquidistantFourWordShellSpectrum

/-- **Exact shell intersections in a four-row column panel.**
For each row there are $s$ singleton columns on which only that row is one. Each of the
three splits into two pairs occurs in $b$ columns. In the split blocks the row patterns
are 000, 011, 101, and 110. A received word is specified by seven sets of positions
for its ones, indexed from zero within each block. The four mismatch counts must all
equal $D$; a smaller distance is not accepted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming
distance. This predicate uses unnormalized counts and equality. -/
def shell (s b D : ℕ) : Prop :=
  ∃ A B C H X Y Z : Finset ℕ,
    A ⊆ Finset.range s ∧ B ⊆ Finset.range s ∧ C ⊆ Finset.range s ∧ H ⊆ Finset.range s ∧
    X ⊆ Finset.range b ∧ Y ⊆ Finset.range b ∧ Z ⊆ Finset.range b ∧
    s - A.card + B.card + C.card + H.card + X.card + Y.card + Z.card = D ∧
    A.card + (s - B.card) + C.card + H.card + X.card + (b - Y.card) + (b - Z.card) = D ∧
    A.card + B.card + (s - C.card) + H.card + (b - X.card) + Y.card + (b - Z.card) = D ∧
    A.card + B.card + C.card + (s - H.card) + (b - X.card) + (b - Y.card) + Z.card = D

private def counts (s b D : ℕ) := ∃ u v w t x y z : ℕ,
  u ≤ s ∧ v ≤ s ∧ w ≤ s ∧ t ≤ s ∧ x ≤ b ∧ y ≤ b ∧ z ≤ b ∧
    s - u + v + w + t + x + y + z = D ∧
    u + (s - v) + w + t + x + (b - y) + (b - z) = D ∧
    u + v + (s - w) + t + (b - x) + y + (b - z) = D ∧
    u + v + w + (s - t) + (b - x) + (b - y) + z = D

private theorem counted (s b D : ℕ) : shell s b D ↔ counts s b D := by
  constructor
  · rintro ⟨A,B,C,H,X,Y,Z,a,h,c,d,e,f,g,eq⟩
    have small {S : Finset ℕ} {k} (ss : S ⊆ Finset.range k) : S.card ≤ k := by
      simpa using Finset.card_le_card ss
    exact ⟨_,_,_,_,_,_,_,small a,small h,small c,small d,small e,small f,small g,eq⟩
  · rintro ⟨u,v,w,t,x,y,z,a,h,c,d,e,f,g,eq⟩
    refine ⟨Finset.range u, Finset.range v, Finset.range w, Finset.range t,
      Finset.range x, Finset.range y, Finset.range z, Finset.range_mono a, Finset.range_mono h,
      Finset.range_mono c, Finset.range_mono d, Finset.range_mono e, Finset.range_mono f,
      Finset.range_mono g, ?_⟩
    simpa only [Finset.card_range] using eq

/-- **Three positive split blocks fill every parity hole in the common shell spectrum.**
Let each singleton block have $s$ columns and each of the three balanced split blocks
have $b$ columns, with no other sites. If $b=0$, the attainable common mismatch counts
are exactly $s+2j$ for $0≤j≤s$. If $b>0$, an integer $D≥0$ occurs exactly when
$2s+3b≤2D≤6s+3b$. Thus there is no missing integer between the endpoints in the
positive-split case; when no integer meets the bounds there is no common shell.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §5.1, Definition 5.2, p. 133. Vadhan defines distance as the
fraction of mismatching symbols. This integer shell spectrum is proved here. -/
theorem spectrum (s b D : ℕ) : shell s b D ↔
    if b = 0 then ∃ j ≤ s, D = s + 2 * j else 2*s + 3*b ≤ 2*D ∧ 2*D ≤ 6*s + 3*b := by
  rw [counted]
  constructor
  · rintro ⟨u,v,w,t,x,y,z,hu,hv,hw,ht,hx,hy,hz,h₁,h₂,h₃,h₄⟩
    by_cases h : b = 0
    · rw [ite_eq_left h]; exact ⟨u,hu,by omega⟩
    · rw [ite_eq_right h]; constructor <;> omega
  · by_cases h : b = 0
    · rw [ite_eq_left h]; rintro ⟨j,hj,rfl⟩
      refine ⟨j,j,j,j,0,0,0,hj,hj,hj,hj,by omega,by omega,by omega,?_⟩
      exact ⟨by omega,by omega,by omega,by omega⟩
    · rw [ite_eq_right h]; rintro ⟨hl,hr⟩
      let m := 2*D - (2*s + 3*b)
      have hm : m + (2*s + 3*b) = 2*D := by dsimp [m]; omega
      have hs : m ≤ 4*s := by omega
      let r := m/4
      let k := b/2
      have rem : m = 4*r ∨ m = 4*r+1 ∨ m = 4*r+2 ∨ m = 4*r+3 := by dsimp [r]; omega
      have bb : b = 2*k ∨ b = 2*k+1 := by dsimp [k]; omega
      rcases rem with a | a | a | a
      · have parity : b = 2*k := by omega
        refine ⟨r, r, r, r, k, k, k, ?_⟩
        repeat' constructor <;> omega
      · have parity : b = 2*k + 1 := by omega
        refine ⟨r+1, r, r, r, k+1, k+1, k+1, ?_⟩
        repeat' constructor <;> omega
      · have parity : b = 2*k := by omega
        refine ⟨r+1, r+1, r, r, k+1, k, k, ?_⟩
        repeat' constructor <;> omega
      · have parity : b = 2*k + 1 := by omega
        refine ⟨r+1, r+1, r+1, r, k+1, k+1, k, ?_⟩
        repeat' constructor <;> omega

end MathlibExt.InformationTheory.EquidistantFourWordShellSpectrum
