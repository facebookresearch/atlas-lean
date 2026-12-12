/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Maximum-likelihood split of two stretched binary runs at fixed input length.**
An observed word has runs of lengths $A+1,B+1$; the input has two runs with $K$ additional
symbols beyond their mandatory first symbols. Assume $K\le\min(A,B)$. Each input symbol
is repeated a positive geometric number of times with the same continuation probability.
For a split $x,K-x$ of the extra symbols, the number of compatible repeat patterns is
$\binom Ax\binom B{K-x}$. All patterns have the same likelihood at fixed total lengths.
The modes are exactly the integers in the closed unit window ending at
$(A+1)(K+1)/(A+B+2)$, with both endpoints allowed in case of a tie.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §17.3, p. 347 (optimal decoding).
Proved here: the two-run split likelihood and its integer mode criterion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem repeat_run_allocation_mode (A B K : ℕ) (hA : K ≤ A) (hB : K ≤ B) :
    let W := fun x => A.choose x * B.choose (K-x)
    let N := A+B+2
    let H := (A+1)*(K+1)
    (∀ x ≤ K, (((Finset.range A).powersetCard x) ×ˢ
      ((Finset.range B).powersetCard (K-x))).card = W x) ∧
    (∀ x < K, W (x+1)*(x+1)*(B+1-(K-x)) = W x*(A-x)*(K-x)) ∧
      ∀ x ≤ K, (∀ j ≤ K, W j ≤ W x) ↔ N*x ≤ H ∧ H ≤ N*(x+1) := by
  intro W N H
  have recurrence (x : ℕ) (hx : x < K) :
      W (x+1)*(x+1)*(B+1-(K-x)) = W x*(A-x)*(K-x) := by
    let y := K-(x+1)
    have n : K-x=y+1 := by dsimp [y]; omega
    have h := Nat.choose_succ_right_eq A x
    have g := Nat.choose_succ_right_eq B y
    dsimp only [W]; rw [n,show B+1-(y+1)=B-y by omega]; change _*B.choose y*_*_=_
    calc
      _ = (A.choose (x+1)*(x+1))*(B.choose y*(B-y)) := by ring
      _ = (A.choose x*(A-x))*(B.choose (y+1)*(y+1)) := by rw [h,g]
      _ = _ := by ring
  have compare (x : ℕ) (hx : x < K) :
      (W x ≤ W (x+1) ↔ N*(x+1) ≤ H) ∧ (W (x+1) ≤ W x ↔ H ≤ N*(x+1)) := by
    have ht := recurrence x hx
    have w : 0 < W x := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    have n : 0 < (x+1)*(B+1-(K-x)) := Nat.mul_pos (by omega) (by omega)
    let L := (x+1)*(B+1-(K-x)); let R := (A-x)*(K-x)
    have e : W (x+1)*L=W x*R := by dsimp [L,R]; simpa only [Nat.mul_assoc] using ht
    have h₁ : W x ≤ W (x+1) ↔ L ≤ R := calc
      _ ↔ W x*L ≤ W (x+1)*L := (mul_le_mul_iff_left₀ n).symm
      _ ↔ W x*L ≤ W x*R := by rw [e]
      _ ↔ L ≤ R := mul_le_mul_iff_right₀ w
    have h₂ : W (x+1) ≤ W x ↔ R ≤ L := calc
      _ ↔ W (x+1)*L ≤ W x*L := (mul_le_mul_iff_left₀ n).symm
      _ ↔ W x*R ≤ W x*L := by rw [e]
      _ ↔ R ≤ L := mul_le_mul_iff_right₀ w
    have a : x ≤ A := by omega
    have k : x ≤ K := by omega
    have b : K-x ≤ B+1 := by omega
    have diff : (R:ℤ)-(L:ℤ) = (H:ℤ)-((N*(x+1):ℕ):ℤ) := by
      dsimp only [R,L,H,N]; push_cast [Nat.cast_sub b,Nat.cast_sub a,Nat.cast_sub k]; ring
    rw [h₁,h₂]; constructor <;> constructor <;> intro c
    all_goals apply Int.ofNat_le.mp; have cc := Int.ofNat_le.mpr c; linarith only [cc,diff]
  refine ⟨fun x _ => by simp [W,Finset.card_powersetCard],recurrence,?_⟩; intro x hx; constructor
  · intro best; constructor
    · cases x with
      | zero => simp
      | succ j => exact (compare j (by omega)).1.mp (best j (by omega))
    · by_cases edge : x=K
      · subst x; dsimp [H,N]; exact Nat.mul_le_mul_right _ (by omega)
      · exact (compare x (by omega)).2.mp (best (x+1) (by omega))
  · rintro ⟨lo,hi⟩ j hj; rcases le_total j x with le|le
    · have up : ∀ i, j ≤ i → i ≤ x → W j ≤ W i := by
        intro i h; induction i,h using Nat.le_induction with
        | base => intro; rfl
        | succ k hk ih => intro last; apply (ih (by omega)).trans ((compare k (by omega)).1.mpr ?_)
                          exact (Nat.mul_le_mul_left N last).trans lo
      exact up x le le_rfl
    · induction j,le using Nat.le_induction with
      | base => rfl
      | succ i h ih => apply ((compare i (by omega)).2.mpr ?_).trans (ih (by omega))
                       exact hi.trans (Nat.mul_le_mul_left N (by omega))

end InformationTheory
