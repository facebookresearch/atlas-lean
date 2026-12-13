/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Cyclic disagreement after geometric skipping

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures symbol disagreements along aligned words. Here a
retained successor replaces the known next coordinate, with a geometric number of skipped sites.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.GeometricSkipDisagreementWiring
open Finset

/-- **Inverse update of a calibrated next-visible disagreement score.**
From site $i$, stop on the next bit or skip it with probability $q$ and
continue. If that next bit equals the current one, the true disagreement
score is $q$ times its successor's score; if changed, it is one minus that
quantity. The successor input and output here are already measured with
common offset $f$ and gain $g$. The flag is true at a changed edge.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan counts Hamming disagreements at aligned addresses. This
reader instead compares a current bit with the next geometrically retained bit on a named cycle.
-/
noncomputable def update (q f g : ℝ) (flip : Bool) (x : ℝ) :=
  if flip then f+g-q*(x-f) else f+q*(x-f)

private theorem monochrome (b : Fin 3 → Bool) : ∃ i j,i≠j ∧ b i=b j := by
  by_cases h : b 0=b 1
  · exact ⟨0,1,by decide,h⟩
  by_cases k : b 0=b 2
  · exact ⟨0,2,by decide,k⟩
  exact ⟨1,2,by decide,by cases e : b 0 <;> cases t : b 1 <;> cases r : b 2 <;> simp_all⟩

/-- **Three distinct successors on each branch calibrate a geometric-skip reader.**
On a finite named roster with given successor map and measured scores suppose
a reference flag pattern satisfies the displayed updates. Both skip rates
are strictly between zero and one and both gains are positive; both floors
are arbitrary. Specify three unchanged edges with different successor scores
and three changed edges with different successor scores. Any fitting rival
then has the same rate, floor and gain. Its flags may differ only where twice
the skip rate times the successor's score above floor equals the gain. At
those sites either flag gives the same update. If the reference has even
change parity, flipping a chosen set there preserves even parity exactly for
sets of even size. This is the bit-closure condition on one circular tour.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance. The ambiguity here
concerns a single thinned comparison read separately at each named site, not its global distance
sum. -/
theorem calibrate {I : Type*} [Fintype I] [DecidableEq I] (next : I → I) (z : I → ℝ)
    (b : I → Bool) (l h : Fin 3 → I) (q f g Q F G : ℝ) (rate : q ∈ Set.Ioo (0 : ℝ) 1 ∧ Q ∈
        Set.Ioo (0 : ℝ) 1)
    (gain : 0 < g ∧ 0 < G) (low : ∀ j, b (l j) = false) (high : ∀ j, b (h j) = true)
    (ls : Function.Injective (fun j ↦ z (next (l j)))) (hs : Function.Injective (fun j ↦ z
        (next (h j))))
    (read : ∀ i, z i = update q f g (b i) (z (next i))) :
    let pivot := fun i ↦ 2*q*(z (next i)-f)=g
    (∀ B : I → Bool,(∀ i,z i=update Q F G (B i) (z (next i))) ↔
      Q=q ∧ F=f ∧ G=g ∧ ∀ i,B i≠b i → pivot i) ∧
    ∀ T : Finset I,let B := fun i ↦ if i∈T then !(b i) else b i
      ((∀ i,z i=update q f g (B i) (z (next i))) ∧ (∏ i,if B i then (-1:ℤ) else 1)=(∏ i,if b i
          then (-1:ℤ) else 1)) ↔
        (∀ i∈T,pivot i) ∧ Even T.card := by
  classical
  intro pivot
  have point (i : I) (c : Bool) : z i=update q f g c (z (next i)) ↔ (c≠b i → pivot i) := by
    rw [read i]
    cases hb : b i <;> cases c
    · simp [update]
    · rw [imp_iff_right (by decide : true ≠ false)]
      change (f+q*(z (next i)-f)=f+g-q*(z (next i)-f)) ↔ 2*q*(z (next i)-f)=g
      constructor <;> intro v <;> linarith only [v]
    · rw [imp_iff_right (by decide : false ≠ true)]
      change (f+g-q*(z (next i)-f)=f+q*(z (next i)-f)) ↔ 2*q*(z (next i)-f)=g
      constructor <;> intro v <;> linarith only [v]
    · simp [update]
  constructor
  · intro B; constructor
    · intro r; have both i := (read i).symm.trans (r i)
      obtain ⟨i,j,ne,same⟩ := monochrome (fun i ↦ B (l i))
      have x := both (l i)
      have y := both (l j)
      change B (l i)=B (l j) at same; rw [low,same] at x; rw [low] at y
      have d : z (next (l i))-z (next (l j))≠0 := sub_ne_zero.mpr (ls.ne ne)
      have fixed : q=Q ∧ f=F := by
        cases e : B (l j) <;> simp only [e,update,ite_true,ite_false,Bool.false_eq_true] at x y
        · have eq : q=Q := by apply mul_right_cancel₀ d; linear_combination x-y
          subst Q
          refine ⟨rfl,?_⟩
          apply mul_right_cancel₀ (sub_pos.mpr rate.1.2).ne'
          linear_combination x
        · have eq : q= -Q := by apply mul_right_cancel₀ d; linear_combination x-y
          linarith only [eq,rate.1.1,rate.2.1]
      obtain ⟨rfl,rfl⟩ := fixed
      obtain ⟨u,v,uv,same⟩ := monochrome (fun i ↦ B (h i))
      have x := both (h u)
      have y := both (h v)
      change B (h u)=B (h v) at same; rw [high,same] at x; rw [high] at y
      have gg : g=G := by
        cases e : B (h v) <;> simp only [e,update,ite_true,ite_false,Bool.false_eq_true] at x y
        · have du : z (next (h u))=z (next (h v)) := by
            apply mul_left_cancel₀ rate.1.1.ne'
            linear_combination (y-x)/2
          exact (uv (hs du)).elim
        · linarith only [x]
      subst G; exact ⟨rfl,rfl,rfl,fun i ↦ (point i _).mp (r i)⟩
    · rintro ⟨rfl,rfl,rfl,H⟩ i; exact (point i _).mpr (H i)
  · intro T B
    have fit : (∀ i,z i=update q f g (B i) (z (next i))) ↔ ∀ i∈T,pivot i := by
      constructor
      · intro h i hi; apply (point i _).mp (h i); simp [B,hi]
      · intro h i; apply (point i _).mpr; by_cases e : i∈T
        · exact fun _ ↦ h i e
        · simp [B,e]
    let s := fun i ↦ if b i then (-1:ℤ) else 1
    have prod : (∏ i,if B i then (-1:ℤ) else 1)=(-1)^T.card*(∏ i,s i) := by
      have term i : (if B i then (-1:ℤ) else 1)=(if i∈T then -1 else 1)*s i := by
        by_cases h : i∈T <;> cases e : b i <;> simp [B,h,s,e]
      simp only [term,prod_mul_distrib]; simp
    have nz : (∏ i,s i)≠0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by dsimp [s]; split <;> decide
    have parity : (-1:ℤ)^T.card*(∏ i,s i)=(∏ i,s i) ↔ Even T.card := by
      calc _ ↔ (-1:ℤ)^T.card*(∏ i,s i)=1*(∏ i,s i) := by rw [one_mul]
           _ ↔ (-1:ℤ)^T.card=1 := mul_left_inj' nz
           _ ↔ Even T.card := neg_one_pow_eq_one_iff_even (by decide)
    rw [fit,prod]; exact and_congr_right fun _ ↦ parity


end MathlibExt.InformationTheory.GeometricSkipDisagreementWiring
