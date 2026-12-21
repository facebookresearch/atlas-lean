/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# What adjacent shuffle audits can hide at a duplicated record

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7,
Nos. 1–3 (2011), 1–336, §2.5, Problem 2.2, p. 41. Vadhan asks about uniform finite choices in the
randomized computation model. The local audits of an adjacent uniform swap and the duplicate-order
stability problem are separate.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AdjacentShuffleTwinBiasRadius
open Equiv

private def sep (i j : ℕ) : ℤ := if i<j then 2*((j:ℤ)-i)-1 else 2*((j:ℤ)-i)+1

private theorem neighbor {n : ℕ} (x y i j : Fin n) (next : y.val = x.val + 1) (ne : i ≠ j) :
    |sep i.val j.val-sep ((swap x y) i).val ((swap x y) j).val|≤2 := by
  have val : i.val≠j.val := fun e ↦ ne (Fin.ext e)
  dsimp only [sep]; simp only [swap_apply_def]; rw [abs_le]
  split_ifs <;> simp_all only [Fin.ext_iff] <;> omega

/-- **The sharp score allowed by adjacent-swap audits grows with the distance between twins.**
A permutation places $n$ named labels into $n$ slots, with two distinct names physically
indistinguishable. A real score must therefore be unchanged on exchanging those names.
Assume its mean over the two orders of any adjacent slots has absolute value at most
one. At every layout the absolute score is at most $2d-1$, where $d$ is the distance
between the twin slots. One score defined on *all* layouts attains this bound in
absolute value everywhere. There is no uniform bound imposed on the individual scores.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §2.5, Problem 2.2, p. 41. Vadhan asks about uniform finite
choices in a randomized computation. These are local fair choices of order in a layout with a
duplicate label. -/
theorem sharp {n : ℕ} (a b : Fin n) (ne : a ≠ b) :
    let valid := fun (S : Perm (Fin n) → ℝ) ↦ (∀ p,S (p*swap a b)=S p) ∧
      ∀ p (x y : Fin n),y.val=x.val+1 → |(S p+S (swap x y*p))/2|≤1
    let radius := fun p : Perm (Fin n) ↦ 2 * |((p b).val:ℝ)-(p a).val| - 1
    (∀ S,valid S → ∀ p,|S p|≤radius p) ∧
      ∃ S,valid S ∧ ∀ p,|S p|=radius p := by
  intro valid radius
  have diff (p : Perm (Fin n)) : (p a).val≠(p b).val := fun e ↦ ne (p.injective (Fin.ext e))
  constructor
  · intro S ok; have step p (x y : Fin n) (nxt : y.val=x.val+1) : |S p+S (swap x y*p)|≤2 := by
      have h := ok.2 p x y nxt; rw [abs_div] at h; norm_num at h; linarith
    have forward (d : ℕ) : ∀ p : Perm (Fin n),(p b).val=(p a).val+d+1 → |S p|≤2*(d:ℝ)+1 := by
      induction d with
      | zero =>
        intro p e; have same := ok.1 p; rw [mul_swap_eq_swap_mul] at same
        have h := step p (p a) (p b) (by omega)
        rw [same,←two_mul,abs_mul] at h
        norm_num at h ⊢
        linarith
      | succ d ih =>
        intro p e
        let x := p a
        have nx : x.val+1<n := by dsimp only [x]; have bn := (p b).isLt; omega
        let y : Fin n := ⟨x.val+1,nx⟩
        let q := swap x y*p; have A : q a=y := swap_apply_left ..
        have B : q b=p b := swap_apply_of_ne_of_ne (p.injective.ne (Ne.symm ne))
          (fun h ↦ by have z := congrArg Fin.val h; change (p b).val=(p a).val+1 at z; omega)
        have f := ih q (by rw [A,B]; dsimp [x,y]; omega); have g := step p x y rfl
        have tri := abs_sub (S p+S q) (S q); rw [add_sub_cancel_right] at tri
        push_cast; change |S p+S q|≤2 at g; linarith only [tri,f,g]
    have order (p : Perm (Fin n)) (lt : (p a).val<(p b).val) : |S p|≤radius p := by
      let d := (p b).val-(p a).val-1
      have e : (p b).val=(p a).val+d+1 := by dsimp [d]; omega
      have h := forward d p e; have ce : ((p b).val:ℝ)=(p a).val+d+1 := by exact_mod_cast e
      have sorted : (0:ℝ)≤(p b).val-(p a).val := by
        exact sub_nonneg.mpr (by exact_mod_cast lt.le)
      dsimp only [radius]; rw [abs_of_nonneg sorted]; linarith only [h,ce]
    intro p; rcases lt_or_gt_of_ne (diff p) with lt|gt
    · exact order p lt
    · let q := p*swap a b
      have A : q a=p b := by simp [q,Perm.mul_apply]
      have B : q b=p a := by simp [q,Perm.mul_apply]
      have h := order q (by rw [A,B]; exact gt)
      dsimp only [radius] at h ⊢; rw [A,B,abs_sub_comm] at h
      exact (show S q=S p from ok.1 p) ▸ h
  · let sgn := fun p : Perm (Fin n) ↦ (((Perm.sign p : ℤˣ) : ℤ):ℝ)
    have one p : |sgn p|=1 := by
      rcases Int.units_eq_one_or (Perm.sign p) with h|h <;> simp [sgn,h]
    have flipL p (x y : Fin n) (h : x≠y) : sgn (swap x y*p)= -sgn p := by
      simp [sgn,Perm.sign_mul,Perm.sign_swap h]
    have flipR p : sgn (p*swap a b)= -sgn p := by simp [sgn,Perm.sign_mul,Perm.sign_swap ne]
    let S := fun p : Perm (Fin n) ↦ sgn p*(sep (p a).val (p b).val:ℝ)
    refine ⟨S,⟨?_,?_⟩,?_⟩
    · intro p; have opp : sep (p b).val (p a).val= -sep (p a).val (p b).val := by
        dsimp [sep]; have h := diff p; split_ifs <;> omega
      dsimp only [S]
      rw [flipR]
      simp only [Perm.mul_apply,swap_apply_left,swap_apply_right,opp,Int.cast_neg]
      ring
    · intro p x y nxt; have nxy : x≠y := by intro h; subst y; omega
      have g := neighbor x y (p a) (p b) nxt (p.injective.ne ne)
      dsimp only [S]; rw [flipL p x y nxy]; simp only [Perm.mul_apply]
      rw [show ∀ r v t : ℝ,r*v+ -r*t=r*(v-t) by intros; ring,abs_div,abs_mul,one,one_mul]
      rw [abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
      simpa using (show |(sep (p a).val (p b).val:ℝ)-sep ((swap x y) (p a)).val ((swap x y) (p
          b)).val|≤2 by exact_mod_cast g)
    · intro p; dsimp only [S,radius]; rw [abs_mul,one,one_mul]; dsimp only [sep]
      have z := diff p; split_ifs with lt
      · have h : (↑(p a).val:ℝ)+1≤(p b).val := by exact_mod_cast lt
        push_cast; rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      · have h : (↑(p b).val:ℝ)+1≤(p a).val := by exact_mod_cast (show (p b).val<(p a).val by omega)
        push_cast; rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; ring

end MathlibExt.Combinatorics.AdjacentShuffleTwinBiasRadius
