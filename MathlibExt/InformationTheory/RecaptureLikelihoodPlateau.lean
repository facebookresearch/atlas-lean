/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace InformationTheory

private theorem rise (u v : ℕ) :
    (((u+v+1).choose u:ℕ):ℝ)*(v+1:ℝ)=((u+v).choose u:ℝ)*(u+v+1:ℝ) := by
  have h := (Nat.choose_mul_succ_eq (u+v) u).symm
  rw [show u+v+1-u=v+1 by omega] at h; exact_mod_cast h

/-- **Likelihood plateaus in two-list population estimation.**
Two fixed-size lists, sampled independently and uniformly without replacement from the same
population, share $c$ objects. The
lists have $x$ and $y$ exclusive objects, respectively. For a candidate unseen count $k$,
the population size is $x+y+c+k$. When $c>0$, its hypergeometric likelihood is maximal
exactly when $ck\le xy\le c(k+1)$. Thus an integer breakpoint can give two adjacent
maximizers, subject to $k\ge0$. With zero overlap and two nonempty lists the likelihood
strictly increases and there is no finite maximizing population size.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.51, p. 186 (sampling without replacement).
Proved here: the exact likelihood maximizers and the zero-overlap failure of attainment.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem recapture_likelihood_plateau (x y c : ℕ) :
    let L := fun k : ℕ => ((x+c).choose c:ℝ)*((y+k).choose y:ℝ)/
      ((x+y+c+k).choose (y+c):ℝ)
    (∀ k,L k≤L (k+1) ↔ c*(k+1)≤x*y) ∧
      (∀ k,(∀ j,L j≤L k) ↔ c*k≤x*y ∧ x*y≤c*(k+1)) ∧
      (c=0 → 0<x → 0<y → StrictMono L ∧ ¬∃ k,∀ j,L j≤L k) := by
  intro L
  have pos (u v : ℕ) : 0<((u+v).choose u:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have first : 0<((x+c).choose c:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have den k : 0<((x+y+c+k).choose (y+c):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have ratio k : L (k+1)*((k:ℝ)+1)*(x+y+c+k+1:ℝ)=L k*(y+k+1:ℝ)*(x+k+1:ℝ) := by
    have h := rise y k; have d := rise (y+c) (x+k)
    rw [show y+c+(x+k)=x+y+c+k by omega] at d
    dsimp only [L]; rw [←Nat.add_assoc y k,←Nat.add_assoc (x+y+c) k]
    have nz := (den k).ne'; have nz' := (den (k+1)).ne'
    rw [←Nat.add_assoc (x+y+c) k] at nz'
    field_simp [nz,nz']; push_cast at h d ⊢; linear_combination
      ((x+y+c+k).choose (y+c):ℝ)*(x+y+c+k+1:ℝ)*h -
      ((y+k).choose y:ℝ)*(y+k+1:ℝ)*d
  have lp k : 0<L k := div_pos (mul_pos first (pos y k)) (den k)
  have diff k : (L (k+1)-L k)*(((k:ℝ)+1)*(x+y+c+k+1:ℝ))=L k*((x:ℝ)*y-c*(k+1)) := by
    linear_combination ratio k
  have step k : (L k≤L (k+1) ↔ c*(k+1)≤x*y) ∧ (L (k+1)≤L k ↔ x*y≤c*(k+1)) := by
    have dp : 0<((k:ℝ)+1)*(x+y+c+k+1:ℝ) := by positivity
    constructor
    · rw [←sub_nonneg,←mul_nonneg_iff_of_pos_right dp,diff,
        mul_nonneg_iff_of_pos_left (lp k),sub_nonneg]
      exact_mod_cast Iff.rfl
    · have neg : (L k<L (k+1) ↔ c*(k+1)<x*y) := by
        rw [←sub_pos,←mul_pos_iff_of_pos_right dp,diff,mul_pos_iff_of_pos_left (lp k),sub_pos]
        exact_mod_cast Iff.rfl
      exact not_lt.symm.trans (neg.not.trans not_lt)
  refine ⟨fun k => (step k).1,?_,?_⟩
  · intro k; constructor
    · intro best; refine ⟨?_,(step k).2.mp (best (k+1))⟩
      cases k with
      | zero => simp
      | succ k => exact (step k).1.mp (best k)
    · rintro ⟨lo,hi⟩ j; rcases le_total j k with le|le
      · have up (k : ℕ) (jk : j≤k) (top : c*k≤x*y) : L j≤L k := by
          induction k,jk using Nat.le_induction with
          | base => exact le_rfl
          | succ k _ ih =>
            have prev := ih ((Nat.mul_le_mul_left c (Nat.le_succ k)).trans top)
            exact prev.trans ((step k).1.mpr top)
        exact up k le lo
      · induction j,le using Nat.le_induction with
        | base => exact le_rfl
        | succ j kj ih =>
          exact ((step j).2.mpr (hi.trans (Nat.mul_le_mul_left c (by omega)))).trans ih
  · rintro rfl xp yp; have sm : StrictMono L := strictMono_nat_of_lt_succ fun k =>
      lt_of_not_ge (fun h => by
        have impossible := (step k).2.mp h; rw [Nat.zero_mul] at impossible
        exact (Nat.not_le_of_gt (Nat.mul_pos xp yp)) impossible)
    exact ⟨sm,fun ⟨k,h⟩ => (sm (Nat.lt_succ_self k)).not_ge (h (k+1))⟩

end InformationTheory
