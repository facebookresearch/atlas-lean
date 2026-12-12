/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Best strict final-record probability on a finite ordered alphabet.**
Make $n+2$ independent observations with the same law on ordered labels. Starting
with one label, adjoin a new greatest label of mass $1-q_j$ and scale the old law
by $q_j\in[0,1]$ at step $j$. A strict record means the last label is larger than
all $n+1$ preceding labels. With one label its probability is zero. Adjoining the
next one changes the probability $z$ to $q_j^{n+1}(1-q_j+q_jz)$. Among all such
laws the optimum is unique in these split coordinates. From an optimum $B$ use
$q_j=(n+1)/((n+2)(1-B))$; the new optimum is $q_j^{n+1}/(n+2)$, strictly below
$1/(n+2)$ for every finite number of labels.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up iid coordinates on a finite alphabet.
The optimal law on ordered labels for a strict final record is proved here. -/
theorem finite_alphabet_record_design (n : ℕ) :
    let k := (n:ℝ)+1
    let F := fun t z : ℝ => t^(n+1)*(1-t+t*z)
    let c := fun z : ℝ => k/((k+1)*(1-z))
    let B : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (0:ℝ) (fun _ z => (c z)^(n+1)/(k+1))
    let W := fun q : ℕ → ℝ => Nat.rec (motive := fun _ => ℝ) (0:ℝ) (fun j z => F (q j) z)
    (∀ j,0≤B j ∧ B j<1/(k+1) ∧ c (B j)∈Ioo (0:ℝ) 1) ∧ ∀ m (q : ℕ → ℝ),
      (∀ j<m,q j∈Icc (0:ℝ) 1) → W q m≤B m ∧ (W q m=B m ↔ ∀ j<m,q j=c (B j)) := by
  intro k F c B W
  have pk : 0<k := by dsimp only [k]; positivity
  have pk1 : 0<k+1 := by positivity
  have split z (lo : 0≤z) (hi : z<1/(k+1)) : c z∈Ioo (0:ℝ) 1 := by
    have a := (lt_div_iff₀ pk1).mp hi
    have one : z<1 := by nlinarith only [a,mul_nonneg lo pk.le]
    have den := mul_pos pk1 (sub_pos.mpr one)
    exact ⟨div_pos pk den,(div_lt_one den).mpr (by linarith only [a])⟩
  have ok j : 0≤B j ∧ B j<1/(k+1) := by
    induction j with
    | zero => exact ⟨le_rfl,one_div_pos.mpr pk1⟩
    | succ j ih =>
      have h := split _ ih.1 ih.2
      exact ⟨(div_pos (pow_pos h.1 _) pk1).le,
        (div_lt_div_iff_of_pos_right pk1).mpr (pow_lt_one₀ h.1.le h.2 (by omega))⟩
  have peak j t (ht : t∈Icc (0:ℝ) 1) : F t (B j)≤B (j+1) ∧
      (F t (B j)=B (j+1) ↔ t=c (B j)) := by
    let z := B j; let u := c z; have h := split z (ok j).1 (ok j).2
    have one : z<1 := by
      have e := (lt_div_iff₀ pk1).mp (ok j).2
      nlinarith only [e,mul_nonneg (ok j).1 pk.le]
    have den := mul_pos pk1 (sub_pos.mpr one)
    have uc : u*((k+1)*(1-z))=k := div_mul_cancel₀ _ den.ne'
    have val : F u z=B (j+1) := by
      change u^(n+1)*(1-u+u*z)=u^(n+1)/(k+1); apply (eq_div_iff pk1.ne').mpr
      have e : (1-u+u*z)*(k+1)=1 := by linarith only [uc]
      rw [mul_assoc,e,mul_one]
    have der x : HasDerivAt (fun s => F s z) (x^n*(k-x*((k+1)*(1-z)))) x := by
      have lo := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
      have m := lo.add ((hasDerivAt_id x).mul_const z)
      convert ((hasDerivAt_id x).pow (n+1)).mul m using 1 <;>
        first | rfl | (simp [k,pow_succ]; ring)
    have inc : StrictMonoOn (fun t => F t z) (Icc 0 u) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..)
        (fun x _ => (der x).continuousAt.continuousWithinAt)
      intro x hx; rw [interior_Icc] at hx; rw [(der x).deriv]; apply mul_pos (pow_pos hx.1 _)
      linarith only [uc,mul_lt_mul_of_pos_right hx.2 den]
    have dec : StrictAntiOn (fun t => F t z) (Ici u) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici ..)
        (fun x _ => (der x).continuousAt.continuousWithinAt)
      intro x hx; rw [interior_Ici] at hx; rw [(der x).deriv]
      apply mul_neg_of_pos_of_neg (pow_pos (h.1.trans hx) _)
      linarith only [uc,mul_lt_mul_of_pos_right hx den]
    rcases lt_trichotomy t u with lt|eq|gt
    · have l := (inc ⟨ht.1,lt.le⟩ ⟨h.1.le,le_rfl⟩ lt).trans_eq val
      exact ⟨l.le,iff_of_false l.ne lt.ne⟩
    · subst t; exact ⟨val.le,iff_of_true val rfl⟩
    · have l := (dec le_rfl gt.le gt).trans_eq val; exact ⟨l.le,iff_of_false l.ne gt.ne'⟩
  refine ⟨fun j => ⟨(ok j).1,(ok j).2,split _ (ok j).1 (ok j).2⟩,?_⟩
  intro m q; induction m with
  | zero => simp [B,W]
  | succ m ih =>
    intro valid; have hm := valid m (by omega)
    obtain ⟨prior,eq⟩ := ih (fun j hj => valid j (by omega))
    have mono : F (q m) (W q m)≤F (q m) (B m) := by
      dsimp only [F]; apply mul_le_mul_of_nonneg_left _ (pow_nonneg hm.1 _)
      exact add_le_add_right (mul_le_mul_of_nonneg_left prior hm.1) _
    obtain ⟨bound,atPeak⟩ := peak m (q m) hm
    refine ⟨mono.trans bound,⟨?_,?_⟩⟩
    · intro tie; change F (q m) (W q m)=B (m+1) at tie
      have step := atPeak.mp (le_antisymm bound (tie ▸ mono))
      have pos := (split _ (ok m).1 (ok m).2).1; rw [←step] at pos
      have same := le_antisymm mono (bound.trans tie.ge); dsimp only [F] at same
      have e := mul_left_cancel₀ (pow_pos pos (n+1)).ne' same
      have prev := mul_left_cancel₀ pos.ne' (add_left_cancel e)
      intro j hj; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact eq.mp prev j lt
      · exact step
    · intro all; change F (q m) (W q m)=_; rw [eq.mpr (fun j hj => all j (by omega))]
      exact atPeak.mpr (all m (by omega))

end MathlibExt.Probability
