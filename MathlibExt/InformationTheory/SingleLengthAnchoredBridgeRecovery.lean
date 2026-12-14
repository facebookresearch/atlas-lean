/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Order
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Mass of a prescribed sequence of next states.** Multiply the transition probabilities
along the sequence, starting at the given state. The empty sequence has mass one.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.32, p. 181, for a finite Markov chain. -/
@[expose] public def bridgeMass {I : Type*} (P : I → I → ℝ) (i : I) : List I → ℝ
  | [] => 1
  | j::l => P i j*bridgeMass P j l

private def terminal {I : Type*} (x : I) : List I → I
  | [] => x
  | y::l => terminal y l

private theorem terminate {I : Type*} (x : I) (l : List I) : terminal x l = l.getLastD x := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => cases l with
                      | nil => rfl
                      | cons z t => rw [terminal,ih]; rfl

private theorem appendPath {I : Type*} (P : I → I → ℝ) (x : I) (l m : List I) :
    bridgeMass P x (l++m)=bridgeMass P x l*bridgeMass P (terminal x l) m ∧
      terminal x (l++m)=terminal (terminal x l) m := by
  induction l generalizing x with
  | nil => simp [bridgeMass,terminal]
  | cons y l ih =>
    simp only [List.cons_append,bridgeMass,terminal,(ih y).1,(ih y).2,mul_assoc,and_self]

/-- **One duration of returns to a single anchor identifies a sparse finite transition kernel.**
Two finite stochastic kernels share a positive holding loop at the anchor. For each state fix
one path from the anchor and one back, both with positive mass under both candidates. Let $L$
cover the lengths of all these round trips and every trip formed by an outward path, an edge
positive in either candidate, and the return path from its destination. Among paths of length
exactly $L$ that return to the anchor, the two path-mass tables agree up to a common positive
factor exactly when the kernels are equal. Neither the anchor return probability nor any
other starting-state bridge law is measured. There is no reversibility or complete-support
assumption. The observed return reports the entire sequence, not just its endpoint.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.32, p. 181, for finite Markov transitions. Proved here: reconstruction
from one conditioned anchor-return table under the stated route-length budget.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem single_length_anchored_bridge_recovery {I : Type*} [Fintype I] (o : I)
    (P Q : I → I → ℝ) (pn : ∀ i j, 0 ≤ P i j) (qn : ∀ i j, 0 ≤ Q i j)
    (ps : ∀ i, ∑ j, P i j = 1) (qs : ∀ i, ∑ j, Q i j = 1) (op : 0 < P o o) (oq : 0 < Q o o)
    (f g : I → List I) (ends : ∀ i, (f i).getLastD o = i ∧ (g i).getLastD i = o)
    (routes : ∀ i, 0 < bridgeMass P o (f i) ∧ 0 < bridgeMass Q o (f i) ∧
      0 < bridgeMass P i (g i) ∧ 0 < bridgeMass Q i (g i)) (L : ℕ)
    (short : ∀ i, (f i).length + (g i).length ≤ L)
    (edge : ∀ i j, 0 < P i j ∨ 0 < Q i j → (f i).length + 1 + (g j).length ≤ L) :
    (∃ c>0,∀ l : List I,l.length=L → l.getLastD o=o →
      bridgeMass Q o l=c*bridgeMass P o l) ↔ P=Q := by
  classical
  constructor
  · rintro ⟨c,_,read⟩; let r := Q o o/P o o; have rp : 0 < r := div_pos oq op
    have rescale : Q o o=r*P o o := (div_mul_cancel₀ _ op.ne').symm
    have loops (T : I → I → ℝ) (n : ℕ) :
        bridgeMass T o (List.replicate n o)=(T o o)^n ∧ terminal o (List.replicate n o)=o := by
      induction n with
      | zero => simp [bridgeMass,terminal]
      | succ i ih => rw [List.replicate_succ]
                     simp [bridgeMass,terminal,ih.1,ih.2,pow_succ,mul_comm]
    have cc : c=r^L := by
      have h := read (List.replicate L o) (by simp) ((terminate ..).symm.trans (loops P L).2)
      rw [(loops P L).1,(loops Q L).1,rescale,mul_pow] at h
      exact (mul_right_cancel₀ (pow_pos op L).ne' h).symm
    have padded (l : List I) (ll : l.length≤L) (t : terminal o l=o) :
        bridgeMass Q o l=r^l.length*bridgeMass P o l := by
      let k := L-l.length; have sum : k+l.length=L := Nat.sub_add_cancel ll
      have h := read ((List.replicate k o)++l) (by simpa using sum) (by
        rw [← terminate,(appendPath P ..).2,(loops P k).2,t])
      rw [(appendPath P ..).1,(appendPath Q ..).1,(loops P k).1,(loops Q k).1,(loops P k).2,
        cc,rescale,mul_pow,← sum,pow_add] at h
      apply mul_left_cancel₀ (mul_pos (pow_pos rp k) (pow_pos op k)).ne'; linear_combination h
    let A := fun i => bridgeMass P o (f i); let B := fun i => bridgeMass Q o (f i)
    let X := fun i => bridgeMass P i (g i); let Y := fun i => bridgeMass Q i (g i)
    let U := fun i => r^(f i).length; let V := fun i => r^(g i).length
    have ef (i) := (terminate o (f i)).trans (ends i).1
    have eg (i) := (terminate i (g i)).trans (ends i).2
    have cycle (i) : B i*Y i=U i*V i*(A i*X i) := by
      have h := padded (f i++g i) (by simpa using short i) (by rw [(appendPath P ..).2,ef,eg])
      simpa only [List.length_append,pow_add,(appendPath P ..).1,(appendPath Q ..).1,ef] using h
    let v := fun i => B i/(U i*A i)
    have pv (i) : 0 < v i := div_pos (routes i).2.1 (mul_pos (pow_pos rp _) (routes i).1)
    have eq (i j) : Q i j*v i=r*(P i j*v j) := by
      by_cases live : 0 < P i j ∨ 0 < Q i j
      · have h := padded (f i++j::g j) (by
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using edge i j live)
          (by rw [(appendPath P ..).2,ef,terminal,eg])
        simp only [(appendPath Q ..).1,(appendPath P ..).1,ef,bridgeMass,List.length_append,
          List.length_cons,pow_add,pow_one] at h
        change B i*(Q i j*Y j)=U i*(V j*r)*(A i*(P i j*X j)) at h
        dsimp only [v]
        field_simp [show U i≠0 from (pow_pos rp _).ne',show U j≠0 from (pow_pos rp _).ne',
          show A i≠0 from (routes i).1.ne',show A j≠0 from (routes j).1.ne']
        apply mul_left_cancel₀ (mul_pos (pow_pos rp (g j).length) (routes j).2.2.1).ne'
        change V j*X j*_=V j*X j*_
        linear_combination B j*h-B i*Q i j*(cycle j)
      · push Not at live; rw [le_antisymm live.1 (pn i j),le_antisymm live.2 (qn i j)]; ring
    have harmonic (i) : v i=r*∑ j,P i j*v j := by
      have e := Finset.sum_congr (rfl : (Finset.univ : Finset I)=Finset.univ) (fun j _ => eq i j)
      simpa only [← Finset.sum_mul,← Finset.mul_sum,qs,one_mul] using e
    obtain ⟨h,_,high⟩ := Finset.exists_max_image Finset.univ v (Finset.univ_nonempty_iff.mpr ⟨o⟩)
    obtain ⟨l,_,low⟩ := Finset.exists_min_image Finset.univ v (Finset.univ_nonempty_iff.mpr ⟨o⟩)
    have avg (i) : v l≤∑ j,P i j*v j ∧ (∑ j,P i j*v j)≤v h := by
      constructor
      · calc v l = ∑ j,P i j*v l := by rw [← Finset.sum_mul,ps,one_mul]
             _ ≤ _ := Finset.sum_le_sum fun j _ =>
               mul_le_mul_of_nonneg_left (low j (by simp)) (pn i j)
      · calc _ ≤ ∑ j,P i j*v h := Finset.sum_le_sum fun j _ =>
               mul_le_mul_of_nonneg_left (high j (by simp)) (pn i j)
             _ = _ := by rw [← Finset.sum_mul,ps,one_mul]
    have unit : r=1 := by
      have e := mul_le_mul_of_nonneg_left (avg l).1 rp.le; rw [← harmonic] at e
      have f := mul_le_mul_of_nonneg_left (avg h).2 rp.le; rw [← harmonic] at f
      exact le_antisymm ((mul_le_mul_iff_left₀ (pv l)).mp (by simpa using e : r*v l≤1*v l))
        ((mul_le_mul_iff_left₀ (pv h)).mp (by simpa using f : 1*v h≤r*v h))
    have propagate (i j : I) (hi : v i=v h) (live : 0 < P i j) : v j=v h := by
      have zero : ∑ k,P i k*(v h-v k)=0 := by
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ps,one_mul];
        linarith only [harmonic i,unit,hi,show r*(∑ j,P i j*v j)=∑ j,P i j*v j by rw [unit,one_mul]]
      have e := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (pn i k)
        (sub_nonneg.mpr (high k (by simp))))).mp zero j (by simp)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left live.ne')).symm
    have posPath (i : I) (w : List I) : 0≤bridgeMass P i w := by
      induction w generalizing i with
      | nil => simp [bridgeMass]
      | cons j l ih => exact mul_nonneg (pn i j) (ih j)
    have along (w : List I) (i) (hi : v i=v h) (pos : 0 < bridgeMass P i w) :
        v (terminal i w)=v h := by
      induction w generalizing i with
      | nil => exact hi
      | cons j w ih =>
        have both := (mul_pos_iff.mp pos).resolve_right (fun e => (pn i j).not_gt e.1)
        exact ih j (propagate i j hi both.1) both.2
    have atO := along (g h) h rfl (routes h).2.2.1; rw [eg] at atO
    have const (i) : v i=v h := by
      have m := along (f i) o atO (routes i).1; rwa [ef] at m
    funext i j; have e := eq i j; rw [unit,one_mul,const i,const j] at e
    exact (mul_right_cancel₀ (pv h).ne' e).symm
  · rintro rfl; exact ⟨1,by norm_num,fun l _ _ => by rw [one_mul]⟩

end InformationTheory
