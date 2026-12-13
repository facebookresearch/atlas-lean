/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Two collision blocks leave only an exchange of their source masses.**
Draw one label from each of two independent positive laws on a finite set. Observe the raw named
coincidence masses and the normalized histogram of matches after applying a fixed
permutation to the label names. Suppose that permutation has two orbits. Within each
orbit the only possible change of the second law is a constant rescaling, and the
first law rescales inversely. The two unit-mass constraints leave exactly the original
coordinates or the rescalings exchanging the two laws' orbit totals.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), pp. 37–38, asks for the collision probability of a
cube density. The block-mass exchange for cross-source coincidences after relabeling is proved
here. -/
theorem two_block_collision_scale {I : Type*} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I)
    (U : Finset I) (a b : I) (ha : a ∈ U) (hb : b ∉ U) (closed : ∀ i, σ i ∈ U ↔ i ∈ U)
    (reach : ∀ i, ∃ n : ℕ, (σ : I → I)^[n] (if i ∈ U then a else b) = i)
    (p q P Q : I → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) (pP : ∀ i, 0 < P i)
    (pQ : ∀ i, 0 < Q i) (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (sP : ∑ i, P i = 1) (sQ : ∑ i, Q i = 1) :
    let mass := fun (w : I → ℝ) => ∑ i,if i∈U then w i else 0
    let A := mass p; let B := mass q
    let scale := fun u v : ℝ => fun i => if i∈U then u else v
    let W := fun (p q : I → ℝ) i => p i*q (σ i)
    let H := fun p q i => W p q i/(∑ k,W p q k)
    ((∀ i,p i*q i=P i*Q i) ∧ H p q=H P Q ↔ (p=P ∧ q=Q) ∨
      (∀ i,P i=scale (B/A) ((1-B)/(1-A)) i*p i) ∧
        ∀ i,Q i=scale (A/B) ((1-A)/(1-B)) i*q i) := by
  classical
  intro mass A B scale W H
  have sums (w : I → ℝ) u v : (∑ i,scale u v i*w i)=u*mass w+v*((∑ i,w i)-mass w) := by
    dsimp only [mass]; rw [mul_sub,mul_sum,mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl; intro i _; dsimp only [scale]; split_ifs <;> ring
  have interior w (pw : ∀ i,0<w i) (sw : ∑ i,w i=1) : 0<mass w ∧ 0<1-mass w := by
    constructor
    · dsimp only [mass]; apply sum_pos' (fun i _ => ?_) ⟨a,mem_univ _,by simpa [ha] using pw a⟩
      split_ifs; · exact (pw i).le
      · exact le_rfl
    · have z := sums w 0 1; rw [sw,zero_mul,one_mul,zero_add] at z; rw [←z]
      apply sum_pos' (fun i _ => ?_) ⟨b,mem_univ _,by simpa [scale,hb] using pw b⟩
      have := pw i; dsimp only [scale]; split_ifs <;> positivity
  obtain ⟨pa,pc⟩ := interior p pp sp; obtain ⟨qb,qd⟩ := interior q pq sq
  have nz w v (pw : ∀ i,0<w i) (pv : ∀ i,0<v i) : 0<(∑ k,W w v k) :=
    sum_pos (fun i _ => mul_pos (pw i) (pv (σ i))) ⟨a,mem_univ _⟩
  constructor
  · rintro ⟨raw,norm⟩; let r := fun i => Q i/q i
    have pr i : 0<r i := div_pos (pQ i) (pq i)
    let c := (∑ k,W P Q k)/(∑ k,W p q k)
    have rel i : r (σ i)=c*r i := by
      have v := (div_eq_div_iff (nz _ _ pp pq).ne' (nz _ _ pP pQ).ne').mp (congrFun norm i)
      have w : W P Q i=c*W p q i := by
        dsimp only [c]; field_simp [(nz _ _ pp pq).ne']; linear_combination -v
      dsimp only [W] at w; dsimp only [r]; field_simp [(pq i).ne',(pq (σ i)).ne']
      apply mul_left_cancel₀ (pP i).ne'; linear_combination q i*w+c*q (σ i)*raw i
    have one : c=1 := by
      have z := Equiv.sum_comp σ r; simp_rw [rel,←mul_sum] at z
      apply mul_right_cancel₀ (sum_pos (fun i _ => pr i) ⟨a,mem_univ _⟩).ne'; simpa using z
    have flat n i : r ((σ : I → I)^[n] i)=r i := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',rel,one,one_mul,ih]
    let u := r a; let v := r b
    have sc i : r i=scale u v i := by
      obtain ⟨n,hn⟩ := reach i; rw [←hn,flat,hn]; dsimp only [scale]; split_ifs <;> rfl
    have Qeq i : Q i=scale u v i*q i := by rw [←sc,div_mul_cancel₀ _ (pq i).ne']
    have Peq i : P i=scale (1/u) (1/v) i*p i := by
      have h : P i*r i=p i := calc
        P i*r i = (P i*Q i)/q i := by dsimp only [r]; ring
        _ = p i := (div_eq_iff (pq i).ne').mpr (raw i).symm
      rw [sc] at h; dsimp only [scale] at h ⊢; by_cases hi : i∈U
      · rw [ite_eq_left hi] at h ⊢; rw [(eq_div_iff (pr a).ne').mpr h]; ring
      · rw [ite_eq_right hi] at h ⊢; rw [(eq_div_iff (pr b).ne').mpr h]; ring
    have p1 := sP; simp_rw [Peq] at p1; rw [sums,sp] at p1
    have q1 := sQ; simp_rw [Qeq] at q1; rw [sums,sq] at q1
    change 1/u*A+1/v*(1-A)=1 at p1; change u*B+v*(1-B)=1 at q1
    have up : u≠0 := (pr a).ne'; have vp : v≠0 := (pr b).ne'
    field_simp [up,vp] at p1
    have branch : (u-1)*(B*u-A)=0 := by linear_combination (1-B)*p1+(u-A)*q1
    rcases mul_eq_zero.mp branch with first|second
    · have u1 := sub_eq_zero.mp first; rw [u1,one_mul] at q1
      have v1 : v=1 := by apply mul_right_cancel₀ qd.ne'; linarith only [q1]
      left; constructor <;> funext i
      · simp [Peq i,u1,v1,scale]
      · simp [Qeq i,u1,v1,scale]
    · have Uv : u=A/B := by apply (eq_div_iff qb.ne').mpr; linarith only [second]
      have Vv : v=(1-A)/(1-B) := by apply (eq_div_iff qd.ne').mpr; linarith only [q1,second]
      right; constructor <;> intro i
      · rw [Peq,Uv,Vv]; dsimp only [scale]; split_ifs <;> field_simp [pa.ne',qb.ne',pc.ne',qd.ne']
      · rw [Qeq,Uv,Vv]
  · rintro (⟨rfl,rfl⟩|⟨a,b⟩); · exact ⟨fun _ => rfl,rfl⟩
    have cancel (a b x y : ℝ) (pa : 0<a) (pb : 0<b) : (b/a*x)*(a/b*y)=x*y := by
      field_simp [pa.ne',pb.ne']
    have same i j (h : i∈U ↔ j∈U) : P i*Q j=p i*q j := by
      rw [a,b]; dsimp only [scale]; by_cases hi : i∈U
      · rw [ite_eq_left hi,ite_eq_left (h.mp hi)]; exact cancel _ _ _ _ pa qb
      · rw [ite_eq_right hi,ite_eq_right (fun hj => hi (h.mpr hj))]; exact cancel _ _ _ _ pc qd
    refine ⟨fun i => (same i i Iff.rfl).symm,?_⟩
    have w i : W P Q i=W p q i := same i _ (closed i).symm
    exact funext fun i => by dsimp only [H]; simp_rw [w]

end MathlibExt.Probability
