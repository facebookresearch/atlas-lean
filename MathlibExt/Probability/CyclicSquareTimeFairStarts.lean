/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# Second-moment fairness in a cyclic scan

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan studies locating a key. Here the order is circular and the randomization
chooses only its starting position.
-/

@[expose] public section
namespace MathlibExt.Probability.CyclicSquareTimeFairStarts
open Finset

/-- **First and second completion moments for a proposed start law.**
Tour lengths are in units of one full lap. The table $T_{si}$ is elapsed
processing time through completion of target $i$ when the scan starts at
$s$; $p_s$ is the probability of that start. The formula also accepts signed
weights for the balance identities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan considers answering queries at stored addresses. Here a circular sequential
directory uses a random starting key and bills elapsed processing time. -/
noncomputable def moments {I : Type*} [Fintype I] (p : I → ℝ) (T : I → I → ℝ) (i : I) :=
  (∑ s,p s*T s i,∑ s,p s*(T s i)^2)

private theorem constant {I : Type*} (f : I → I) (o : I) (orbit : ∀ i, ∃ k : ℕ, f^[k] o = i)
    (v : I → ℝ) (same : ∀ i, v (f i) = v i) (i : I) : v i = v o := by
  obtain ⟨n,rfl⟩ := orbit i; induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',same,ih]

/-- **Exactly one circular start law equalizes the second completion moments.**
On a finite nonempty roster a successor permutation traverses one cycle.
All key durations are positive with sum one. Use the completion table of
this tour: a start immediately after a target takes a full lap to finish
that target; moving from it to its successor adds the successor duration
and subtracts one lap exactly when starting at that successor. There is a
strictly positive normalized start law equalizing squared times, unique even
among signed normalized solutions. Its mean times satisfy the displayed
one-step affine recursion. Those means are also constant exactly for equal
durations at all keys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan motivates directory lookup. Rather than minimizing a mean search time, this
calculation asks for equal second moments at every target under rotations of one order. -/
theorem fair {I : Type*} [Fintype I] [DecidableEq I] (f : Equiv.Perm I) (o : I)
    (orbit : ∀ i, ∃ k : ℕ, f^[k] o = i) (c : I → ℝ) (pos : ∀ i, 0 < c i) (unit : (∑ i, c i) = 1)
    (T : I → I → ℝ) (last : ∀ i, T (f i) i = 1)
    (tour : ∀ s i, T s (f i) = T s i + c (f i) - (if s = f i then 1 else 0)) :
    let mean := fun p i ↦ (moments p T i).1; let sq := fun p i ↦ (moments p T i).2
    let fair := fun p ↦ (∑ i,p i)=1 ∧ ∀ i,sq p i=sq p o
    ∃ p : I → ℝ,(∀ i,0<p i) ∧ fair p ∧ (∀ q,fair q → q=p) ∧
      (∀ i,mean p (f i)*(1+2*c (f i))=mean p i+c (f i)*(1+c (f i))) ∧
      ((∀ i,mean p i=mean p o) ↔ ∀ i,c i=c o) := by
  classical
  intro mean sq fair; let _ : Nonempty I := ⟨o⟩
  have den j : 0<1+2*c j := by linarith only [pos j]
  let a := fun j ↦ 1/(1+2*c j)
  let F := fun (m : I → ℝ) (j : I) ↦ a j*(m (f.symm j)+c j*(1+c j))
  obtain ⟨r,_,largest⟩ := exists_max_image univ a univ_nonempty
  have pa j : 0<a j := one_div_pos.mpr (den j)
  let K : NNReal := ⟨a r,(pa r).le⟩
  have contraction : ContractingWith K F := by
    refine ⟨(show a r<1 by apply (div_lt_one (den r)).mpr; linarith only [pos r]),?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)).mpr
    intro j
    change dist (a j*(x (f.symm j)+c j*(1+c j))) (a j*(y (f.symm j)+c j*(1+c j)))≤a r*dist x y
    rw [Real.dist_eq,←mul_sub,add_sub_add_right_eq_sub,abs_mul,abs_of_pos (pa j)]
    exact mul_le_mul (largest j (mem_univ _)) (dist_le_pi_dist x y (f.symm j)) (abs_nonneg _)
        (pa r).le
  let m := contraction.fixedPoint F
  have recurrence (i : I) : m (f i)*(1+2*c (f i))=m i+c (f i)*(1+c (f i)) := by
    have e := congrFun contraction.fixedPoint_isFixedPt (f i); change a _*(m _+_)=m _ at e
    rw [←e]; simp only [a,f.symm_apply_apply]; field_simp [(den (f i)).ne']
  have fixed (z : I → ℝ) (h : ∀ i,z (f i)*(1+2*c (f i))=z i+c (f i)*(1+c (f i))) : z=m := by
    apply contraction.fixedPoint_unique
    funext j
    have e := h (f.symm j)
    rw [f.apply_symm_apply] at e
    dsimp [F,a]; field_simp [(den j).ne']; linear_combination -e
  obtain ⟨l,_,least⟩ := exists_min_image univ m univ_nonempty
  have pm i : 0<m i := by
    have e := recurrence (f.symm l)
    rw [f.apply_symm_apply] at e
    have v := least (f.symm l) (mem_univ _)
    have q : 0<m l := by
      by_contra! h
      nlinarith only [v,e,mul_nonpos_of_nonpos_of_nonneg h (pos l).le,pos l,sq_nonneg (c l)]
    exact q.trans_le (least i (mem_univ _))
  let p := fun j ↦ m (f.symm j)+c j-m j
  have weight i : (1+2*c (f i))*p (f i)=2*c (f i)*m i+(c (f i))^2 := by
    dsimp [p]
    rw [f.symm_apply_apply]
    linear_combination -recurrence i
  have pp j : 0<p j := by
    have e := weight (f.symm j); rw [f.apply_symm_apply] at e
    apply pos_of_mul_pos_right (a:=1+2*c j) _ (den j).le
    rw [e]
    have cpos := pos j
    have mpos := pm (f.symm j)
    positivity
  have norm : (∑ j,p j)=1 := by
    simp only [p,sum_sub_distrib,sum_add_distrib,f.symm.sum_comp,unit]
    ring
  have law (q : I → ℝ) (hq : (∑ j,q j)=1) (i : I) :
      mean q (f i)-mean q i=c (f i)-q (f i) ∧
      sq q (f i)-sq q i=2*c (f i)*mean q i+(c (f i))^2-(1+2*c (f i))*q (f i) := by
    have first s : q s*T s (f i)-q s*T s i=c (f i)*q s-(if s=f i then q (f i) else 0) := by
      rw [tour]; by_cases e : s=f i <;> simp [e] <;> ring
    have second s : q s*(T s (f i))^2-q s*(T s i)^2=2*c (f i)*(q s*T s i)+(c (f i))^2*q s-(if
        s=f i then (1+2*c (f i))*q (f i) else 0) := by
      rw [tour]; by_cases e : s=f i <;> simp [e,last] <;> ring
    constructor
    · dsimp [mean,moments]; rw [←sum_sub_distrib]
      simp only [first,sum_sub_distrib,←mul_sum,hq,mul_one,sum_ite_eq',mem_univ,ite_true]
    · dsimp [sq,mean,moments]; rw [←sum_sub_distrib]
      simp only [second,sum_sub_distrib,sum_add_distrib,←mul_sum,hq,mul_one,
        sum_ite_eq',mem_univ,ite_true]
  have same i : mean p i-m i=mean p o-m o := by
    apply constant f o orbit (fun j ↦ mean p j-m j) _ i; intro j; have v := (law p norm j).1
    dsimp [p] at v; rw [f.symm_apply_apply] at v; linarith only [v]
  have jump i : sq p (f i)-sq p i=2*c (f i)*(mean p o-m o) := by
    linear_combination (law p norm i).2-weight i+2*c (f i)*same i
  have off : mean p o=m o := by
    have e := sum_congr (s₁:=(univ:Finset I)) rfl (fun i _ ↦ jump i)
    rw [sum_sub_distrib,Equiv.sum_comp f (sq p),sub_self,←sum_mul,←mul_sum,
      Equiv.sum_comp f c,unit] at e
    linarith only [e]
  have means i : mean p i=m i := by linarith only [same i,off]
  refine ⟨p,pp,⟨norm,?_⟩,?_,?_,?_⟩
  · apply constant f o orbit; intro j; have v := jump j
    rw [off,sub_self,mul_zero] at v; exact sub_eq_zero.mp v
  · rintro q ⟨hq,e⟩; have W i := (law q hq i).2; simp only [e,sub_self] at W
    have M : mean q=m := by
      apply fixed; intro i; have l := (law q hq i).1
      linear_combination (1+2*c (f i))*l-W i
    funext j
    have v := (law q hq (f.symm j)).1
    rw [M,f.apply_symm_apply] at v
    dsimp [p]
    linarith only [v]
  · intro i; rw [means,means]; exact recurrence i
  · simp only [means]; constructor
    · intro all i; have q (j : I) : 2*m o=1+c j := by
        have h := recurrence (f.symm j); rw [f.apply_symm_apply,all j,all (f.symm j)] at h
        apply mul_right_cancel₀ (pos j).ne'; linear_combination h
      linarith only [q i,q o]
    · intro all i; let z := (1+c o)/2; have h : (fun _ : I ↦ z)=m := by
        apply fixed; intro j; dsimp [z]; rw [all (f j)]; ring
      exact (congrFun h i).symm.trans (congrFun h o)

end MathlibExt.Probability.CyclicSquareTimeFairStarts
