/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Inferring label-dependent repeat quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan studies independent repetitions. Here only the
winning label and a common mean wait are read under a label-dependent consecutive-run rule.
-/

@[expose] public section
namespace MathlibExt.Probability.LabelRunQuotaSubsetSum
open Finset

/-- **Raw winner weight per unit mean wait for a label requiring one or two hits.**
Draw iid labels. For a single-hit label of mass $p$ the raw weight is $p$.
For a double-hit label the waiting-state balance is $h=p(T-h)$, with mean
wait $T$ and winner mass $ph$, giving raw weight $p^2/(1+p)$. Normalizing
the raw weights gives the named winner distribution and their sum is the
reciprocal mean wait. The inverse below tests compatibility with these readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan uses independent repetitions. The collection
here races heterogeneous one-hit and two-hit labels and does not record which quota is assigned.
-/
noncomputable def raw (two : Bool) (p : ℝ) := if two then p^2/(1+p) else p

/-- **Exactly the solutions of a prescribed subset sum can be the double-hit labels.**
On a finite nonempty roster give every label a positive integer weight and
prescribe a positive integer target. There are common positive raw readings
and a positive unit $t$ such that changing label $i$ from one hit to two costs
exactly $tw_i$ of source mass. For any proposed double-hit subset a normalized
positive source fits precisely when its integer weight total equals the
target. In that case the source probabilities are uniquely determined.
When no subset meets the target the constructed raw readings have no fit;
they are candidate observations, not a claimed realized race.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan treats independent trials; no heterogeneous
stopping quota is prescribed there. The construction concerns inversion of the raw terminal
weights. -/
theorem encode {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] (w : I → ℕ) (z : ℕ)
    (weights : ∀ i, 0 < w i) (target : 0 < z) :
    ∃ t : ℝ,0<t ∧ ∃ u : I → ℝ,(∀ i,0<u i ∧ t*w i<1) ∧ ∀ S : Finset I,
      ((∃ p : I → ℝ,(∀ i,0<p i ∧ raw (decide (i∈S)) (p i)=u i) ∧ (∑ i,p i)=1) ↔
        (∑ i∈S,w i)=z) ∧
      (∀ p : I → ℝ,(∀ i,0<p i ∧ raw (decide (i∈S)) (p i)=u i) →
        ∀ i,p i=u i+(if i∈S then t*w i else 0)) := by
  classical
  obtain ⟨o,_,maximal⟩ := exists_max_image univ w univ_nonempty
  let M : ℝ := w o; let T := 1/(1+M)
  have pM : 1≤M := by dsimp [M]; exact_mod_cast (show 1≤w o from weights o)
  have den : 0<1+M := by linarith only [pM]
  have pt : 0<T := one_div_pos.mpr den; have tM : T*(1+M)=1 := div_mul_cancel₀ _ den.ne'
  have pw (i : I) : (0:ℝ)<w i := by exact_mod_cast weights i
  have cap (i : I) : (w i:ℝ)≤M := by dsimp [M]; exact_mod_cast maximal i (mem_univ _)
  have bound (s : ℝ) (h : s∈Set.Icc 0 T) i : s*w i<1 := by
    have e := mul_le_mul_of_nonneg_right h.2 (pw i).le
    have d := mul_le_mul_of_nonneg_left (cap i) pt.le; linarith only [e,d,tM,pt]
  let U (s : ℝ) (i : I) := (s*w i)^2/(1-s*w i)
  let F := fun s : ℝ ↦ (∑ i,U s i)+s*z
  have cont : ContinuousOn F (Set.Icc 0 T) := by
    intro s hs; apply ContinuousAt.continuousWithinAt; unfold F U
    fun_prop (disch := exact (sub_pos.mpr (bound _ hs _)).ne')
  have z1 : (1:ℝ)≤z := by exact_mod_cast target
  have low i : 0≤U T i := div_nonneg (sq_nonneg _) (sub_pos.mpr (bound _ ⟨pt.le,le_rfl⟩ i)).le
  have top : U T o=T*M^2 := by
    have e : 1-T*(w o)=T := by change 1-T*M=T; linarith only [tM]
    dsimp only [U]; rw [e]; change (T*M)^2/T=_; field_simp [pt.ne']
  have big : 1≤F T := by
    have a := single_le_sum (f:=U T) (fun i _ ↦ low i) (mem_univ o); rw [top] at a
    have sq := mul_nonneg (show 0≤M by linarith) (sub_nonneg.mpr pM)
    dsimp only [F]; nlinarith only [a,tM,mul_nonneg pt.le sq,mul_le_mul_of_nonneg_left z1 pt.le]
  obtain ⟨t,ht,fixed⟩ := intermediate_value_Icc pt.le cont (show (1:ℝ)∈Set.Icc (F 0) (F T) from
      ⟨by simp [F,U],big⟩)
  have live : 0<t := lt_of_le_of_ne ht.1 (fun h ↦ by rw [←h] at fixed; simp [F,U] at fixed)
  let u := U t
  have bounds i : 0<u i ∧ t*w i<1 := ⟨div_pos (sq_pos_of_pos (mul_pos live (pw i)))
      (sub_pos.mpr (bound _ ht i)),bound _ ht i⟩
  have rel i : u i*(1-t*w i)=(t*w i)^2 := div_mul_cancel₀ _ (sub_pos.mpr (bounds i).2).ne'
  refine ⟨t,live,u,bounds,?_⟩; intro S
  let P := fun i ↦ u i+(if i∈S then t*w i else 0)
  have ready i : 0<P i ∧ raw (decide (i∈S)) (P i)=u i := by
    by_cases e : i∈S
    · simp only [P,raw,e,decide_true,ite_true]
      have p := add_pos (bounds i).1 (mul_pos live (pw i))
      refine ⟨p,?_⟩
      apply (div_eq_iff (by linarith only [p] : 1+(u i+t*w i)≠0)).mpr; linear_combination -rel i
    · simpa [P,raw,e] using (bounds i).1
  have unique (p : I → ℝ) (fit : ∀ i,0<p i ∧ raw (decide (i∈S)) (p i)=u i) i : p i=P i := by
    have eq := (fit i).2.trans (ready i).2.symm; by_cases e : i∈S
    · simp only [raw,e,decide_true,ite_true] at eq
      have l := (div_eq_div_iff (by linarith [(fit i).1]) (by linarith [(ready i).1])).mp eq
      have nz := add_pos (add_pos (fit i).1 (ready i).1) (mul_pos (fit i).1 (ready i).1)
      apply mul_right_cancel₀ nz.ne'; linear_combination l
    · simpa [raw,e] using eq
  have sum : (∑ i,P i)=(∑ i,u i)+t*(∑ i∈S,(w i:ℝ)) := by simp [P,sum_add_distrib,mul_sum]
  change (∑ i,u i)+t*z=1 at fixed
  refine ⟨⟨?_,?_⟩,unique⟩
  · rintro ⟨p,h,v⟩; have eq := funext (unique p h); subst p; rw [sum] at v
    have tot : (∑ i∈S,(w i:ℝ))=z := by apply mul_left_cancel₀ live.ne'; linear_combination v-fixed
    exact_mod_cast tot
  · intro h; have e : (∑ i∈S,(w i:ℝ))=z := by exact_mod_cast h
    exact ⟨P,ready,by rw [sum,e,fixed]⟩

end MathlibExt.Probability.LabelRunQuotaSubsetSum
