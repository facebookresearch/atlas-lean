/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Collision minimum on a variation shell

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, Definition 6.7, p. 171. Vadhan defines
statistical distance and relates collision probability to Rényi entropy. The sharp variation-shell
minimization is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.LeastCollisionUniformShell
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Two-level probability profile.** Starting from the uniform mass $u$, add equal
shares of $e$ on a nonempty proper set $S$ and remove equal shares on its complement.
This is nonnegative exactly when the lower level can supply the displaced mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, Definition 6.7, p. 171. Vadhan defines
variation distance. The two-level candidates for minimizing collision mass are specified here. -/
noncomputable def levels (S : Finset I) (e u : ℝ) (i : I) :=
  if i ∈ S then u+e/S.card else u-e/(Sᶜ.card:ℝ)

/-- **Exact collision minimum on each stratum of a variation shell.** For a finite
alphabet, fix a nonempty proper set $S$ of size $k$ and complement size $b$. On the
variation shell at positive distance $e$ from uniform, consider laws whose above-uniform
set is $S$. Such laws exist exactly when $e\le bu$, with $u$ the uniform atom mass. In
that case the minimum collision probability is $u+e^2(1/k+1/b)$. The unique minimizer
is the two-level law. Consequently the global problem is a finite minimization over the
feasible cardinalities, not over arbitrary real probability vectors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, Definition 6.7, p. 171. Vadhan gives the
half-norm characterization of statistical difference and the collision expression for Rényi
entropy. The sharp shell minimum and equality criterion are proved here. -/
theorem minimum (S : Finset I) (one : S.Nonempty) (other : Sᶜ.Nonempty) (e : ℝ) (pe : 0 < e) :
    let k : ℝ := S.card; let b : ℝ := Sᶜ.card; let u : ℝ := 1/(Fintype.card I:ℝ)
    let shell := fun p : I → ℝ ↦ (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧ (∀ i,i ∈ S ↔ u<p i) ∧
      (∑ i,|p i-u|)/2=e
    let q := levels S e u; let floor := u+e^2*(1/k+1/b)
    ((∃ p,shell p) ↔ e≤b*u) ∧ (e≤b*u → shell q ∧ (∑ i,(q i)^2)=floor) ∧
      ∀ p,shell p → (∑ i,(p i)^2)=floor+∑ i,(p i-q i)^2 ∧
        floor ≤ ∑ i,(p i)^2 ∧ ((∑ i,(p i)^2)=floor ↔ p=q) := by
  classical
  intro k b u shell q floor
  have pk : 0<k := by dsimp [k]; exact_mod_cast card_pos.mpr one
  have pb : 0<b := by dsimp [b]; exact_mod_cast card_pos.mpr other
  have count : k+b=(Fintype.card I:ℝ) := by dsimp [k,b]; exact_mod_cast card_add_card_compl S
  have base : (k+b)*u=1 := by dsimp [u]; rw [← count]; field_simp [show k+b ≠ 0 by linarith]
  have up : 0<e/k := div_pos pe pk
  have fine (f : I → ℝ) : (∑ i,f i)=(∑ i ∈ S,f i)+∑ i ∈ Sᶜ,f i := (sum_add_sum_compl ..).symm
  have splitQ (f : ℝ → ℝ) : (∑ i,f (q i))=k*f (u+e/k)+b*f (u-e/b) := by
    rw [fine]; have left i (hi : i ∈ S) : q i=u+e/k := ite_eq_left hi
    have right i (hi : i ∈ Sᶜ) : q i=u-e/b := ite_eq_right (mem_compl.mp hi)
    rw [sum_congr rfl (fun i hi ↦ congrArg f (left i hi)),
      sum_congr rfl (fun i hi ↦ congrArg f (right i hi))]; simp [k,b]
  have qnorm : (∑ i,q i)=1 := by
    have qr := splitQ (fun z ↦ z); rw [qr,← base]; field_simp; ring
  have qcp : (∑ i,(q i)^2)=floor := by
    rw [splitQ (·^2)]; dsimp only [floor]
    calc k*(u+e/k)^2+b*(u-e/b)^2 = ((k+b)*u)*u+e^2*(1/k+1/b) := by field_simp; ring
         _ = _ := by rw [base,one_mul]
  have valid (cap : e≤b*u) : shell q := by
    refine ⟨?_,qnorm,?_,?_⟩
    · intro i; dsimp [q,levels]; split_ifs
      · have pu : 0≤u := by dsimp [u]; positivity
        change 0≤u+e/k; linarith
      · change 0≤u-e/b; apply sub_nonneg.mpr; exact (div_le_iff₀ pb).mpr (by linarith)
    · intro i; dsimp [q,levels]; split_ifs with h
      · exact iff_of_true h (by change u<u+e/k; linarith)
      · exact iff_of_false h (by change ¬u<u-e/b; linarith [div_pos pe pb])
    · rw [splitQ (fun z ↦ |z-u|)]; simp only [add_sub_cancel_left,sub_sub_cancel_left,abs_neg]
      rw [abs_of_pos up,abs_of_pos (div_pos pe pb)]; field_simp; ring
  have stats p (hp : shell p) : (∑ i ∈ S,p i)=k*u+e ∧ (∑ i ∈ Sᶜ,p i)=b*u-e := by
    have sign i (hi : i ∈ S) : |p i-u|=p i-u := abs_of_pos (sub_pos.mpr ((hp.2.2.1 i).mp hi))
    have neg i (hi : i ∈ Sᶜ) : |p i-u|=u-p i := by
      have h := le_of_not_gt (fun g ↦ mem_compl.mp hi ((hp.2.2.1 i).mpr g))
      rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    have mass := fine p; rw [hp.2.1] at mass
    have tv := hp.2.2.2
    rw [fine,sum_congr rfl sign,sum_congr rfl neg,sum_sub_distrib,sum_sub_distrib] at tv
    simp only [sum_const,nsmul_eq_mul] at tv; change (_-k*u+(b*u-_))/2=e at tv
    constructor <;> linarith [base]
  refine ⟨⟨?_,fun cap ↦ ⟨q,valid cap⟩⟩,fun cap ↦ ⟨valid cap,qcp⟩,?_⟩
  · rintro ⟨p,hp⟩; have h := (stats p hp).2; linarith [sum_nonneg (s := Sᶜ) (fun i _ ↦ hp.1 i)]
  · intro p hp; obtain ⟨a,c⟩ := stats p hp
    have cross : (∑ i,p i*q i)=floor := by
      rw [fine]; have left i (hi : i ∈ S) : p i*q i=p i*(u+e/k) := congrArg (p i*·) (ite_eq_left hi)
      have right i (hi : i ∈ Sᶜ) : p i*q i=p i*(u-e/b) :=
        congrArg (p i*·) (ite_eq_right (mem_compl.mp hi))
      rw [sum_congr rfl left,sum_congr rfl right,← sum_mul,← sum_mul,a,c,← qcp,splitQ (·^2)]
      field_simp
    have pt i : (p i-q i)^2=(p i)^2-2*(p i*q i)+(q i)^2 := by ring
    have expand : (∑ i,(p i-q i)^2)=(∑ i,(p i)^2)-floor := by
      simp_rw [pt,sum_add_distrib,sum_sub_distrib,← mul_sum,cross,qcp]; ring
    have nn := sum_nonneg (s := univ) (fun i _ ↦ sq_nonneg (p i-q i))
    refine ⟨by linarith,by linarith,⟨?_,?_⟩⟩
    · intro equal; have z : (∑ i,(p i-q i)^2)=0 := by linarith
      funext i; have h := (sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sq_nonneg (p j-q j))).mp z i (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
    · rintro rfl; exact qcp

end MathlibExt.Probability.LeastCollisionUniformShell
