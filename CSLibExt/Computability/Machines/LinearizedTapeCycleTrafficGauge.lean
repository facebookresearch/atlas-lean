/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Traffic on a known request cycle from linear tape layouts -/

@[expose] public section
namespace SeamBill
open Finset

/-- **Opening a ring before a seam shifts all earlier addresses one circumference to the right.**
A common translation is immaterial: only absolute differences of the two lifted
addresses are charged to a request.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered tape addresses. The seam-dependent toll is local. Defined here. -/
def toll (n s a b : Nat) : ℤ :=
  let lift := fun i : Nat => if i < s then (i:ℤ)+n else i
  |lift b-lift a|

/-- **The ambiguity of seam-by-seam seek measurements on one request cycle is one circulation.**
The finitely many vertices, at least one, are distinct addresses below the circumference. At every
opening seam
read the sum of linear seek distances weighted by edge traffic. All readings agree
exactly when the uncut bills agree and the signed seam-jump coefficients times
the individual traffic changes are constant around the cycle. If no coefficient
vanishes, the uncut bill identifies the remaining scalar whenever the indicated
weighted sum of reciprocals is nonzero. Traffic may also be compared by signed weights.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
unit tape motion. The cycle traffic observability test is local. Proved here. -/
theorem gauge {I : Type*} [Fintype I] [Nonempty I] (n : Nat) (addr : I → Nat)
    (distinct : Function.Injective addr) (bounded : ∀ i, addr i < n) (next : Equiv.Perm I)
    (cycle : ∀ i j, ∃ t : Nat, next^[t] i = j) (u v : I → ℚ) :
    let cost := fun (w : I → ℚ) s => ∑ i,(toll n s (addr i) (addr (next i)):ℚ)*w i
    let jump := fun i => if addr i < addr (next i) then
      (n:ℤ)-2*((addr (next i):ℤ)-addr i) else 2*((addr i:ℤ)-addr (next i))-n
    let K := fun i => (jump i : ℚ)
    ( (∀ s ≤ n,cost u s=cost v s) ↔ cost u 0=cost v 0 ∧ ∃ c,∀ i,K i*(u i-v i)=c ) ∧
      ((∀ i,K i≠0) → (∑ i,(toll n 0 (addr i) (addr (next i)):ℚ)/K i)≠0 →
        (∀ s ≤ n,cost u s=cost v s) → u=v) := by
  classical
  intro cost jump K; let flow := fun i => K i*(u i-v i)
  let diff := fun s => cost u s-cost v s
  have step s i : (toll n (s+1) (addr i) (addr (next i)):ℚ)-toll n s (addr i) (addr (next i))=
      (if addr i=s then K i else 0)-(if addr (next i)=s then K i else 0) := by
    have a := bounded i; have b := bounded (next i)
    have e : toll n (s+1) (addr i) (addr (next i))-toll n s (addr i) (addr (next i))=
        (if addr i=s then jump i else 0)-(if addr (next i)=s then jump i else 0) := by
      dsimp [toll,jump]; split_ifs <;> simp only [abs_eq_max_neg] <;> omega
    dsimp only [K]; split_ifs at e ⊢ <;> exact_mod_cast e
  have rep s : diff s=∑ i,(toll n s (addr i) (addr (next i)):ℚ)*(u i-v i) := by
    dsimp [diff,cost]; simp [mul_sub,sum_sub_distrib]
  have delta s : diff (s+1)-diff s=
      (∑ i,if addr i=s then flow i else 0)-(∑ i,if addr (next i)=s then flow i else 0) := by
    rw [rep,rep,←sum_sub_distrib,←sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [←sub_mul,step,sub_mul]; dsimp only [flow]; split_ifs <;> ring
  have atSite i : diff (addr i+1)-diff (addr i)=flow i-flow (next.symm i) := by
    rw [delta]; have eq (j : I) : (addr (next j)=addr i) ↔ j=next.symm i :=
      distinct.eq_iff.trans next.eq_symm_apply.symm
    simp only [eq,distinct.eq_iff,sum_ite_eq',mem_univ,ite_true]
  have eqAll : (∀ s ≤ n,cost u s=cost v s) ↔ cost u 0=cost v 0 ∧ ∃ c,∀ i,flow i=c := by
    constructor
    · intro obs; refine ⟨obs _ (by omega),?_⟩
      let a := Classical.choice (inferInstance : Nonempty I); refine ⟨flow a,?_⟩
      have inv i : flow (next i)=flow i := by
        have e := atSite (next i); have b := bounded (next i)
        simp only [diff,obs _ (by omega : addr (next i)+1≤n),obs _ b.le,sub_self,
          Equiv.symm_apply_apply] at e; linarith
      intro j; obtain ⟨t,rfl⟩ := cycle a j
      induction t with | zero => rfl | succ t ih => rw [Function.iterate_succ_apply',inv,ih]
    · rintro ⟨base,c,h⟩ s _; apply sub_eq_zero.mp; change diff s=0
      induction s with
      | zero => exact sub_eq_zero.mpr base
      | succ s ih => have e := delta s; simp_rw [h] at e
                     rw [Equiv.sum_comp next (fun i => if addr i=s then c else 0)] at e
                     have z := ih (by omega); linarith
  refine ⟨eqAll,?_⟩; intro nz norm obs; obtain ⟨zero,c,h⟩ := eqAll.1 obs
  have div i : u i-v i=c/K i := (eq_div_iff (nz i)).mpr (by rw [mul_comm]; exact h i)
  have z := rep 0; change cost u 0-cost v 0=_ at z; rw [zero,sub_self] at z
  have prod : (∑ i,(toll n 0 (addr i) (addr (next i)):ℚ)/K i)*c=0 := by
    rw [sum_mul,z]; apply sum_congr rfl; intro i _; rw [div]; ring
  have cz := (mul_eq_zero.mp prod).resolve_left norm; funext i; apply sub_eq_zero.mp; simp [div,cz]

end SeamBill
