/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Bool
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private abbrev Addr (d : ℕ) := Fin d → Fin 3
private def maj3 (v : Fin 3 → Bool) := (v 0 && v 1) || (v 1 && v 2) || (v 2 && v 0)
private def truth : (d : ℕ) → (Addr d → Bool) → Bool
  | 0,x => x Fin.elim0
  | d+1,x => maj3 (fun i => truth d (fun a => x (Fin.cons i a)))

/-- **Recursive ternary majority.**
The leaves of a height-$d$ tree carry bits indexed by length-$d$ ternary addresses. At height
zero the value is the bit of the single leaf. At height $d+1$ it is the majority of the three
height-$d$ values of the subtrees whose addresses start with $0$, $1$ and $2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, p. 231, where the recursive majority bounds concern this function. The
Lean encoding by ternary addresses is defined here. -/
def recursiveMajority : (d : ℕ) → ((Fin d → Fin 3) → Bool) → Bool
  | 0,x => x Fin.elim0
  | d+1,x =>
    let v i := recursiveMajority d (fun a => x (Fin.cons i a))
    (v 0 && v 1) || (v 1 && v 2) || (v 2 && v 0)
private lemma truth_eq (d) (x : Addr d → Bool) : truth d x = recursiveMajority d x := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [truth,recursiveMajority,maj3,ih]

/-- **Short-circuit evaluation of recursive ternary majority.**
A height-$d$ tree has a bit at each leaf indexed by a length-$d$ ternary address. One
ternary choice per level specifies which of the three children to read last, in cyclic
order. Read the other two first; read the last only if they disagree. Return the bit and
the total number of leaf queries. At height zero the single leaf costs one query.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Example 8.64 and the following discussion, p. 231, describe the recursive
majority cost bounds; Exercise 8.38(a), p. 242, asks for their proof. The levelwise
cyclic-order evaluator is defined here. -/
def recursiveMajorityRun : (d : ℕ) → (Fin d → Fin 3) → ((Fin d → Fin 3) → Bool) → Bool × ℕ
  | 0,_,x => (x Fin.elim0,1)
  | d+1,r,x =>
    let i := r 0
    let run j := recursiveMajorityRun d (r ∘ Fin.succ) (fun a => x (Fin.cons j a))
    let A := run (i+1); let B := run (i+2)
    if A.1=B.1 then (A.1,A.2+B.2) else ((run i).1,A.2+B.2+(run i).2)
private lemma correct (d) (r : Addr d) (x) : (recursiveMajorityRun d r x).1=truth d x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let v i := truth d (fun a => x (Fin.cons i a))
    have three : ∀ (c : Fin 3) (z : Fin 3 → Bool),
        (if z (c+1)=z (c+2) then z (c+1) else z c)=maj3 z := by decide
    dsimp only [recursiveMajorityRun,truth]; simp_rw [ih]
    split_ifs with h <;> simpa [v,h] using three (r 0) v
private lemma step (d) (r : Addr (d + 1)) (x) :
    let branch := fun j (a : Addr d) => x (Fin.cons j a)
    let C := fun j => ((recursiveMajorityRun d (r ∘ Fin.succ) (branch j)).2:ℝ)
    let i := r 0
    ((recursiveMajorityRun (d+1) r x).2:ℝ) = C (i+1)+C (i+2)+
      (if truth d (branch (i+1))=truth d (branch (i+2)) then 0 else 1)*C i := by
  dsimp only [recursiveMajorityRun]; simp_rw [correct]; split <;> simp_all
private def splitLeaves (d) : (Addr (d + 1) → Bool) ≃ (Fin 3 → Addr d → Bool) :=
  ((Fin.consEquiv (fun _ : Fin (d + 1) => Fin 3)).arrowCongr (Equiv.refl Bool)).symm.trans
    (Equiv.curry ..)
private lemma independent3 {W : Type*} [Fintype W] [Nonempty W] (F : W → W → W → ℝ) :
    (𝔼 z : Fin 3 → W,F (z 0) (z 1) (z 2))=𝔼 a,𝔼 b,𝔼 c,F a b c := by
  have head (n : ℕ) (H : (Fin (n+1) → W) → ℝ) : (𝔼 z,H z)=𝔼 a,𝔼 z,H (Fin.cons a z) := by
    rw [← expect_product',univ_product_univ]
    exact (Fintype.expect_equiv (Fin.consEquiv (fun _ => W)) _ H (fun _ => rfl)).symm
  rw [head]; simp_rw [head 1,head 0]
  simp only [Fin.cons_zero,Fin.cons_one]
  apply expect_congr rfl; intro a _; apply expect_congr rfl; intro b _
  apply expect_congr rfl; intro c _
  rw [show (2 : Fin 3)=(1 : Fin 2).succ by decide]
  simp only [Fin.cons_succ,Fin.cons_one,Fin.cons_zero,Fintype.expect_const]
private lemma flipOut (d) (x : Addr d → Bool) : truth d (fun a => !x a)= !truth d x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [truth]; simp_rw [ih]
    exact (by decide : ∀ z : Fin 3 → Bool,maj3 (fun j => !z j)= !maj3 z) _

/-- **Query bounds for recursive ternary majority at every height.**
On any fixed labeling of the $3^d$ leaves, independent uniform ternary order choices across
levels give expected query count at most $(8/3)^d$. For every fixed order, independent fair
leaf bits give expected count exactly $(5/2)^d$. One order choice is shared by all gates on
the same level. For every order, the returned bit is the recursive ternary majority
`recursiveMajority` of the leaf bits. These are evaluator costs, not assertions of optimality
over decision trees.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition; the discussion on p. 231 displays upper bounds for recursive majority, and
Exercise 8.38(a), p. 242, asks for them. The worst-input bound for the supplied random level
orders and the exact uniform-input expectation for each fixed order, including height zero,
are proved here. -/
theorem recursive_majority_evaluation (d : ℕ) :
    (∀ x r, (recursiveMajorityRun d r x).1 = recursiveMajority d x) ∧
    (∀ x, (𝔼 r, ((recursiveMajorityRun d r x).2:ℝ)) ≤ (8/3:ℝ)^d) ∧
    ∀ r, (𝔼 x, ((recursiveMajorityRun d r x).2:ℝ)) = (5/2:ℝ)^d := by
  classical
  refine ⟨fun x r => (correct ..).trans (truth_eq ..),?_⟩
  induction d with
  | zero => simp [recursiveMajorityRun]
  | succ d ih =>
    constructor
    · intro x; let y i (a : Addr d) := x (Fin.cons i a); let v i := truth d (y i)
      let w (i : Fin 3) : ℝ := if v (i+1)=v (i+2) then 0 else 1
      have hw : (𝔼 i,w i) ≤ 2/3 := by
        have H : ∀ z : Fin 3 → Bool,(∑ i,if z (i+1)=z (i+2) then 0 else 1 : ℕ) ≤ 2 := by decide
        rw [Fintype.expect_eq_sum_div_card]; have h : (∑ i,w i) ≤ (2:ℝ) := by
          have eq i : w i = ((if v (i+1)=v (i+2) then 0 else 1 : ℕ):ℝ) := by
            dsimp [w]; split <;> norm_num
          simp_rw [eq, ← Nat.cast_sum]; exact_mod_cast H v
        simp; linarith
      let cost i := (𝔼 r : Addr d, ((recursiveMajorityRun d r (y i)).2:ℝ))
      have e := Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => Fin 3)) _
        (fun r => ((recursiveMajorityRun (d+1) r x).2:ℝ)) (fun _ => rfl)
      rw [← e, ← univ_product_univ,expect_product]; simp_rw [step]
      simp only [Fin.consEquiv_apply,Fin.cons_zero,
        Function.comp_def,Fin.cons_succ,expect_add_distrib, ← mul_expect]
      rw [← expect_add_distrib, ← expect_add_distrib]
      change (𝔼 i,(cost (i+1)+cost (i+2)+w i*cost i)) ≤ _
      have le := expect_le_expect (s := univ) (fun i _ =>
        add_le_add (add_le_add (ih.1 (y (i+1))) (ih.1 (y (i+2))))
        (mul_le_mul_of_nonneg_left (ih.1 (y i)) (show 0≤w i by dsimp [w]; split <;> norm_num)))
      apply le.trans; rw [expect_add_distrib,Fintype.expect_const, ← expect_mul,pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right hw (show 0≤(8/3:ℝ)^d by positivity)]
    · intro r; let C (a : Addr d → Bool) := ((recursiveMajorityRun d (r ∘ Fin.succ) a).2:ℝ)
      let mis (x y : Addr d → Bool) : ℝ := if truth d x=truth d y then 0 else 1
      have prob x : (𝔼 y,mis x y)=1/2 := by
        let e := Equiv.piCongrRight (fun _ : Addr d => Equiv.boolNot)
        have h := Fintype.expect_equiv e (fun y => 1-mis x y) (mis x) (fun y => by
          change 1-mis x y=mis x (fun j => !y j); unfold mis; rw [flipOut]
          cases truth d x <;> cases truth d y <;> norm_num)
        rw [expect_sub_distrib,Fintype.expect_const] at h; linarith
      let i := r 0
      let rotate := Equiv.addRight i
      have e := Fintype.expect_equiv (splitLeaves d)
        (fun x => ((recursiveMajorityRun (d+1) r x).2:ℝ))
        (fun z => C (z (i+1))+C (z (i+2))+mis (z (i+1)) (z (i+2))*C (z i))
        (fun x => by rw [step]; rfl)
      rw [e]
      have perm := Fintype.expect_equiv (Equiv.arrowCongr rotate.symm (Equiv.refl (Addr d → Bool)))
        (fun z => C (z (i+1))+C (z (i+2))+mis (z (i+1)) (z (i+2))*C (z i))
        (fun z => C (z 1)+C (z 2)+mis (z 1) (z 2)*C (z 0)) (fun z => by simp [rotate,add_comm])
      rw [perm,independent3 (fun x y z => C y+C z+mis y z*C x)]
      simp only [expect_add_distrib,Fintype.expect_const, ← expect_mul,prob, ← mul_expect,C,ih.2]
      rw [pow_succ]; ring

end MathlibExt.Complexity
