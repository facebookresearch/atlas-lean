/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Final-state identification from length counts alone -/

@[expose] public section
namespace LengthFinal
open Finset Matrix Polynomial

/-- **A state signature counts input strings leading from the start to that particular state.**
A length is one coordinate of the signature. Counts are embedded in the integers.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic runs on words. This counting observation is local. Defined here. -/
def signature {A Q : Type*} [Fintype A] [DecidableEq Q] (M : DFA A Q) (k : Nat) (q : Q) : Int :=
  ∑ w : Fin k → A, if M.evalFrom M.start (List.ofFn w)=q then 1 else 0

/-- **Fewer than $n$ letters suffice to test equality of the entire length-count responses.**
Two final sets on the same transition table have identical accepted-word counts at
every length if and only if their signatures sum to the same vector on the first
$n$ lengths, including zero. All final tables are identifiable precisely if no two
disjoint subsets, other than two empty sets, give the same truncated sum. This is
not equivalence from tests that reveal the verdict for each separate word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
finite deterministic automata. The bounded aggregate test is local. Proved here. -/
theorem distinguish {A Q : Type*} [Fintype A] [Fintype Q] [DecidableEq Q] (M : DFA A Q) :
    let C := fun (S : Finset Q) k => ∑ q ∈ S,signature M k q
    (∀ S T,(∀ k,C S k=C T k) ↔ ∀ k < Fintype.card Q,C S k=C T k) ∧
      (Function.Injective C ↔ ∀ S T,Disjoint S T →
        (∀ k < Fintype.card Q,C S k=C T k) → S=∅ ∧ T=∅) ∧
      ∀ S k,C S k=∑ w : Fin k → A,if M.evalFrom M.start (List.ofFn w) ∈ S then 1 else 0 := by
  classical
  intro C
  let B : Matrix Q Q Int := fun p q => ∑ a : A,if M.step p a=q then 1 else 0
  have walks (k p q) : (B^k) p q=∑ w : Fin k → A,
      if M.evalFrom p (List.ofFn w)=q then (1 : Int) else 0 := by
    induction k generalizing p q with
    | zero => simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ',Matrix.mul_apply]; dsimp only [B] at *
      simp only [sum_mul,ite_mul,one_mul,zero_mul]; rw [sum_comm]
      simp only [sum_ite_eq,mem_univ,ite_true,ih]
      rw [←Fintype.sum_prod_type (fun (x : A × (Fin k → A)) =>
        if M.evalFrom (M.step p x.1) (List.ofFn x.2)=q then (1 : Int) else 0)]
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ => A))
      rintro ⟨a,v⟩; change _=if M.evalFrom p (List.ofFn (Fin.cons a v))=q then 1 else 0
      rw [List.ofFn_cons,DFA.evalFrom_cons]
  have sig (k q) : signature M k q=(B^k) M.start q := (walks ..).symm
  let n := Fintype.card Q
  have pos : 0 < n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have finiteTest (S T : Finset Q) : (∀ k,C S k=C T k) ↔ ∀ k < n,C S k=C T k := by
    refine ⟨fun h k _ => h k,?_⟩; intro short k
    let r := (X^k : Int[X]) %ₘ B.charpoly
    have ne : B.charpoly≠1 := by
      intro e; have d := B.charpoly_natDegree_eq_dim; rw [e] at d; simp at d; omega
    have deg : r.natDegree < n := by
      simpa [r,n] using natDegree_modByMonic_lt (X^k) B.charpoly_monic ne
    have poly : B^k=∑ i ∈ range n,r.coeff i • B^i := by
      have e := aeval_modByMonic_eq_self_of_root (p:=X^k) B.aeval_self_charpoly
      change (aeval B) r=_ at e; simpa [aeval_eq_sum_range' deg B] using e.symm
    have expand (U : Finset Q) : C U k=∑ i ∈ range n,r.coeff i*C U i := by
      dsimp only [C]; simp_rw [sig]; rw [poly]
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
      rw [sum_comm]
    rw [expand,expand]; apply sum_congr rfl; intro i im; rw [short i (mem_range.mp im)]
  refine ⟨finiteTest,⟨?_,?_⟩,?_⟩
  · intro inj S T sep h; have e := inj (funext ((finiteTest ..).2 h)); subst T
    have z : S=∅ := disjoint_self.mp sep; exact ⟨z,z⟩
  · intro no S T h; let K := S ∩ T
    have l : K ⊆ S := inter_subset_left; have r : K ⊆ T := inter_subset_right
    have e (k) : C (S \ K) k=C (T \ K) k := by
      have ls := sum_sdiff (f:=signature M k) l; have rs := sum_sdiff (f:=signature M k) r
      have hh := congrFun h k; dsimp only [C] at *; omega
    obtain ⟨ls,rs⟩ := no (S \ K) (T \ K) (by dsimp [K]; apply disjoint_left.mpr; simp; tauto)
      (fun k _ => e k)
    exact Subset.antisymm ((sdiff_eq_empty_iff_subset.mp ls).trans r)
      ((sdiff_eq_empty_iff_subset.mp rs).trans l)
  · intro S k; dsimp only [C,signature]; rw [sum_comm]; apply sum_congr rfl; intro w _; simp

end LengthFinal
