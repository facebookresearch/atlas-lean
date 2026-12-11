/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset

/-- **A code induces a test for the channel meta-converse.** Let $M>0$ equiprobable messages
use a randomized encoder $E$ and randomized decoder $D$ on finite alphabets. One randomized
test of the input-output pair has acceptance probability equal to the code's success on every
channel. If the output is independent of the input with any reference law, the same test has
acceptance exactly $1/M$. Thus the least reference acceptance among tests attaining at least
the channel success is at most $1/M$. Encoder rows need not have disjoint supports.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §22.3, pp. 428–429. The code-induced test gives (22.12) for channels,
with success probability $1/M$ under an independent output law. The finite-sum identity and
the resulting infimum bound for arbitrary real arrays $W$ are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem channel_test_meta_converse {X Y : Type*} [Fintype X] [Fintype Y] {M : ℕ}
    (hm : 0 < M) (E : Fin M → X → ℝ) (D : Y → Fin M → ℝ)
    (he : ∀ i x, 0 ≤ E i x) (en : ∀ i, ∑ x, E i x = 1) (hd : ∀ y i, 0 ≤ D y i)
    (dn : ∀ y, ∑ i, D y i = 1) :
    let p := fun x => (∑ i, E i x)/M
    let accept := fun (W h : X → Y → ℝ) => ∑ x, p x*∑ y, W x y*h x y
    let succ := fun (W : X → Y → ℝ) => (∑ i, ∑ x, E i x*∑ y, W x y*D y i)/M
    let test := fun h : X → Y → ℝ => ∀ x y, h x y ∈ Set.Icc 0 1
    ∃ h, test h ∧ (∀ W, accept W h = succ W) ∧ ∀ (q : Y → ℝ), (∀ y, 0 ≤ q y) → ∑ y, q y = 1 →
      accept (fun _ => q) h = 1/M ∧ ∀ W,
        sInf {v : ℝ | ∃ g, test g ∧ succ W ≤ accept W g ∧ v = accept (fun _ => q) g} ≤ 1/M := by
  classical
  intro p accept succ test
  let z := fun x => ∑ i, E i x
  let a := fun x y => ∑ i, E i x*D y i
  let h := fun x y => a x y/z x
  have mp : 0 < (M:ℝ) := by exact_mod_cast hm
  have z0 x : 0 ≤ z x := sum_nonneg fun i _ => he i x
  have a0 x y : 0 ≤ a x y := sum_nonneg fun i _ => mul_nonneg (he _ _) (hd _ _)
  have le1 y i : D y i ≤ 1 :=
    (single_le_sum (fun j (_ : j ∈ univ) => hd y j) (mem_univ i)).trans_eq (dn y)
  have az x y : a x y ≤ z x := sum_le_sum fun i _ => mul_le_of_le_one_right (he _ _) (le1 y i)
  have ht : test h := by
    intro x y; refine ⟨div_nonneg (a0 _ _) (z0 _),?_⟩
    rcases (z0 x).eq_or_lt with e | e
    · simp [h,← e]
    · exact (div_le_one e).mpr (az _ _)
  have weight x y : p x*h x y = a x y/M := by
    change z x/M*(a x y/z x) = _; by_cases u : z x=0
    · have v := (az x y).trans_eq u; simp [u,v.antisymm (a0 _ _)]
    · field_simp
  have success W : accept W h = succ W := by
    have term x y : p x*(W x y*h x y) = (∑ i, E i x*(W x y*D y i))/M := by
      rw [mul_left_comm,weight]; dsimp only [a]; rw [← mul_div_assoc,mul_sum]; congr 1
      apply sum_congr rfl; intro i _; ring
    dsimp only [accept,succ]; simp_rw [mul_sum,term,← sum_div]; congr 1
    calc _ = ∑ x, ∑ i, ∑ y, E i x*(W x y*D y i) := sum_congr rfl (fun x _ => sum_comm)
         _ = _ := sum_comm
  refine ⟨h,ht,success,?_⟩; intro q q0 qn
  have ref : accept (fun _ => q) h = 1/M := by
    rw [success]; dsimp only [succ]; simp_rw [← sum_mul,en,one_mul]; rw [sum_comm]
    simp only [← mul_sum,dn,mul_one,qn]
  refine ⟨ref,fun W => csInf_le ?_ ⟨h,ht,(success W).ge,ref.symm⟩⟩
  refine ⟨0,?_⟩; rintro v ⟨g,hg,_,rfl⟩
  exact sum_nonneg fun x _ => mul_nonneg (div_nonneg (z0 x) mp.le)
    (sum_nonneg fun y _ => mul_nonneg (q0 y) (hg _ _).1)

end InformationTheory
