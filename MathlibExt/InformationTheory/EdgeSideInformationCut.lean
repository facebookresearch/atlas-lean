/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **Decoder-only edge side information turns source coding into a weighted cut.**
Draw an edge with probability $w_e$ and choose either of its distinct endpoints uniformly.
The encoder knows the chosen vertex but not the edge; the decoder knows the edge and the
transmitted label. For every deterministic labeling, the greatest one-shot success probability
is one half plus one half of the weight of the edges whose endpoints have different labels.
Consequently maximizing success with a fixed label alphabet is exactly the maximum multiway
cut problem. Zero error holds precisely when every positive-weight edge is separated.
Parallel edges are allowed; no two-valued restriction is placed on the label alphabet.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §11.5, Definition 11.12, p. 222, defines coding with side information only
at the decoder. The weighted graph source and its exact finite cut formula are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem edge_side_information_cut {E V A : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq A] (l r : E → V) (ne : ∀ e, l e ≠ r e) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (one : ∑ e, w e = 1) (f : V → A) :
    let hit := fun (g : E → A → V) e =>
      ((if g e (f (l e)) = l e then 1 else 0) + (if g e (f (r e)) = r e then 1 else 0) : ℝ)
    let S := fun g => (∑ e, w e * hit g e) / 2
    let cut := ∑ e, if f (l e) ≠ f (r e) then w e else 0
    IsGreatest (Set.range S) ((1 + cut)/2) ∧
      ((∃ g, S g = 1) ↔ ∀ e, 0 < w e → f (l e) ≠ f (r e)) := by
  classical
  intro hit S cut
  let m := fun e => (1:ℝ) + if f (l e) ≠ f (r e) then 1 else 0
  have val : ∑ e, w e * m e = 1 + cut := by
    have row e : w e * m e = w e + if f (l e) ≠ f (r e) then w e else 0 := by
      by_cases h : f (l e) = f (r e) <;> simp [m,h]; ring
    simp_rw [row]; rw [sum_add_distrib,one]
  let g := fun e a => if a = f (l e) then l e else r e
  have opt e : hit g e = m e := by
    by_cases h : f (l e)=f (r e)
    · simp [hit,g,m,h,ne e]
    · simp [hit,g,m,h,Ne.symm h]
  have maxhit (a : E → A → V) e : hit a e ≤ m e := by
    by_cases h : f (l e)=f (r e)
    · by_cases k : a e (f (r e))=l e
      · simp [hit,m,h,k,ne e]
      · simp [hit,m,h,k]; split <;> norm_num
    · dsimp only [hit,m]; simp only [ite_eq_left h]; split <;> split <;> norm_num
  have top : IsGreatest (Set.range S) ((1+cut)/2) := by
    refine ⟨⟨g,?_⟩,?_⟩
    · dsimp only [S]; simp_rw [opt]; rw [val]
    · rintro _ ⟨a,rfl⟩; rw [←val]; exact div_le_div_of_nonneg_right
        (sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (maxhit a e) (hw e))) (by norm_num)
  have miss : (∑ e, if f (l e) = f (r e) then w e else 0) + cut = 1 := by
    dsimp only [cut]; rw [←sum_add_distrib,←one]; apply sum_congr rfl; intro e _
    by_cases h : f (l e)=f (r e) <;> simp [h]
  refine ⟨top,⟨?_,?_⟩⟩
  · rintro ⟨a,ha⟩; have b := top.2 (Set.mem_range_self a); rw [ha] at b
    intro e pos eq; have cell : ∀ j, 0 ≤ (if f (l j)=f (r j) then w j else 0) := by
      intro j; split <;> first | exact hw j | exact le_rfl
    have lo := single_le_sum (s:=univ) (fun j _ => cell j) (mem_univ e)
    rw [ite_eq_left eq] at lo; linarith only [lo,pos,b,miss]
  · intro h
    have z : ∑ e, (if f (l e)=f (r e) then w e else 0) = 0 := by
      apply sum_eq_zero; intro e _; split <;> rename_i he
      · exact le_antisymm (le_of_not_gt (fun p => h e p he)) (hw e)
      · rfl
    obtain ⟨a,ha⟩ := top.1; exact ⟨a,by linarith only [ha,miss,z]⟩

end InformationTheory
