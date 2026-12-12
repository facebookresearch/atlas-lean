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
open Finset Set
open scoped BigOperators

/-- **Channels preserving the unique mode of every positive population are uniform refreshes.**
On $N\ge3$ labels, let $K$ be a nonnegative stochastic matrix. Apply it to any strictly
positive population weights (normalization does not affect a mode). If every unique input
mode remains the unique output mode, there is one $0<r\le1$ such that $K$ retains the
input with probability $r$ and otherwise outputs a uniform label. Conversely all these
channels pass every test. No behavior on tied inputs is part of the test.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.12(a), p. 236, asks for the entries of a noise kernel on a
uniform finite alphabet. A converse characterizing uniform refresh from universal preservation
of unique modes is proved here. -/
theorem universal_mode_channel (n : ℕ) (K : Fin (n + 3) → Fin (n + 3) → ℝ)
    (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 1) :
    let mode := fun (p : Fin (n+3) → ℝ) j => ∀ i,i≠j → p i<p j
    let Y := fun (p : Fin (n+3) → ℝ) j => ∑ i,p i*K i j
    (∀ p,(∀ i,0<p i) → ∀ j,mode p j → mode (Y p) j) ↔
      ∃ r∈Set.Ioc (0:ℝ) 1,∀ i j,K i j=(1-r)/(n+3)+(if i=j then r else 0) := by
  classical
  intro mode Y
  let boost := fun (p : Fin (n+3) → ℝ) j (t : ℝ) i => p i+(if i=j then t else 0)
  have readout p j t k : Y (boost p j t) k=Y p k+t*K j k := by
    dsimp only [Y,boost]; simp [add_mul,ite_mul,sum_add_distrib]
  have ku i j : K i j≤1 := (single_le_sum (fun k _ => nn i k) (mem_univ j)).trans_eq (row i)
  constructor
  · intro keep
    have weak p (pp : ∀ i,0<p i) j (mx : ∀ i,p i≤p j) k : Y p k≤Y p j := by
      by_cases eq : k=j; · rw [eq]
      by_contra! bad; let t := (Y p k-Y p j)/2; have pt : 0<t := by dsimp [t]; linarith
      have pos i : 0<boost p j t i := by dsimp only [boost]; split_ifs <;> linarith only [pp i,pt]
      have win : mode (boost p j t) j := by
        intro i ij; simp only [boost,ite_eq_right ij,ite_true,add_zero]; linarith only [mx i,pt]
      have z := keep _ pos j win k eq; rw [readout,readout] at z
      have v := mul_le_mul_of_nonneg_left (ku j j) pt.le
      have w := mul_nonneg pt.le (nn j k); dsimp only [t] at z v w; linarith only [z,v,w,bad]
    let col := fun j => ∑ i,K i j
    have flat i j : col i=col j := by
      have h k l : Y (fun _ => 1) k≤Y (fun _ => 1) l :=
        weak _ (fun _ => zero_lt_one) l (fun _ => le_rfl) k
      simpa [Y,col] using le_antisymm (h i j) (h j i)
    have off a i j (ai : a≠i) (aj : a≠j) : K a i=K a j := by
      let p := boost (fun _ => 1) a (-1/2)
      have pos k : 0<p k := by dsimp only [p,boost]; split_ifs <;> norm_num
      have maxAt l (ne : a≠l) k : p k≤p l := by
        dsimp only [p,boost]; rw [ite_eq_right ne.symm]; split_ifs <;> norm_num
      have eq := le_antisymm (weak p pos j (maxAt _ aj) i) (weak p pos i (maxAt _ ai) j)
      dsimp only [p] at eq; rw [readout,readout] at eq; simp only [Y,one_mul] at eq
      dsimp only [col] at flat; linarith only [eq,flat i j]
    choose g ng using fun i : Fin (n+3) => exists_ne i
    let c := fun i => K i (g i); let d := fun i => K i i-c i
    have rep i j : K i j=c i+(if i=j then d i else 0) := by
      by_cases eq : i=j; · subst j; simp [d]
      simp only [ite_eq_right eq,add_zero]; exact off i j (g i) eq (ng i).symm
    have sumcol j : col j=(∑ i,c i)+d j := by dsimp only [col]; simp_rw [rep,sum_add_distrib]; simp
    have same j : d j=d 0 := by have z := flat j 0; rw [sumcol,sumcol] at z; linarith only [z]
    have masses i : c i=(1-d 0)/(n+3) := by
      have z := row i; simp_rw [rep,sum_add_distrib,same] at z; simp at z
      apply (eq_div_iff (by positivity : (n:ℝ)+3≠0)).mpr; linarith only [z]
    have ne : (1:Fin (n+3))≠0 := by exact Fin.ne_of_val_ne (by simp)
    let p := boost (fun _ => 1) 0 1
    have pos i : 0<p i := by dsimp only [p,boost]; split_ifs <;> norm_num
    have win : mode p 0 := by intro i hi; simp [p,boost,hi]
    have h := keep _ pos 0 win 1 ne; dsimp only [p] at h; rw [readout,readout] at h
    simp only [Y,one_mul] at h; change col 1+K 0 1<col 0+K 0 0 at h
    rw [flat 1 0,rep 0 1,rep 0 0,ite_eq_right ne.symm,ite_eq_left rfl] at h
    have pr : 0<d 0 := by linarith only [h]
    have pc : 0≤(1-d 0)/((n:ℝ)+3) := (masses 0) ▸ nn 0 (g 0)
    have cap : d 0≤1 := by
      have v := (le_div_iff₀ (show (0:ℝ)<n+3 by positivity)).mp pc
      linarith only [v]
    exact ⟨d 0,⟨pr,cap⟩,fun i j => by rw [rep i j,masses i,same i]⟩
  · rintro ⟨r,hr,F⟩ p _ j h i ij; have eval k : Y p k=(∑ l,p l*((1-r)/(n+3)))+p k*r := by
      dsimp only [Y]; simp_rw [F,mul_add,mul_ite,sum_add_distrib]; simp
    rw [eval,eval]; exact add_lt_add_right (mul_lt_mul_of_pos_right (h i ij) hr.1) _

end MathlibExt.Probability
