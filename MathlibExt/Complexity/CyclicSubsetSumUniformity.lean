/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset ZMod AddChar
open scoped BigOperators

/-- **A uniform cyclic subset sum requires an antipodal weight at every nonzero frequency.**
For weights $w_i$ modulo a positive integer $q$, count the fair bit strings with selected
weights summing to each residue. The discrete Fourier transform of this count at $k$ is the
product of $1+\exp(-2\pi i k w_j/q)$. All residues occur equally often precisely when each
nonzero $k$ has at least one factor with phase $-1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.21, p. 166, asks for the spectrum of one unweighted residue
test modulo three. The product formula for every cyclic Fourier mode of weighted fair subset
sums and the uniformity test by antipodal phases, for arbitrary positive modulus, are proved
here. -/
theorem cyclic_subset_sum_uniformity {n q : ℕ} [NeZero q] (w : Fin n → ZMod q) :
    let v := fun x : BoolCube n => ∑ i, if x i then w i else 0
    let C := fun r : ZMod q => ((univ.filter (fun x => v x = r)).card : ℂ)
    let z := fun (k : ZMod q) i => stdAddChar (-(w i*k))
    (∀ k, dft C k = ∏ i, (1 + z k i)) ∧
      ((∀ r, C r = (2 : ℂ)^n/q) ↔ ∀ k : ZMod q, k ≠ 0 → ∃ i, z k i = -1) := by
  classical
  intro v C z
  have form k : dft C k = ∏ i, (1 + z k i) := by
    rw [dft_apply]; simp only [smul_eq_mul]
    have cf r : C r = ∑ x : BoolCube n, if v x = r then (1:ℂ) else 0 := by
      rw [←sum_filter]; simp [C]
    simp_rw [cf,mul_sum,mul_ite,mul_one,mul_zero]; rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true]
    let b := fun i (on : Bool) => if on then z k i else 1
    have factor (f : Fin n → ZMod q) (s : Finset (Fin n)) :
        stdAddChar (∑ i∈s,f i)=∏ i∈s,stdAddChar (f i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,map_add_eq_mul,ih]
    have mult x : stdAddChar (-(v x*k)) = ∏ i,b i (x i) := by
      dsimp only [v]; rw [sum_mul,←sum_neg_distrib,factor]; apply prod_congr rfl
      intro i _; cases h : x i <;> simp [z,b]
    simp_rw [mult,←Fintype.prod_sum b]; apply prod_congr rfl
    intro i _; simp [b,add_comm]
  let u := fun _ : ZMod q => (2:ℂ)^n/q
  have uniform k : dft u k = if k = 0 then (2:ℂ)^n else 0 := by
    by_cases hk : k=0
    · subst k; rw [dft_apply_zero]; simp [u]
      field_simp [show (q:ℂ)≠0 by exact_mod_cast NeZero.ne q]
    · rw [ite_eq_right hk,dft_apply]; simp only [u,smul_eq_mul,←sum_mul]
      have ne : -k≠0 := neg_ne_zero.mpr hk
      have cancel := sum_eq_zero_of_ne_one (isPrimitive_stdAddChar q ne)
      have e j : -(j*k)=(-k)*j := by ring
      simp only [mulShift_apply] at cancel; simp_rw [e]; rw [cancel,zero_mul]
  have zero k : (∏ i,(1+z k i))=0 ↔ ∃ i,z k i= -1 := by
    rw [prod_eq_zero_iff]; simp only [mem_univ,true_and]; exact exists_congr (fun i => by
      constructor <;> intro h <;> linear_combination h)
  refine ⟨form,⟨?_,?_⟩⟩
  · intro h k hk; apply (zero k).mp; rw [←form,show C=u from funext h,uniform,ite_eq_right hk]
  · intro e; suffices C=u from congrFun this
    apply dft.injective; funext k; rw [form,uniform]; split_ifs with hk
    · subst k; norm_num [z]
    · exact (zero k).mpr (e k hk)

end BooleanCube
