/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.InformationTheory.PairwiseBound
import Mathlib.Algebra.BigOperators.Fin

namespace Cslib.CodingTheory

open Finset Real
open MathlibExt.Quantum.ClassicalFuchsVanDeGraaf (bhattacharyyaCoeff)

/-- **Binary-channel error from the code's weight spectrum.** For a fixed binary linear code,
maximum-likelihood decoding on independent uses of a binary symmetric channel with common crossover
probability $f\in[0,1]$ has conditional block error at most the sum of $A(w)\beta^w$ over positive
weights, where $A(w)$ counts codewords of weight $w$ and $\beta=2\sqrt{f(1-f)}$. The bound holds for
every transmitted codeword and for every resolution of likelihood ties.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.31(a), p. 469, asks for an average-error bound summed over
ordered pairs of distinct codewords, using the Bhattacharyya distance. Here the bound is
conditional on each transmitted word. Its weight-spectrum form for a binary linear code covers
all crossover probabilities and all maximum-likelihood tie choices.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
The statement and proof here are this formalization’s own. -/
public theorem bsc_spectrum_error_bound {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    [Fintype C] (f : ℝ) (hf : f ∈ Set.Icc 0 1) (d : (Fin n → ZMod 2) → C) (c : C) :
    let k := fun a b : ZMod 2 => if a = b then 1-f else f
    let W := fun x y : Fin n → ZMod 2 => ∏ i, k (x i) (y i)
    let A := fun w => (univ.filter fun z : C => hammingNorm z.val = w).card
    (∀ y (z : C), W z.val y ≤ W (d y).val y) →
      (∑ y, if d y ≠ c then W c.val y else 0) ≤
        ∑ w ∈ Icc 1 n, (A w : ℝ) * (2*√(f*(1-f)))^w := by
  classical
  intro k W A opt
  let β := 2*√(f*(1-f))
  have h0 (a b) : 0 ≤ k a b := by dsimp [k]; split <;> linarith [hf.1,hf.2]
  have hW (u y) : 0 ≤ W u y := prod_nonneg fun i _ => h0 _ _
  have sum2 (h : ZMod 2 → ℝ) : ∑ y, h y = h 0 + h 1 := by
    have he : (univ : Finset (ZMod 2)) = {0,1} := by decide
    rw [he]; simp
  have atom (a b : ZMod 2) : ∑ y, √(k a y * k b y) = if a = b then 1 else β := by
    have cases2 (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
    rw [sum2]; rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;>
      simp [k,β, sqrt_mul_self hf.1, sqrt_mul_self (sub_nonneg.mpr hf.2), mul_comm] <;> ring
  have pair (z : C) : (∑ y, if W c.val y ≤ W (c+z).val y then W c.val y else 0) ≤
      β^hammingNorm z.val := by
    rw [← sum_filter]; apply (InformationTheory.pairwise_error_le _ _ (hW c.val)).trans_eq
    unfold bhattacharyyaCoeff
    change (∑ y : Fin n → ZMod 2, √((∏ i, k (c.val i) (y i)) * ∏ i, k ((c+z).val i) (y i))) = _
    simp_rw [← prod_mul_distrib, sqrt_prod _ (fun i _ => mul_nonneg (h0 _ _) (h0 _ _))]
    rw [← Fintype.prod_sum (fun i (b : ZMod 2) => √(k (c.val i) b * k ((c+z).val i) b))]
    simp_rw [atom]
    simp [Submodule.coe_add, Pi.add_apply, hammingNorm, prod_ite, β]
  let S := univ.erase (0:C)
  have point (y) : (if d y ≠ c then W c.val y else 0) ≤
      ∑ z ∈ S, if W c.val y ≤ W (c+z).val y then W c.val y else 0 := by
    have nn (z : C) : 0 ≤ (if W c.val y ≤ W (c+z).val y then W c.val y else 0) := by
      split <;> simp [hW]
    split_ifs with h
    · have mem : d y-c ∈ S := mem_erase.mpr ⟨sub_ne_zero.mpr h,mem_univ _⟩
      have hh := single_le_sum (fun z (_ : z ∈ S) => nn z) mem
      simpa [add_sub_cancel, add_comm c, opt y c] using hh
    · exact sum_nonneg fun z _ => nn z
  apply (sum_le_sum (s := univ) fun y _ => point y).trans
  rw [sum_comm]; apply (sum_le_sum (s := S) fun z _ => pair z).trans_eq
  have loc : ∀ z ∈ S, hammingNorm (z : Fin n → ZMod 2) ∈ Icc 1 n := by
    intro z hz; refine mem_Icc.mpr ⟨?_, by simpa using hammingNorm_le_card_fintype (x := z.val)⟩
    apply Nat.pos_of_ne_zero; intro h; apply (mem_erase.mp hz).1; apply Subtype.ext
    exact hammingNorm_eq_zero.mp h
  rw [← sum_fiberwise_of_maps_to' loc (fun w => β^w)]; apply sum_congr rfl; intro w hw
  have eq : S.filter (fun z : C => hammingNorm z.val = w) = univ.filter
      (fun z : C => hammingNorm z.val = w) := by
    ext z; simp only [S,mem_filter,mem_erase,mem_univ,true_and,and_true]
    constructor
    · exact And.right
    · intro h; refine ⟨?_,h⟩; rintro rfl
      have hw0 := (mem_Icc.mp hw).1
      change hammingNorm (0 : Fin n → ZMod 2) = w at h; simp at h; omega
  rw [eq,sum_const,nsmul_eq_mul]

end Cslib.CodingTheory
