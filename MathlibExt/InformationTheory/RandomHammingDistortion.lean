/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace InformationTheory

open Finset

/-- **Averaging binary reproduction codebooks bounds the nearest-neighbor distortion.**
For a uniform source on binary words of length $n>0$ and any $M>0$, one fixed list of $M$
reproduction words achieves mean normalized Hamming distance at most
$\frac1n\sum_{j=0}^{n-1}(1-V_j/2^n)^M$, where $V_j=\sum_{i=0}^j\binom ni$.
In fact this expression is exactly the mean over all ordered codebooks under independent
uniform sampling. The encoder selects a nearest list entry and repeated entries are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.3(b), (V.2), p. 545, asks for a binary lossy code
satisfying this finite expected-distortion bound. The exact averaging identity and explicit
choice of a nearest entry in a fixed list are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem random_hamming_distortion (n M : ℕ) (hn : 0 < n) (hM : 0 < M) :
    let W := Fin n → Bool
    let V := fun j : ℕ => ∑ i ∈ range (j+1), n.choose i
    let bound := (∑ j ∈ range n, (1-(V j:ℝ)/(2:ℝ)^n)^M)/n
    let nearest := fun (C : Fin M → W) (x : W) =>
      (univ : Finset (Fin M)).inf' ⟨⟨0,hM⟩,mem_univ _⟩ (fun i => hammingDist x (C i))
    let loss := fun (C : Fin M → W) => (∑ x, (nearest C x:ℝ))/((2:ℝ)^n*n)
    (∑ C, loss C) / (Fintype.card (Fin M → W):ℝ) = bound ∧
      ∃ (C : Fin M → W) (enc : W → Fin M),
        (∀ x, hammingDist x (C (enc x)) = nearest C x) ∧ loss C ≤ bound := by
  classical
  intro W V bound nearest loss
  let B := (2:ℝ)^n
  let T := Fin M → W
  have bp : 0<B := by dsimp [B];positivity
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have card : Fintype.card W = 2^n := by simp [W]
  have tc : (Fintype.card T:ℝ)=B^M := by simp [T,card,B]
  have one (x : W) j : (∑ y : W, if j<hammingDist x y then (1:ℝ) else 0) = B-V j := by
    have c := card_filter_add_card_filter_not (s := (univ : Finset W))
      (fun y => hammingDist x y ≤ j)
    change (Hamming.ball x j).card+_=_ at c
    rw [Hamming.card_ball] at c
    simp only [Fintype.card_fin,Fintype.card_bool,Nat.reduceSub,one_pow,mul_one,
      card_univ,card,not_le] at c
    rw [sum_boole];change (_:ℝ)=((2:ℕ)^n:ℝ)-V j
    exact eq_sub_of_add_eq' (by exact_mod_cast c)
  have miss (x : W) j : (∑ C : T, if j<nearest C x then (1:ℝ) else 0)=(B-V j)^M := by
    have row (C : T) : (if j<nearest C x then (1:ℝ) else 0)=
        ∏ i : Fin M, if j<hammingDist x (C i) then 1 else 0 := by
      rw [Fintype.prod_boole];congr 1;apply propext
      exact (Finset.lt_inf'_iff _).trans (by simp)
    simp_rw [row]
    rw [← Fintype.prod_sum (fun (_ : Fin M) (y : W) => if j<hammingDist x y then (1:ℝ) else 0)]
    simp_rw [one];simp
  have layer (C : T) (x : W) : (nearest C x:ℝ)= ∑ j ∈ range n,if j<nearest C x then 1 else 0 := by
    have le : nearest C x ≤ n :=
      (inf'_le (fun i => hammingDist x (C i)) (mem_univ (⟨0,hM⟩:Fin M))).trans
      (by simpa using (hammingDist_le_card_fintype (x := x) (y := C ⟨0,hM⟩)))
    have eq : (range n).filter (fun j => j<nearest C x)=range (nearest C x) := by
      ext j;simp;omega
    rw [sum_boole,eq,card_range]
  have total : (∑ C : T,loss C)=B^M*bound := by
    have per x : (∑ C : T,(nearest C x:ℝ))=∑ j ∈ range n,(B-V j)^M := by
      simp_rw [layer];rw [sum_comm];simp_rw [miss]
    dsimp only [loss];rw [← sum_div,sum_comm];simp_rw [per]
    simp only [sum_const, card_univ, nsmul_eq_mul,card,Nat.cast_pow,Nat.cast_ofNat]
    change B*(∑ j ∈ range n,(B-V j)^M)/(B*n) = B^M*(_/n)
    rw [mul_div_assoc',mul_div_mul_left _ _ bp.ne',mul_sum];congr 1;apply sum_congr rfl;intro j _
    rw [← mul_pow];congr 1;dsimp only [B];field_simp
  refine ⟨?_,?_⟩
  · rw [total,tc,mul_div_cancel_left₀ _ (pow_pos bp M).ne']
  · have avg : (∑ C : T, loss C) ≤ ∑ _ : T,bound := by simp [total,tc,nsmul_eq_mul]
    obtain ⟨C,_,hC⟩ := exists_le_of_sum_le univ_nonempty avg
    have sel x : ∃ i : Fin M, hammingDist x (C i) = nearest C x := by
      obtain ⟨i,_,h⟩ := exists_mem_eq_inf' (s := (univ : Finset (Fin M)))
        ⟨⟨0,hM⟩, mem_univ _⟩ (fun i => hammingDist x (C i))
      exact ⟨i,h.symm⟩
    choose enc h using sel;exact ⟨C,enc,h,hC⟩

end InformationTheory
