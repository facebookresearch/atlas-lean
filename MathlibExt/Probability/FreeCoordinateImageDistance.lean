/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Linear output distance on a partially fixed source

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, oblivious bit-fixing example, p. 173. Vadhan
gives a bit-fixing source as an example of min-entropy. The finite abelian-group result calculates
the output loss rather than assuming a uniform output or reconstructing the input.
-/

@[expose] public section
namespace MathlibExt.Probability.FreeCoordinateImageDistance
open Finset
variable {S G : Type*} [AddCommGroup S] [AddCommGroup G] [Fintype S] [DecidableEq G]

/-- **Translated free-block counts.** A uniform seed on a finite additive group is sent
through a homomorphism, then a fixed offset is added. In the bit-fixing application the
seed is the vector of free bits and the offset comes from the fixed coordinates. These
counts do not assume that the linear output is onto.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, oblivious bit-fixing example, p. 173.
Vadhan discusses sources with a free block. Here the receiver observes an affine image of that
block. -/
def copies (T : S →+ G) (a y : G) := #{s | a+T s=y}

open Classical in
/-- **Uniform fibers and offset equivalence.** Let $T : S \to G$ be a homomorphism of abelian
groups with $S$ finite, and let $a, b \in G$. Every output $y$ with $y - a$ in the image of $T$
has as many preimages $s$ with $a + T(s) = y$ as zero has under $T$, and every other output has
none. The counts for the offsets $a$ and $b$ agree at every output exactly when $b - a$ lies in
the image. Otherwise no output is attained under both offsets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, oblivious bit-fixing example, p. 173. The
book lists uniform free-coordinate sources. The fiber count is the fact that the fibers of a
homomorphism over its image are cosets of its kernel (`AddMonoidHom.card_fiber_eq_of_mem_range`),
and the dichotomy is the coset criterion `leftAddCoset_eq_iff` for the subgroup `T.range`. -/
theorem cosets (T : S →+ G) (a b : G) :
    (∀ y,copies T a y = if y-a ∈ T.range then copies T 0 0 else 0) ∧
      ((∀ y,copies T a y=copies T b y) ↔ b-a ∈ T.range) ∧
      (b-a ∉ T.range → ∀ y,copies T a y=0 ∨ copies T b y=0) := by
  classical
  have fiber (q y : G) (t : S) (h : T t=y-q) : copies T q y=copies T 0 0 := by
    unfold copies; apply card_bij (fun s _ ↦ s-t)
    · intro s hs; simp only [mem_filter,mem_univ,true_and] at hs ⊢; rw [map_sub,h]; abel_nf; grind
    · intro i _ j _ eq; exact sub_left_inj.mp eq
    · intro s hs; refine ⟨s+t,?_,by abel⟩; simp only [mem_filter,mem_univ,true_and,zero_add] at hs ⊢
      rw [map_add,hs,h]; abel
  have count (q y : G) : copies T q y = if y-q ∈ T.range then copies T 0 0 else 0 := by
    split_ifs with h
    · obtain ⟨t,ht⟩ := h; exact fiber q y t ht
    · unfold copies; rw [card_eq_zero,filter_eq_empty_iff]; intro s _ eq; apply h
      exact ⟨s,by rw [← eq]; abel⟩
  have positive : 0 < copies T 0 0 := card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  have shift (e : b-a ∈ T.range) (y : G) : y-a ∈ T.range ↔ y-b ∈ T.range := by
    constructor
    · intro h; simpa only [sub_sub_sub_cancel_right] using T.range.sub_mem h e
    · intro h; convert T.range.add_mem h e using 1; abel
  refine ⟨fun y ↦ ?_,⟨?_,?_⟩,?_⟩
  · by_cases h : y-a ∈ T.range <;> simpa only [h,ite_true,ite_false] using count a y
  · intro same; by_contra h; have z := same b
    rw [count a b,count b b,ite_eq_right h,sub_self,ite_eq_left T.range.zero_mem] at z; omega
  · intro e y; rw [count a y,count b y]; simp only [shift e y]
  · intro ne y; rw [count a y,count b y]; by_cases l : y-a ∈ T.range
    · right; apply ite_eq_right; intro r; apply ne; convert T.range.sub_mem l r using 1; abel
    · exact Or.inl (ite_eq_right l)

open Classical in
/-- **Exact output distance from full uniformity.** For a uniform finite free block,
the variation distance of its translated homomorphic output from uniform on the entire
finite output group is one minus the fraction of attained symbols, that is, of the outputs
$y$ with $y - a$ in the image of the homomorphism.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, oblivious bit-fixing example, p. 173.
Definition 6.2 measures distinguishability by event probabilities. This formula accounts for the
actual reachable image under partial fixing. -/
theorem distance [Fintype G] (T : S →+ G) (a : G) :
    let U := univ.filter (fun y ↦ y-a ∈ T.range)
    (∑ y,|(copies T a y : ℝ)/Fintype.card S-1/Fintype.card G|)/2=1-(U.card:ℝ)/Fintype.card G := by
  classical
  intro U; let N : ℝ := Fintype.card S; let M : ℝ := Fintype.card G
  have np : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have mp : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  have total : (∑ y,copies T a y)=Fintype.card S := by
    unfold copies; simp only [card_filter]; rw [sum_comm]; simp
  have count := (cosets T a a).1
  have prod : U.card*copies T 0 0=Fintype.card S := by
    calc
      _ = ∑ y ∈ U,copies T 0 0 := by simp
      _ = ∑ y,copies T a y := by
        rw [sum_filter]; apply sum_congr rfl; intro y _; exact (count y).symm
      _ = _ := total
  have scaled : (U.card:ℝ)*((copies T 0 0:ℝ)/N)=1 := by
    rw [← mul_div_assoc]; apply (div_eq_one_iff_eq np.ne').mpr; dsimp [N]; exact_mod_cast prod
  have u : (U.card:ℝ) ≤ M := by dsimp [M]; exact_mod_cast card_le_univ U
  have large : 1/M ≤ (copies T 0 0:ℝ)/N := by
    by_contra! h; have := mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (copies T 0 0:ℝ)/N)
    have z := (lt_div_iff₀' mp).mp h; linarith
  change (∑ y,|(copies T a y:ℝ)/N-1/M|)/2=1-(U.card:ℝ)/M
  have point y : |(copies T a y:ℝ)/N-1/M| = if y ∈ U then (copies T 0 0:ℝ)/N-1/M else 1/M := by
    have mem : y ∈ U ↔ y-a ∈ T.range := by simp only [U,mem_filter,mem_univ,true_and]
    rw [count y]; by_cases h : y-a ∈ T.range
    · rw [ite_eq_left h,ite_eq_left (mem.mpr h),abs_of_nonneg (sub_nonneg.mpr large)]
    · rw [ite_eq_right h,ite_eq_right (mt mem.mp h)]; simp [abs_of_pos mp]
  simp_rw [point]; rw [sum_ite]; simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have complement : ((univ.filter (fun y ↦ y ∉ U)).card:ℝ)=M-U.card := by
    rw [show univ.filter (fun y ↦ y ∉ U)=Uᶜ by ext; simp,card_compl]
    dsimp [M]; exact Nat.cast_sub (card_le_univ U)
  rw [complement]; field_simp at scaled ⊢; nlinarith

end MathlibExt.Probability.FreeCoordinateImageDistance
