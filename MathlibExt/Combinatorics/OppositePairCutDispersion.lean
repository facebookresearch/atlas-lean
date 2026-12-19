/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

/-!
# Cut values from independent opposite-pair orientations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan outputs a uniformly random vertex subset
as a cut. The constrained balanced coloring and its dispersion criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OppositePairCutDispersion
open BooleanCube Finset
open scoped BigOperators

/-- **Cut score when each matched pair is split.** Give one representative of each
pair a sign; its partner takes the opposite sign. All within-pair edges, of total weight
$d$, cross. For two distinct pairs, aggregate their joining edge weights into the amount
$a_S$ cut when their representatives have equal signs and $b_S$ when signs differ.
Entries on nonpairs of indices are ignored. Real weights may be signed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan defines graph cuts and uses an
unconstrained random subset. This score is for orientations that split every prescribed vertex
pair. -/
noncomputable def score {n : ℕ} (d : ℝ) (a b : Finset (Fin n) → ℝ) (x : BoolCube n) := d+∑ S,
  if S.card=2 then (a S+b S)/2+(a S-b S)/2*cubeChi n S x else 0

/-- **Expected bonus and dispersion of a paired balanced cut.** Independently
orient each vertex pair fairly. For a group of two pairs the average cut weight is half
the sum of its two possible contributions. The within-pair weight is guaranteed, so the
mean improves over half of all edge weight by $d/2$. The variance is one quarter of
the sum of squared differences of the two contributions across unordered pairs of pairs.
It vanishes exactly when the two contributions agree for every pair of indices. The
moment statements also hold with loops omitted and signed edge weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan outputs a uniformly random vertex
subset as a cut. These formulas for the opposite-pair constraint are proved here. -/
theorem dispersion {n : ℕ} (d : ℝ) (a b : Finset (Fin n) → ℝ) :
    let cross := ∑ S : Finset (Fin n),if S.card=2 then a S+b S else 0
    let M := d+cross/2; let D := fun S : Finset (Fin n) ↦ if S.card=2 then (a S-b S)/2 else 0
    let V := 𝔼 x : BoolCube n,(score d a b x-M)^2
    (𝔼 x : BoolCube n,score d a b x)=M ∧ M-(d+cross)/2=d/2 ∧
      V=(∑ S,(D S)^2) ∧ (V=0 ↔ ∀ S : Finset (Fin n),S.card=2 → a S=b S) := by
  classical
  intro cross M D V
  have expansion (x : BoolCube n) : score d a b x-M=∑ S,D S*cubeChi n S x := by
    dsimp only [score,M,cross,D]; rw [sum_div]; have cancel (z t : ℝ) : d+z-(d+t)=z-t := by ring
    rw [cancel,← sum_sub_distrib]; apply sum_congr rfl; intro S _; split_ifs <;> ring
  let f := fun x : BoolCube n ↦ score d a b x-M
  have fc (S : Finset (Fin n)) : boolFourierCoeff n f S=D S := by
    rw [show f=(fun x ↦ ∑ T,D T*cubeChi n T x) from funext expansion]
    exact boolFourierCoeff_sum_mul_cubeChi ..
  have zero : boolFourierCoeff n f ∅=0 := by rw [fc]; simp [D]
  have ef : (𝔼 x : BoolCube n,f x)=0 := by simpa [boolFourierCoeff_eq_expect,cubeChi] using zero
  have mean : (𝔼 x : BoolCube n,score d a b x)=M := by
    dsimp only [f] at ef; rw [Finset.expect_sub_distrib,Fintype.expect_const] at ef; linarith
  have var : V=∑ S,(D S)^2 := by
    have h := expect_sq_eq_sum_boolFourierCoeff_sq f; simpa only [fc] using h
  refine ⟨mean,by dsimp [M]; ring,var,⟨?_,?_⟩⟩
  · intro h S two; rw [var] at h
    have z := (sum_eq_zero_iff_of_nonneg (fun T _ ↦ sq_nonneg (D T))).mp h S (mem_univ _)
    have eq := sq_eq_zero_iff.mp z; simp only [D,ite_eq_left two] at eq; linarith
  · intro h; rw [var]; apply sum_eq_zero; intro S _; dsimp only [D]; by_cases two : S.card=2
    · simp [two,h S two]
    · simp [two]

end MathlibExt.Combinatorics.OppositePairCutDispersion
