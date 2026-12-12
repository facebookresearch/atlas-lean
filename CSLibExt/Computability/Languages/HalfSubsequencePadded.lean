/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.HalfSubsequence
import CSLibExt.Computability.Languages.ContextFree.NonClosure
import Mathlib.Computability.MyhillNerode

/-! # A ternary half-length subsequence image -/

@[expose] public section

namespace Cslib.Language

open _root_.List
open scoped Computability

/-- **A ternary language of padded blocks.** On the alphabet $\{0,1,2\}$, each word consists
of zero or more copies of $022$ followed by zero or more copies of $1$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 4,
Exercise 6(w), printed p. 19 (PDF p. 78),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the half-length
operation only. The padded language is the example studied here. -/
def paddedBlockLanguage : Language (Fin 3) := ({[0, 2, 2]} : Language (Fin 3))∗ * ({[1]})∗

private abbrev blocks (k : ℕ) : List (Fin 3) := (replicate k [0, 2, 2]).flatten

private theorem mem_padded_iff {y : List (Fin 3)} :
    y ∈ paddedBlockLanguage ↔ ∃ i j, y = blocks i ++ replicate j 1 := by
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨us, rfl, hus⟩ := _root_.Language.mem_kstar.mp hu
    obtain ⟨j, rfl⟩ := mem_kstar_singleton.mp hv
    have heq := List.eq_replicate_of_mem (a := [0, 2, 2]) (l := us) (fun u h => hus u h)
    exact ⟨us.length, j, congrArg (fun ls => ls.flatten ++ replicate j 1) heq⟩
  · rintro ⟨i, j, rfl⟩
    refine ⟨_, ?_, _, mem_kstar_singleton.mpr ⟨j, rfl⟩, rfl⟩
    exact _root_.Language.mem_kstar.mpr ⟨_, rfl, fun _ h => List.eq_of_mem_replicate h⟩

private theorem block_stats (i : ℕ) :
    (blocks i).length = 3 * i ∧ (blocks i).count 0 = i ∧ (blocks i).count 1 = 0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    change ([0, 2, 2] ++ blocks i).length = _ ∧
      ([0, 2, 2] ++ blocks i).count 0 = _ ∧ ([0, 2, 2] ++ blocks i).count 1 = _
    simp [ih, Nat.mul_succ]

/-- **Two runs in the padded half-length image.** For $m,n\in\mathbb N$, the ternary word
$0^m1^n$ can be selected in order from a word of $(022)^*1^*$ of length $2(m+n)$ exactly when
$m\le n$. Selection may skip arbitrary positions.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 4,
Exercise 6(w), printed p. 19 (PDF p. 78),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the definition
of the operation only. The stated equivalence concerns the padded example. -/
theorem mem_halfSubseq_paddedBlock_runs (m n : ℕ) :
    replicate m 0 ++ replicate n 1 ∈ halfSubseq paddedBlockLanguage ↔ m ≤ n := by
  constructor
  · rintro ⟨y, hy, hs, hlen⟩
    obtain ⟨i, j, rfl⟩ := mem_padded_iff.mp hy
    have ha := hs.count_le (0 : Fin 3)
    have hb := hs.count_le (1 : Fin 3)
    obtain ⟨hlen', ha', hb'⟩ := block_stats i
    simp [ha', hb', List.count_replicate] at ha hb
    simp only [length_append, length_replicate, hlen'] at hlen
    omega
  · intro h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨blocks m ++ replicate (m + 2*d) 1, mem_padded_iff.mpr ⟨_, _, rfl⟩, ?_, ?_⟩
    · apply Sublist.append
      · exact replicate_sublist_iff.mpr (le_of_eq (block_stats m).2.1.symm)
      · apply (replicate_sublist_replicate _).2
        omega
    · simp only [length_append, length_replicate, (block_stats m).1]
      omega

private theorem nonregular_of_run_slice {L : Language (Fin 3)}
    (test : ∀ m n, replicate m 0 ++ replicate n 1 ∈ L ↔ m ≤ n) : ¬ L.IsRegular := by
  intro hL
  let q (m : ℕ) := L.leftQuotient (replicate m 0)
  have inj : Function.Injective q := by
    intro i j hij
    have same (n : ℕ) : i ≤ n ↔ j ≤ n := by
      rw [← test, ← test]
      change replicate n 1 ∈ q i ↔ replicate n 1 ∈ q j
      rw [hij]
    exact le_antisymm ((same j).2 le_rfl) ((same i).1 le_rfl)
  apply Set.infinite_range_of_injective inj
  exact hL.finite_range_leftQuotient.subset (fun _ ⟨m, hm⟩ => ⟨replicate m 0, hm⟩)

/-- **Regular padded source with a nonregular half-length image.** Over $\{0,1,2\}$ let
$E=(022)^*1^*$ and let $H$ comprise the ordered subsequences $w$ of words $y\in E$ satisfying
$|y|=2|w|$. The source $E$ is regular; neither $H\cap 0^*1^*$ nor $H$ is regular.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 4, Exercise 6(w), pp.
18–19 (PDF pp. 77–78),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity under the half-length subsequence operation. The padded ternary
source and the proof that its image is not regular are given here; they disprove that proposed
closure. -/
theorem paddedBlock_halfSubseq_regularity :
    paddedBlockLanguage.IsRegular ∧
      ¬ (halfSubseq paddedBlockLanguage ⊓ ({[0]}∗ * {[1]}∗)).IsRegular ∧
      ¬ (halfSubseq paddedBlockLanguage).IsRegular := by
  refine ⟨IsRegular.mul (IsRegular.kstar (IsRegular.singleton_word _))
    (IsRegular.kstar (IsRegular.char _)), nonregular_of_run_slice ?_,
    nonregular_of_run_slice mem_halfSubseq_paddedBlock_runs⟩
  intro m n
  refine ⟨fun h => (mem_halfSubseq_paddedBlock_runs m n).1 h.1, fun h => ⟨?_, ?_⟩⟩
  · exact (mem_halfSubseq_paddedBlock_runs m n).2 h
  · exact ⟨_, mem_kstar_singleton.mpr ⟨m, rfl⟩, _, mem_kstar_singleton.mpr ⟨n, rfl⟩, rfl⟩

end Cslib.Language
