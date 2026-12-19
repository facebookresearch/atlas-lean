/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Failed projects with a failure-only entry purse -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FailedPledgeEntry
open Finset

/-- **Return to a participant in a threshold project.** A participant pays its own
enrollment cost. If at least $k$ members enroll, it receives the common public
benefit $v$. Otherwise the sponsor divides a fixed purse $B$ equally among enrollees;
with no applicants nothing is paid. At an initially failed project every outsider
gets zero. Leaving a failed project also pays zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares payoffs
from available choices. The failure-state purse and joint entry are specified here. -/
def take (k m : ℕ) (v B c : ℝ) := (if k≤m then v else B / m) - c

/-- **The budget for removing all stranded rosters falls with the size of a joint entry.**
Sort $n$ nonnegative enrollment costs in increasing order, allowing ties, and assume
all are strictly below the benefit of funding. The quota $k$ does not exceed $n$;
outsiders can enter together in groups of one through $s$, where $0<s<k$. A failed
roster is stable if its members weakly prefer to stay and no allowed outsider group
would all strictly gain by entering together. For any signed failure payment $B$,
such a roster exists exactly when $B≤(k-s)c_{k-s-1}$, using zero-based cost indices.
Thus equality can still strand the project. This is entry by outsiders, not arbitrary
renegotiation or internal compensation, and the purse is not paid on funded paths.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses unilateral
comparison. The robustness to additional joint entries and its threshold are derived here. -/
theorem stranded (n k s : ℕ) (c : ℕ → ℝ) (v B : ℝ)
    (sizes : 0 < s ∧ s < k ∧ k ≤ n) (ordered : MonotoneOn c (Set.Iio n))
    (cost : ∀ i < n, c i ∈ Set.Ico 0 v) :
    let stuck := fun S : Finset ℕ => S ⊆ range n ∧ S.card<k ∧
      (∀ i ∈ S, 0≤take k S.card v B (c i)) ∧
      ∀ T ⊆ range n \ S, T.Nonempty → T.card≤s → ∃ i ∈ T, take k (S.card + T.card) v B (c i)≤0
    (∃ S, stuck S) ↔ B≤(k - s : ℕ) * c (k - s - 1) := by
  classical
  intro stuck; let h := k - s; have hp : 0<h := by dsimp [h]; omega
  have endn : h - 1<n := by dsimp [h]; omega
  have room : h≤n := by dsimp [h]; omega
  constructor
  · rintro ⟨S, sub, failed, _, no⟩
    have small : S.card<h := by
      by_contra notSmall
      have space := card_sdiff_add_card_eq_card sub; rw [card_range] at space
      obtain ⟨T, ts, ct⟩ := exists_subset_card_eq (s := range n \ S) (n := k - S.card) (by omega)
      have pos : T.Nonempty := card_pos.mp (by omega)
      obtain ⟨i, ii, bad⟩ := no T ts pos (by dsimp [h] at notSmall; omega)
      have full : k≤S.card + T.card := by omega
      have lim := (cost i (mem_range.mp (mem_sdiff.mp (ts ii)).1)).2
      dsimp [take] at bad; simp only [full,↓reduceIte] at bad; linarith only [lim, bad]
    obtain ⟨i, inR, miss⟩ := exists_mem_notMem_of_card_lt_card (t := range h) (by simpa using small)
    have inc : {i} ⊆ range n \ S := singleton_subset_iff.mpr (mem_sdiff.mpr
      ⟨range_mono room inR, miss⟩)
    obtain ⟨j, jj, bad⟩ := no {i} inc (singleton_nonempty _)
      (by rw [card_singleton]; exact Nat.succ_le_of_lt sizes.1)
    have eq := mem_singleton.mp jj; subst j
    have loss : ¬k≤S.card + 1 := by dsimp [h] at small; omega
    simp only [card_singleton, take, loss,↓reduceIte, Nat.cast_add_one, sub_nonpos] at bad
    have b := (div_le_iff₀ (by positivity : 0<(S.card : ℝ) + 1)).1 bad
    have ci := ordered (mem_range.mp (range_mono room inR)) endn
      (by have e := mem_range.mp inR; omega)
    have width : (S.card : ℝ) + 1≤h := by exact_mod_cast small
    have z := mul_le_mul ci width (by positivity) (cost _ endn).1
    change B≤(h : ℝ) * c (h - 1); nlinarith only [b, z]
  · intro bound; change B≤(h : ℝ) * c (h - 1) at bound
    have cap : h - 1 + 1=h := by omega
    have witness : ∃ j : ℕ, B≤((j : ℝ) + 1) * c j := ⟨h - 1, by
      have eq : ((h - 1 : ℕ) : ℝ) + 1=h := by exact_mod_cast cap
      rwa [eq]⟩
    let j := Nat.find witness
    have jle : j≤h - 1 := Nat.find_min' witness (by
      have eq : ((h - 1 : ℕ) : ℝ) + 1=h := by exact_mod_cast cap
      rwa [eq])
    have jn : j<n := by omega
    refine ⟨range j, range_mono jn.le, by rw [card_range]; dsimp [h] at jle; omega, ?_, ?_⟩
    · intro i hi; rw [card_range]; have ij := mem_range.mp hi
      have jp : 0<j := by omega
      have prev := lt_of_not_ge (Nat.find_min witness
        (show j - 1<Nat.find witness by change j - 1<j; omega))
      have eq : ((j - 1 : ℕ) : ℝ) + 1=j := by exact_mod_cast (show j - 1 + 1=j by omega)
      rw [eq] at prev
      have ord := ordered (ij.trans jn) (show j - 1<n by omega) (show i≤j - 1 by omega)
      dsimp [take]; simp only [show ¬k≤j by dsimp [h] at jle; omega,↓reduceIte]
      apply sub_nonneg.mpr; apply (le_div_iff₀ (by exact_mod_cast jp : (0 : ℝ)<j)).2
      nlinarith only [prev, mul_le_mul_of_nonneg_right ord (Nat.cast_nonneg j)]
    · intro T sub pos small; obtain ⟨i, mem⟩ := pos; refine ⟨i, mem, ?_⟩
      have valid := mem_sdiff.mp (sub mem)
      have lo : j ≤ i := le_of_not_gt (fun l => valid.2 (mem_range.mpr l))
      have ord := ordered jn (mem_range.mp valid.1) lo
      have positive := card_pos.mpr (show T.Nonempty from ⟨i, mem⟩)
      have still : ¬k≤j + T.card := by dsimp [h] at jle; omega
      simp only [take, card_range, still,↓reduceIte, Nat.cast_add, sub_nonpos]
      apply (div_le_iff₀ (show (0 : ℝ)<j + T.card by positivity)).2
      have hB : B≤((j : ℝ) + 1) * c j := Nat.find_spec witness
      have ct : (1 : ℝ)≤T.card := by exact_mod_cast positive
      nlinarith only [hB, mul_le_mul ord (show (j : ℝ) + 1≤j + T.card by linarith only [ct])
        (by positivity) (cost i (mem_range.mp valid.1)).1]

end MathlibExt.GameTheory.FailedPledgeEntry
