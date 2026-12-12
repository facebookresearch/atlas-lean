/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Simulating a randomized decision by enumerating extractor seeds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.15, p. 177; §6.4, Problem 6.2(1), p. 203; The proposition proves the
majority error bound; the exercise asks for improvement with extra entropy. Here both are given
for finite seed labels. -/

@[expose] public section
namespace Complexity.SeedEnumerationMajority

open Finset
variable {X U : Type*} {d : ℕ}

/-- **Decision transcript from one weak-source sample.** For a source value $x$ and $d$
seed labels, run the Boolean decision procedure on the coins supplied by each extractor
entry in row $x$. The transcript records one answer for each label, in index order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.15, p. 177; The simulation enumerates all binary seeds on one weak-source
draw; here its Boolean answers form an ordered finite transcript. -/
def transcript (E : X → Fin d → U) (A : U → Bool) (x : X) : List Bool := List.ofFn (A ∘ E x)

/-- **Majority simulation with deterministic ties.** On source value $x$, select true exactly
when more than half of the $d$ recorded answers are true. A tie selects false. No further
random input is used once the source value has been received.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.15, p. 177; §6.4, Problem 6.2(1), p. 203; The source votes over the seeds
and permits arbitrary ties in the exercise; this simulator returns false on a tie. -/
def simulate (E : X → Fin d → U) (A : U → Bool) (x : X) : Bool :=
  let v := transcript E A x
  decide (v.length < 2 * v.count true)

/-- **Seed fraction entering a test event.** For a table $E$ with $d$ seed labels and a
finite set $T$ of coin values, count the seeds in row $x$ that land in $T$ and divide by $d$.
For $d>0$ this is the probability for a uniform seed; the empty-seed convention gives zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.15, p. 177; The proof bounds error at a random seed; here the hitting
probability is the fraction of labels in the row, set to zero for no labels. -/
noncomputable def fraction [DecidableEq U] (E : X → Fin d → U) (T : Finset U) (x : X) : ℝ :=
  ((univ.filter fun j ↦ E x j ∈ T).card : ℝ) / d

private lemma failed [Fintype U] [DecidableEq U] (hd : 0 < d) (E : X → Fin d → U)
    (A : U → Bool) (x : X) (v : Bool) (h : simulate E A x ≠ v) :
    1/2 ≤ fraction E (univ.filter fun r ↦ A r ≠ v) x := by
  classical
  have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
    (fun j ↦ A (E x j) = true)
  rw [card_univ, Fintype.card_fin] at hs
  have hsum : (univ.filter fun j ↦ A (E x j) = true).card +
      (univ.filter fun j ↦ A (E x j) ≠ true).card = d := hs
  simp only [simulate, transcript, List.length_ofFn, List.count_ofFn, Function.comp_apply] at h
  rw [fraction, le_div_iff₀ (Nat.cast_pos.mpr hd)]; simp only [mem_filter, mem_univ, true_and]
  cases v with
  | true =>
    have hn : d ≥ 2 * (univ.filter fun j ↦ A (E x j) = true).card := by simpa using h
    have ha : (d : ℝ) ≤ 2 * ((univ.filter fun j ↦ A (E x j) ≠ true).card : ℝ) := by
      exact_mod_cast (show d ≤ 2 * (univ.filter fun j ↦ A (E x j) ≠ true).card by omega)
    linarith only [ha]
  | false =>
    have hn : d < 2 * (univ.filter fun j ↦ A (E x j) = true).card := by simpa using h
    simp only [Bool.not_eq_false] ; exact (by exact_mod_cast hn.le :
      (d : ℝ) ≤ 2 * ((univ.filter fun j ↦ A (E x j) = true).card : ℝ)) |> fun hh ↦ by linarith

variable [Fintype X] [Fintype U] [DecidableEq U]

/-- **Error under enumeration of all seeds.** Let $P$ be a law on a finite input alphabet,
$d>0$, and let uniform coins on a finite alphabet give the wrong Boolean answer
with probability at most $g$. Suppose the table output on $P$ and a uniform seed exceeds the
uniform probability of no event by more than $e$. The simulator records $d$ answers per input
and fails with probability at most $2(g+e)$, including failures caused by tied votes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.15, p. 177; The book proves error ≤2(γ+ε) for every k-source. Here the
same bound uses event control for the given source, with ties and one call per label counted. -/
theorem simulation_error (hd : 0 < d) (E : X → Fin d → U) (A : U → Bool) (v : Bool)
    (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) {g e : ℝ}
    (hunif : ((univ.filter fun u ↦ A u ≠ v).card : ℝ) / Fintype.card U ≤ g)
    (hext : ∀ T : Finset U, ∑ x, P x * fraction E T x ≤ T.card / (Fintype.card U : ℝ) + e) :
    (∀ x, (transcript E A x).length = d) ∧
    ∑ x ∈ univ.filter (fun x ↦ simulate E A x ≠ v), P x ≤ 2 * (g + e) := by
  refine ⟨fun x ↦ List.length_ofFn, ?_⟩
  let T := univ.filter fun u ↦ A u ≠ v
  have hi (x : X) : (if simulate E A x ≠ v then P x else 0) ≤ 2 * (P x * fraction E T x) := by
    split_ifs with h
    · have H := mul_le_mul_of_nonneg_left (failed hd E A x v h) (hP x); dsimp [T]; linarith
    · exact mul_nonneg (by norm_num) (mul_nonneg (hP x) (div_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)))
  rw [sum_filter]; apply (sum_le_sum (fun x _ ↦ hi x)).trans
  rw [← mul_sum]; exact mul_le_mul_of_nonneg_left ((hext T).trans (add_le_add hunif le_rfl))
    (by norm_num)

/-- **Extra source entropy suppresses the majority error.** Let $K>0$ and take $d>0$ seed
labels and finite coin and source alphabets. Suppose the table has extraction error at most
$e$ for every source with atom cap $1/K$, and uniform coins give decision error at most $g$,
where $g+e<1/2$. Fewer than $K$ source values can give a wrong majority. Under any law of
atom cap $b\ge0$, the failure probability is at most $bK$. For $K=2^k$ and a $(k+t)$-source
this is $2^{-t}$. The oracle in the simulator runs once per seed, not once per source atom.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.2(1), p. 203; §6.1.3, Proposition 6.15, p. 177; The exercise asks for 2⁻ᵗ at
errors 1/3 and 1/7; here g+e<1/2 gives <K wrong rows and error ≤bK at atom cap b. -/
theorem slack_error (hd : 0 < d) (E : X → Fin d → U) (A : U → Bool) (v : Bool)
    {K : ℕ} (hK : 0 < K) {g e : ℝ} (hsmall : g + e < 1 / 2)
    (hunif : ((univ.filter fun u ↦ A u ≠ v).card : ℝ) / Fintype.card U ≤ g)
    (hext : ∀ P : X → ℝ, (∀ x, 0 ≤ P x ∧ P x ≤ 1 / K) → ∑ x, P x = 1 → ∀ T : Finset U,
      ∑ x, P x * fraction E T x ≤ T.card / (Fintype.card U : ℝ) + e) :
    let B := univ.filter fun x ↦ simulate E A x ≠ v
    B.card < K ∧ ∀ (P : X → ℝ) (b : ℝ), 0 ≤ b → (∀ x, P x ≤ b) → ∑ x ∈ B, P x ≤ b * K := by
  classical
  intro B
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hlt : B.card < K := by
    by_contra! hh
    obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq hh
    let P (x : X) : ℝ := if x ∈ S then 1 / K else 0
    have hP (x : X) : 0 ≤ P x ∧ P x ≤ 1 / K := by
      by_cases hx : x ∈ S <;> simp [P,hx,hk.le]
    have hsum : ∑ x, P x = 1 := by simp [P, sum_ite_mem, hcard, hk.ne']
    have H := (simulation_error hd E A v P (fun x ↦ (hP x).1) hunif (hext P hP hsum)).2
    have hf : ∑ x ∈ B, P x = 1 := by simp [P, sum_ite_mem, inter_eq_right.mpr hS, hcard, hk.ne']
    change ∑ x ∈ B, P x ≤ _ at H; rw [hf] at H; linarith
  refine ⟨hlt, fun P b hb hp ↦ ?_⟩
  calc _ ≤ ∑ _ ∈ B, b := sum_le_sum (fun x _ ↦ hp x)
       _ = (B.card : ℝ)*b := by simp
       _ ≤ _ := by rw [mul_comm b]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) hb

end Complexity.SeedEnumerationMajority
