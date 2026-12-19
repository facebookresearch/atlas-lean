/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# List ambiguity for a nonlinear random codebook

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.13, p. 155; For a fixed distribution of additive errors in a Hamming ball, the
exercise asks for small ambiguity at every transmitted codeword for most codes. Here
independently assigned labeled codewords yield an exact finite mean and a simultaneous upper
bound, with codebook collisions allowed. -/

@[expose] public section
namespace InformationTheory.RandomCodeNoiseLists

open Finset
variable {A Z : Type*} [Fintype A] [DecidableEq A] {n m : ℕ}
local notation "W" => Fin n → A
local notation "M" => Fin (m + 1)

/-- **Codebooks without a competing label.** Let the finite alphabet be $A$. A labeled codebook
assigns a length-$n$ word to each of $m+1$ labels. Given a transmitted label $i$ and a map $g$
from its word to a received word, keep those codebooks in which every other label maps outside
the radius-$e$ ball about that received word. Repeated codewords count as separate labels.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.13, p. 155; The exercise asks whether a received ball contains another codeword
under random additive errors. Here an isolation event is defined for a labeled codebook and a
fixed perturbation map, counting duplicate encoded words at different labels as rivals. -/
def isolated (i : M) (g : W → W) (e : ℕ) : Finset (M → W) :=
  univ.filter fun C ↦ ∀ j, j ≠ i → C j ∉ Hamming.ball (g (C i)) e

/-- **Exact count for a fixed perturbation.** Let $W=|A|^n$ for a finite alphabet $A$, and let
$V$ count words within radius $e$ of a reference word. For any of $m+1$ labels and any map from
its transmitted word to its received word, exactly $W(W-V)^m$ labeled codebooks have no rival
word in the received ball. Here $V\le W$, and all assignments of words to labels are allowed.

Source: motivated by V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*,
<https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>, version of
August 26, 2025, §7.6, Exercise 7.13, p. 155, which asks for a high-probability conclusion under
ball-supported noise. The exact count W(W−V)^m stated here, for W possible words, ball volume V and
m rival labels over independent labeled assignments, is derived here. -/
theorem isolated_count (i : M) (g : W → W) (e : ℕ) (x₀ : W) :
    (isolated i g e).card = Fintype.card (Fin n → A) *
      (Fintype.card (Fin n → A) - (Hamming.ball x₀ e).card) ^ m := by
  classical
  let size := Fintype.card (Fin n → A)
  let V := (Hamming.ball x₀ e).card
  let B := isolated i g e
  have fiber (w : W) : (B.filter fun C ↦ C i = w).card = (size - V) ^ m := by
    let T (j : M) : Finset (Fin n → A) := if j = i then {w} else (Hamming.ball (g w) e)ᶜ
    have hh : B.filter (fun C ↦ C i = w) = Fintype.piFinset T := by
      ext C; simp only [B, isolated, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h,hi⟩ j; by_cases hj : j = i
        · simpa [T, hj] using hi
        · simpa [T, hj, ← hi] using h j hj
      · intro h; have hi : C i = w := by simpa [T] using h i
        exact ⟨fun j hj ↦ by simpa [T, hj, hi] using h j, hi⟩
    rw [hh, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i)]
    have hu : (T i).card = 1 := by simp [T]
    rw [hu, one_mul, prod_congr rfl (g := fun _ ↦ size - V) (fun j hj ↦ ?_)]
    · simp
    · have hj' := (mem_erase.mp hj).1
      simp only [T, ite_eq_right hj', card_compl, size, V, Hamming.card_ball]
  have hsum := sum_card_fiberwise_eq_card_filter B univ (fun C ↦ C i)
  simp only [mem_univ, filter_true] at hsum
  change B.card = size * (size - V) ^ m
  rw [← hsum]; simp only [fiber, sum_const, card_univ, smul_eq_mul]; rfl

variable [Fintype Z]

/-- **Ambiguity mass for a codebook.** For a finite alphabet and finite noise index set, give
noise index $z$ weight $w_z$. For one of $m+1$ transmitted labels, perturb its length-$n$ word
by the specified map $g_z$. Sum the weights for which some other label enters the radius-$e$
ball. When weights are probabilities and the transmitted word stays in that ball, this is the
probability that the received list contains more than one label.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.13, p. 155; The exercise uses additive errors whose law is supported on the
decoding ball. Here the weighted event is entry of any rival label under finite noise maps; it
is list ambiguity when the transmitted word also remains in the ball. -/
noncomputable def risk (C : M → W) (i : M) (e : ℕ) (g : Z → W → W) (w : Z → ℝ) : ℝ :=
  ∑ z, if C ∈ isolated i (g z) e then 0 else w z

/-- **Average ambiguity is independent of the noise law.** Let $W=|A|^n$, with $A$ finite and
nonempty, and $V$ the radius-$e$ ball volume. Assign independent uniform words to $m+1$ labels.
For any fixed label, average its ambiguity probability over these codebooks. With arbitrary
noise maps indexed by a finite set and real weights summing to one, the answer is
$1-(1-V/W)^m$. No independence between the errors in different coordinates is needed.

Source: motivated by V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*,
<https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>, version of
August 26, 2025, §7.6, Exercise 7.13, p. 155, which asks for a vanishing ambiguity probability for
most codes. The exact ensemble mean 1−(1−V/W)^m for one label stated here, with independent uniform
codeword assignments and any fixed finite noise law, is derived here; it does not assert that every
codebook has that risk. -/
theorem mean_risk [Nonempty A] (i : M) (e : ℕ) (x₀ : W) (g : Z → W → W) (w : Z → ℝ)
    (hw : ∑ z, w z = 1) :
    (∑ C : M → W, risk C i e g w) / Fintype.card (M → W) =
      1 - (1 - ((Hamming.ball x₀ e).card : ℝ) / Fintype.card (Fin n → A)) ^ m := by
  classical
  let N := Fintype.card (Fin n → A)
  let V := (Hamming.ball x₀ e).card
  have hV : V ≤ N := card_le_univ _
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have single (z : Z) : (∑ C : M → W, if C ∈ isolated i (g z) e then 0 else w z) =
      ((N : ℝ) ^ (m + 1) - N * ((N : ℝ) - V) ^ m) * w z := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (M → W)))
      (fun C ↦ C ∈ isolated i (g z) e)
    simp only [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fun, Fintype.card_fin,
      isolated_count i (g z) e x₀] at h
    have hh : ((univ.filter fun C ↦ C ∉ isolated i (g z) e).card : ℝ) =
        (N : ℝ) ^ (m+1) - N * ((N : ℝ) - V) ^ m := by
      have h' : N * (N - V) ^ m + (univ.filter fun C ↦ C ∉ isolated i (g z) e).card =
          N ^ (m+1) := by simpa [N, V] using h
      have hr := congrArg (Nat.cast (R := ℝ)) h'
      push_cast [Nat.cast_sub hV] at hr; linarith
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, hh]
  simp only [risk]; rw [sum_comm]; simp_rw [single]; rw [← mul_sum, hw, mul_one]
  change _ / ((Fintype.card (M → W) : ℕ) : ℝ) = 1 - (1 - (V : ℝ) / N) ^ m
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  change _ / (N : ℝ) ^ (m+1) = _
  rw [show 1 - (V : ℝ) / N = (N - V : ℝ) / N by field_simp, div_pow, pow_succ]
  field_simp

/-- **Simultaneous ambiguity bound for all transmitted labels.** A nonempty finite alphabet
has $W=|A|^n$ length-$n$ words and radius-$e$ ball volume $V$. For each of $m+1$ labels allow
its own finite noise law (nonnegative real weights of sum one) and perturbation maps. Let
$u=1-(1-V/W)^m$. For any threshold $a>0$, the fraction of independently sampled codebooks in
which at least one label has ambiguity mass at least $a$ is bounded by $(m+1)u/a$.

Source: motivated by V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*,
<https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>, version of
August 26, 2025, §7.6, Exercise 7.13, p. 155, which asks for a most-codes guarantee holding for
every codeword under a fixed additive error law. The finite bound (m+1)[1−(1−V/W)^m]/a on codebooks
with any label of risk at least a stated here, allowing label-specific finite noise laws, is derived
here; decay requires suitable parameters. -/
theorem all_labels [Nonempty A] (e : ℕ) (x₀ : W) (g : M → Z → W → W) (w : M → Z → ℝ)
    (hw : ∀ i, ∑ z, w i z = 1) (hn : ∀ i z, 0 ≤ w i z) (a : ℝ) (ha : 0 < a) :
    ((univ.filter fun C : M → W ↦ ∃ i, a ≤ risk C i e (g i) (w i)).card : ℝ) /
        Fintype.card (M → W) ≤ (m + 1) *
      (1 - (1 - ((Hamming.ball x₀ e).card : ℝ) / Fintype.card (Fin n → A)) ^ m) / a := by
  classical
  let R (C : M → W) (i : M) := risk C i e (g i) (w i)
  let B := univ.filter fun C : M → W ↦ ∃ i, a ≤ R C i
  let N : ℝ := Fintype.card (M → W)
  let u := 1 - (1 - ((Hamming.ball x₀ e).card : ℝ) / Fintype.card (Fin n → A)) ^ m
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hR (C : M → W) (i : M) : 0 ≤ R C i :=
    sum_nonneg fun z _ ↦ by split <;> simp [hn]
  have hB (C : M → W) (h : C ∈ B) : a ≤ ∑ i, R C i := by
    obtain ⟨i,hi⟩ := (mem_filter.mp h).2
    exact hi.trans (single_le_sum (fun j _ ↦ hR C j) (mem_univ i))
  have hb : (B.card : ℝ) * a ≤ ∑ C, ∑ i, R C i := by
    calc
      _ = ∑ _C ∈ B, a := by simp
      _ ≤ ∑ C ∈ B, ∑ i, R C i := sum_le_sum hB
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun C _ _ ↦
        sum_nonneg (fun i _ ↦ hR C i))
  have hh (i : M) : ∑ C, R C i = u * N := (div_eq_iff hN.ne').mp
    (mean_risk i e x₀ (g i) (w i) (hw i))
  rw [sum_comm] at hb; simp only [hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hb
  change (B.card : ℝ) / N ≤ (m + 1) * u / a
  apply (div_le_div_iff₀ hN ha).mpr; linarith only [hb]

end InformationTheory.RandomCodeNoiseLists
