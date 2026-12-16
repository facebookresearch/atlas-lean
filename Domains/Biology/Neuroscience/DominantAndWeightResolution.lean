/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Dominant AND and the weight resolution of threshold neurons

A binary neuron receives `n` binary inputs. The dominant AND (D-AND) fires when a dominant input
`i₀` is active together with at least one other input: for `n ≥ 3` and `i₀` the first input it is
`X₁ ∧ (X₂ ∨ ⋯ ∨ Xₙ)`. A linear threshold unit (LTU), a point neuron, fires when the weighted sum of
its active inputs reaches a threshold. A sub-linear threshold unit (SLTU) has dendrites with binary
synapses whose input saturates at one, `E(y) = min (y, 1)`, and fires when the sum of the saturated
dendritic inputs reaches a threshold.

For `n ≥ 3` the dominant AND is positive and linearly separable, but an LTU computing it needs a
dominant weight at least `n - 1` resolution units when its weights and threshold are integers and
every weight is at least one unit, and the weights `n - 1, 1, …, 1` with threshold `n` attain this.
With real weights the dominant weight exceeds `n - 2` times any lower bound of the weights, and no
LTU with binary weights computes it. An SLTU with two dendrites and binary weights does: one
dendrite receives the dominant input, the other the remaining inputs, and the threshold is `2`.

## Main results

* `dominantAnd_weight_ratio`: the statements above.

## Implementation notes

The inputs are `X : Fin n → Bool`, an input counting as `1` when true and `0` when false, and the
dominant input is any index `i₀`. Cazé and Stimberg take the dominant input to be `X₁`, "without
loss of generality" (equation (5)). Their LTU (Definition 3) has weights and threshold in given
sets `𝒲` and `𝒯` of possible values, and their SLTU (Definition 5) has binary weights, a threshold
in `𝒯` and the saturation `E(Y) = 1` for `Y ≥ 1`, `E(Y) = Y` otherwise; here `ltu` takes real
weights and threshold and `sltu` a real threshold. They use "integer-valued and non-negative
parameters both for the LTU and the SLTU without loss of generality". Their Proposition 1 states
that "to implement the D-AND, an LTU requires that an input has a synaptic weight `n − 1` times
bigger than the smallest synaptic weight"; its proof bounds the threshold below by `n × w_min`.
Their Figure 3 shows the LTU with weights `n − 1, 1, …, 1` and threshold `n`, and the SLTU with two
saturating dendrites and threshold `2`. They name the function after its dominant input: "The
D-AND computation gets its name from the fact that it requires the activation of a dominant (D)
input AND the activation of another input".

## References

* R. D. Cazé, M. Stimberg, *Neurons with dendrites can perform linearly separable computations
  with low resolution synaptic weights*, F1000Research 9 (2020) 1174, version 3,
  <https://doi.org/10.12688/f1000research.26486.3>: Methods, "Elementary neuron model and Boolean
  functions", Definitions 2–5; Results, "Implementing the D-AND for an arbitrary number of input
  variables", equation (5), Figure 3 and Proposition 1.
-/

@[expose] public section

open Finset

namespace Domains.Biology.Neuroscience.DominantAndWeightResolution

/-- **Dominant AND.** For a dominant input $i_0$ among $n$ inputs (`i₀ : Fin n`) and binary inputs
$X = (X_i)_{i < n}$ (`X : Fin n → Bool`), `dominantAnd i₀ X` is true if and only if $X_{i_0}$ is
true and $X_j$ is true for some $j \ne i_0$.

Source: introduced here, for the dominant AND $f_n(X) = X_1 \wedge (X_2 \vee \dots \vee X_n)$ of
R. D. Cazé, M. Stimberg, F1000Research 9 (2020) 1174, equation (5) (version 3, the version read),
which is stated there with the dominant input $X_1$. -/
def dominantAnd {n : ℕ} (i₀ : Fin n) (X : Fin n → Bool) : Bool :=
  X i₀ && decide (∃ j, j ≠ i₀ ∧ X j = true)

/-- **Linear threshold unit.** For real weights $w = (w_i)_{i < n}$ (`w : Fin n → ℝ`), a threshold
$\Theta \in \mathbb{R}$ and binary inputs $X = (X_i)_{i < n}$ (`X : Fin n → Bool`), `ltu w Θ X` is
true if and only if $\Theta \le \sum_i w_i X_i$, where $X_i$ counts as $1$ when true and $0$ when
false.

Source: introduced here, for the linear threshold unit of R. D. Cazé, M. Stimberg, F1000Research 9
(2020) 1174, Definition 3 (version 3, the version read), which is stated there for weights and a
threshold in given sets $\mathcal{W}$ and $\mathcal{T}$ of possible values, chosen from a finite set
of numbers, and used there with "integer-valued and non-negative parameters" (Methods, after
Definition 5). -/
noncomputable def ltu {n : ℕ} (w : Fin n → ℝ) (Θ : ℝ) (X : Fin n → Bool) : Bool :=
  decide (Θ ≤ ∑ i, if X i then w i else 0)

/-- **Sub-linear threshold unit.** For binary weights $w_{k,j}$ of $d$ dendrites $k < d$ on $n$
inputs $j < n$ (`w : Fin d → Fin n → Bool`), a threshold $\Theta \in \mathbb{R}$ and binary inputs
$X = (X_j)_{j < n}$ (`X : Fin n → Bool`), `sltu w Θ X` is true if and only if
$\Theta \le \sum_k \min\bigl(\sum_j w_{k,j} X_j, 1\bigr)$, where $w_{k,j}$ and $X_j$ count as $1$
when true and $0$ when false.

Source: introduced here, for the sub-linear threshold unit of R. D. Cazé, M. Stimberg,
F1000Research 9 (2020) 1174, Definition 5 (version 3, the version read), which is stated there for
binary weights and a threshold in a given set $\mathcal{T}$ of possible values. -/
noncomputable def sltu {d n : ℕ} (w : Fin d → Fin n → Bool) (Θ : ℝ) (X : Fin n → Bool) : Bool :=
  decide (Θ ≤ ∑ k, min (∑ j, if w k j && X j then (1 : ℝ) else 0) 1)

private lemma sum_single {n : ℕ} (w : Fin n → ℝ) (i₀ : Fin n) :
    (∑ i, if decide (i = i₀) = true then w i else 0) = w i₀ := by
  simp

private lemma sum_pair {n : ℕ} (w : Fin n → ℝ) {i₀ k : Fin n} (hk : k ≠ i₀) :
    (∑ i, if decide (i = i₀ ∨ i = k) = true then w i else 0) = w i₀ + w k := by
  simp only [decide_eq_true_eq]
  rw [← Finset.sum_filter]
  have : (univ.filter fun i => i = i₀ ∨ i = k) = {i₀, k} := by
    ext i
    simp
  rw [this, Finset.sum_pair (Ne.symm hk)]

private lemma sum_all_but {n : ℕ} (w : Fin n → ℝ) (i₀ : Fin n) :
    (∑ i, if decide (i ≠ i₀) = true then w i else 0) = ∑ i ∈ univ.erase i₀, w i := by
  simp only [decide_eq_true_eq]
  rw [← Finset.sum_filter, Finset.filter_ne']

/-- What an LTU computing the dominant AND must satisfy, from three inputs: it is silent when all
inputs but the dominant one are active and when only the dominant one is, and it fires when the
dominant input and one other input are active. -/
private lemma ltu_constraints {n : ℕ} {i₀ : Fin n} {w : Fin n → ℝ} {Θ : ℝ}
    (h : ltu w Θ = dominantAnd i₀) :
    (∑ j ∈ univ.erase i₀, w j) < Θ ∧ w i₀ < Θ ∧ ∀ k, k ≠ i₀ → Θ ≤ w i₀ + w k := by
  have hX : ∀ X, ltu w Θ X = dominantAnd i₀ X := fun X => congrFun h X
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have h1 := hX fun j => decide (j ≠ i₀)
    simp only [ltu, dominantAnd, sum_all_but] at h1
    simpa using h1
  · have h1 := hX fun j => decide (j = i₀)
    simp only [ltu, dominantAnd, sum_single] at h1
    simpa using h1
  · have h1 := hX fun j => decide (j = i₀ ∨ j = k)
    simp only [ltu, dominantAnd, sum_pair w hk] at h1
    have : ∃ j, j ≠ i₀ ∧ (j = i₀ ∨ j = k) := ⟨k, hk, Or.inr rfl⟩
    simpa [this] using h1

private lemma exists_ne_of_two_le {n : ℕ} (hn : 2 ≤ n) (i₀ : Fin n) : ∃ k : Fin n, k ≠ i₀ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  exact exists_ne i₀

/-- The sum of the weights other than the dominant one, split at a second input `k`, is at least
`w k` plus `n - 2` times a lower bound of the weights. -/
private lemma sum_erase_ge {n : ℕ} (hn : 2 ≤ n) {i₀ k : Fin n} (hk : k ≠ i₀) {w : Fin n → ℝ}
    {wmin : ℝ} (hw : ∀ j, wmin ≤ w j) :
    w k + ((n : ℝ) - 2) * wmin ≤ ∑ j ∈ univ.erase i₀, w j := by
  rw [← Finset.add_sum_erase (univ.erase i₀) w (mem_erase.2 ⟨hk, mem_univ k⟩)]
  have hcard : ((univ.erase i₀).erase k).card = n - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hk, mem_univ k⟩), card_erase_of_mem (mem_univ i₀),
      card_univ, Fintype.card_fin]
    omega
  have hlow := Finset.card_nsmul_le_sum ((univ.erase i₀).erase k) w wmin (fun j _ => hw j)
  rw [hcard, nsmul_eq_mul, Nat.cast_sub hn] at hlow
  push_cast at hlow
  linarith

/-- The number of active inputs other than `i₀` lies between `0` and `n - 1`. -/
private lemma count_others_mem {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin n) (X : Fin n → Bool) :
    0 ≤ (∑ i ∈ univ.erase i₀, if X i then (1 : ℝ) else 0) ∧
      (∑ i ∈ univ.erase i₀, if X i then (1 : ℝ) else 0) ≤ (n : ℝ) - 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num, ?_⟩
  calc (∑ i ∈ univ.erase i₀, if X i then (1 : ℝ) else 0)
      ≤ ∑ i ∈ univ.erase i₀, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
    _ = (n : ℝ) - 1 := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_sub hn, Nat.cast_one]

/-- At least one input other than `i₀` is active exactly when their number is at least `1`. -/
private lemma one_le_count_others_iff {n : ℕ} (i₀ : Fin n) (X : Fin n → Bool) :
    1 ≤ (∑ i ∈ univ.erase i₀, if X i then (1 : ℝ) else 0) ↔ ∃ j, j ≠ i₀ ∧ X j = true := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : (∑ i ∈ univ.erase i₀, if X i then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hne i (mem_erase.1 hi).1]
    linarith
  · rintro ⟨j, hj, hXj⟩
    have := Finset.single_le_sum (f := fun i => if X i then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (mem_erase.2 ⟨hj, mem_univ j⟩)
    simpa [hXj] using this

/-- **Dominant AND needs a weight ratio of `n - 1` in a linear threshold unit.** Let `n ≥ 3` and
let `i₀ : Fin n` be the dominant input. Then:

1. `dominantAnd i₀` is positive: it is monotone for the pointwise order on inputs;
2. `dominantAnd i₀` is linearly separable: `ltu w Θ = dominantAnd i₀` for some real weights `w`
   and threshold `Θ`;
3. if integer weights `w` and an integer threshold `Θ` with `1 ≤ w j` for every `j` give
   `ltu w Θ = dominantAnd i₀`, then `n - 1 ≤ w i₀`;
4. the weights `w i₀ = n - 1` and `w j = 1` for `j ≠ i₀`, with threshold `n`, give
   `ltu w n = dominantAnd i₀`;
5. if real weights `w` and a real threshold `Θ` give `ltu w Θ = dominantAnd i₀`, and `wmin ≤ w j`
   for every `j`, then `(n - 2) wmin < w i₀`;
6. the two dendrites with binary weights `w 0 j = (j = i₀)` and `w 1 j = (j ≠ i₀)`, with
   threshold `2`, give `sltu w 2 = dominantAnd i₀`;
7. no real weights `w` with `w j ∈ {0, 1}` for every `j` and real threshold `Θ` give
   `ltu w Θ = dominantAnd i₀`.

The source's version: Proposition 1 states that "to implement the D-AND, an LTU requires that an
input has a synaptic weight `n − 1` times bigger than the smallest synaptic weight", and its proof
concludes `w₁ ≥ w_min (n − 1)` from a threshold of at least `n × w_min`; this holds when the
smallest weight is $w_{\min} = 1$, the case of part 3 that the source covers, but not for every
smallest weight: for `n = 3`, the weights `3, 2, 2` with threshold `5` compute the D-AND. Figure 3
shows the LTU with weights `n − 1, 1, …, 1` and threshold `n`, and the SLTU whose two saturating
dendrites receive `X₂, …, Xₙ` and `X₁`, each with weight `1`, and whose threshold is `2`.

Source: R. D. Cazé, M. Stimberg, *Neurons with dendrites can perform linearly separable computations
with low resolution synaptic weights*, F1000Research 9 (2020) 1174 (version 3):
Methods, Definitions 2–5; Results, "Implementation of computations with three input variables" and
Table 2, for `n = 3`, which list the D-AND among the positive threshold functions and, with the
D-OR, among "the remaining classes" that "require heterogeneous synaptic weights"; Results,
"Implementing the D-AND for an arbitrary number of input variables", equation (5), Figure 3 and
Proposition 1 (not read; unverified). Part 1 for $n \ge 4$, part 3 when the smallest weight
exceeds $1$, and parts 5 and 7 are derived here. -/
theorem dominantAnd_weight_ratio {n : ℕ} (hn : 3 ≤ n) (i₀ : Fin n) :
    Monotone (dominantAnd i₀) ∧
    (∃ (w : Fin n → ℝ) (Θ : ℝ), ltu w Θ = dominantAnd i₀) ∧
    (∀ (w : Fin n → ℤ) (Θ : ℤ), (∀ j, 1 ≤ w j) →
      ltu (fun i => (w i : ℝ)) Θ = dominantAnd i₀ → (n : ℤ) - 1 ≤ w i₀) ∧
    ltu (fun i => if i = i₀ then (n : ℝ) - 1 else 1) n = dominantAnd i₀ ∧
    (∀ (w : Fin n → ℝ) (Θ wmin : ℝ), (∀ j, wmin ≤ w j) →
      ltu w Θ = dominantAnd i₀ → ((n : ℝ) - 2) * wmin < w i₀) ∧
    sltu ![fun j => decide (j = i₀), fun j => decide (j ≠ i₀)] 2 = dominantAnd i₀ ∧
    ¬ ∃ (w : Fin n → ℝ) (Θ : ℝ), (∀ j, w j = 0 ∨ w j = 1) ∧ ltu w Θ = dominantAnd i₀ := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hattain : ltu (fun i => if i = i₀ then (n : ℝ) - 1 else 1) n = dominantAnd i₀ := by
    funext X
    have hsplit : (∑ i, if X i then (if i = i₀ then (n : ℝ) - 1 else 1) else 0) =
        (if X i₀ then (n : ℝ) - 1 else 0) + ∑ i ∈ univ.erase i₀, if X i then (1 : ℝ) else 0 := by
      rw [← Finset.add_sum_erase univ _ (mem_univ i₀)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [(mem_erase.1 hi).1]
    obtain ⟨hT0, hT1⟩ := count_others_mem (by omega) i₀ X
    have hiff := one_le_count_others_iff i₀ X
    rw [Bool.eq_iff_iff]
    simp only [ltu, dominantAnd, decide_eq_true_eq, Bool.and_eq_true, hsplit]
    by_cases hX : X i₀ = true
    · simp only [hX, ↓reduceIte, true_and]
      rw [← hiff]
      constructor <;> intro h <;> linarith
    · simp only [hX, ↓reduceIte, false_and, iff_false, not_le, Bool.false_eq_true]
      linarith
  refine ⟨?_, ⟨_, _, hattain⟩, ?_, hattain, ?_, ?_, ?_⟩
  · intro Z X hZX
    rw [Bool.le_iff_imp]
    simp only [dominantAnd, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨hZ, j, hj, hZj⟩
    exact ⟨Bool.le_iff_imp.1 (hZX i₀) hZ, j, hj, Bool.le_iff_imp.1 (hZX j) hZj⟩
  · intro w Θ hw h
    obtain ⟨hA, -, hB⟩ := ltu_constraints h
    obtain ⟨k, hk⟩ := exists_ne_of_two_le (by omega) i₀
    have hge := sum_erase_ge (w := fun i => (w i : ℝ)) (wmin := 1) (by omega) hk
      (fun j => by exact_mod_cast hw j)
    have hBk := hB k hk
    have hA' : (∑ j ∈ univ.erase i₀, w j) + 1 ≤ Θ := by
      have : (∑ j ∈ univ.erase i₀, w j) < Θ := by exact_mod_cast hA
      omega
    have hA'' : (∑ j ∈ univ.erase i₀, (w j : ℝ)) + 1 ≤ (Θ : ℝ) := by exact_mod_cast hA'
    have : ((n : ℝ) - 1) ≤ (w i₀ : ℝ) := by linarith
    exact_mod_cast this
  · intro w Θ wmin hw h
    obtain ⟨hA, -, hB⟩ := ltu_constraints h
    obtain ⟨k, hk⟩ := exists_ne_of_two_le (by omega) i₀
    have := sum_erase_ge (by omega) hk hw
    have := hB k hk
    linarith
  · funext X
    have hD₀ : (∑ j, if j = i₀ ∧ X j = true then (1 : ℝ) else 0) = if X i₀ then 1 else 0 := by
      simp only [ite_and]
      simp
    have hD₁ : (∑ j, if j ≠ i₀ ∧ X j = true then (1 : ℝ) else 0) =
        ∑ i ∈ univ.erase i₀, if X i then (1 : ℝ) else 0 := by
      simp only [ite_and]
      rw [← Finset.sum_filter, Finset.filter_ne']
    obtain ⟨hT0, hT1⟩ := count_others_mem (by omega) i₀ X
    have hiff := one_le_count_others_iff i₀ X
    rw [Bool.eq_iff_iff]
    simp only [sltu, dominantAnd, decide_eq_true_eq, Bool.and_eq_true, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hD₀, hD₁, ← hiff]
    by_cases hX : X i₀ = true
    · simp only [hX, ↓reduceIte, true_and, min_self]
      constructor
      · intro h
        by_contra hlt
        push Not at hlt
        have : min (∑ i ∈ univ.erase i₀, if X i then (1 : ℝ) else 0) 1 < 1 :=
          min_lt_iff.2 (Or.inl hlt)
        linarith
      · intro h
        rw [min_eq_right h]
        norm_num
    · simp only [hX, ↓reduceIte, false_and, iff_false, not_le, Bool.false_eq_true]
      have : min (∑ i ∈ univ.erase i₀, if X i then (1 : ℝ) else 0) 1 ≤ 1 := min_le_right _ _
      have h0 : min (0 : ℝ) 1 = 0 := by norm_num
      rw [h0]
      linarith
  · rintro ⟨w, Θ, hw01, h⟩
    obtain ⟨hA, hC, hB⟩ := ltu_constraints h
    have hk1 : ∀ k, k ≠ i₀ → w k = 1 := fun k hk => by
      rcases hw01 k with h0 | h1
      · have := hB k hk
        rw [h0] at this
        linarith
      · exact h1
    have hsum : (∑ j ∈ univ.erase i₀, w j) = (n : ℝ) - 1 := by
      rw [Finset.sum_congr rfl fun j hj => hk1 j (mem_erase.1 hj).1, sum_const,
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega), Nat.cast_one]
    obtain ⟨k, hk⟩ := exists_ne_of_two_le (by omega) i₀
    have hwi : w i₀ ≤ 1 := by rcases hw01 i₀ with h | h <;> linarith
    have := hB k hk
    rw [hk1 k hk] at this
    linarith

end Domains.Biology.Neuroscience.DominantAndWeightResolution
