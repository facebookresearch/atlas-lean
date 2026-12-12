/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Six or seven reals whose differences all repeat

Let $a_0 < \dots < a_{n-1}$ be real numbers, $n \in \{6, 7\}$, in which every difference
$a_j - a_i$ ($i < j$) other than the largest one, $a_{n-1} - a_0$, is also the difference of
another pair, and in which no sum has three disjoint representations $a_i + a_j$. Then the set
$A$ of the $a_i$ has $|A + A| \le |A - A|$.

The proof is a finite case analysis. Pick a difference not yet known to repeat; it equals the
difference of one of the other pairs. Most choices contradict the order $a_0 < \dots < a_{n-1}$
(`linarith`), some produce three pairs with a common sum, which the hypothesis on sums forbids
(`false_of_three_pairs`), and the rest are explored further. Every branch ends in a rigid
configuration $a_i = a_0 + (a_1 - a_0) m_i$ for an explicit set of integers $m_i$, whose sumset
and difference set are compared by `decide` (`card_add_le_card_sub_of_affine`).

This is the case of the minimum-cardinality theorem for sets with more sums than differences in
which only the largest difference is unrepeated (P. V. Hegarty, *Some explicit constructions of
sets with more sums than differences*, Acta Arith. 130 (2007), Theorem 1, proved there by
computer). The case tree was found by an exhaustive exact search of all additive configurations
of six and seven ordered reals.
-/

open scoped Pointwise

namespace AdditiveCombinatorics.SmallSumDominantSets

/-- **Affine images of integer sets.** If $a_i = c + t m_i$ with $t \neq 0$ and integers $m_i$,
then the sumset and difference set of $\{a_i\}$ have the sizes of those of $\{m_i\}$, so an
inequality $|M + M| \le |M - M|$ for $M = \{m_i\}$ transfers to $A = \{a_i\}$. -/
private theorem card_add_le_card_sub_of_affine {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℤ) (c t : ℝ)
    (ht : t ≠ 0) (h : ∀ i, a i = c + t * m i)
    (hm : (Finset.univ.image m + Finset.univ.image m).card ≤
      (Finset.univ.image m - Finset.univ.image m).card) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  set B := Finset.univ.image m
  have hA : Finset.univ.image a = B.image fun z : ℤ => c + t * z := by
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => h i
  have hadd : Finset.univ.image a + Finset.univ.image a =
      (B + B).image fun z : ℤ => 2 * c + t * z := by
    rw [hA]
    ext x
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨y + z, ⟨y, hy, z, hz, rfl⟩, by push_cast; ring⟩
    · rintro ⟨_, ⟨y, hy, z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, by push_cast; ring⟩
  have hsub : Finset.univ.image a - Finset.univ.image a =
      (B - B).image fun z : ℤ => 0 + t * z := by
    rw [hA]
    ext x
    simp only [Finset.mem_sub, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨y - z, ⟨y, hy, z, hz, rfl⟩, by push_cast; ring⟩
    · rintro ⟨_, ⟨y, hy, z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, by push_cast; ring⟩
  have hinj (d : ℝ) : Function.Injective fun z : ℤ => d + t * z := fun y z hyz => by
    exact_mod_cast mul_left_cancel₀ ht (add_left_cancel hyz)
  rw [hadd, hsub, Finset.card_image_of_injective _ (hinj _),
    Finset.card_image_of_injective _ (hinj _)]
  exact hm

/-- **Three disjoint pairs with a common sum.** If no real number is the sum of more than five
ordered pairs of elements of $A = \{a_i\}$ ($a$ injective), then there are no six distinct
indices $k_0, \dots, k_5$ with $a_{k_0} + a_{k_1} = a_{k_2} + a_{k_3} = a_{k_4} + a_{k_5}$: the six
ordered pairs $(a_{k_0}, a_{k_1}), (a_{k_1}, a_{k_0}), \dots$ are distinct and share their sum. -/
private theorem false_of_three_pairs {n : ℕ} {a : Fin n → ℝ} (ha : Function.Injective a)
    (hsmall : ∀ s : ℝ, ((Finset.univ.image a ×ˢ Finset.univ.image a).filter
      fun p => p.1 + p.2 = s).card ≤ 5)
    (k : Fin 6 → Fin n) (hk : Function.Injective k)
    (h₁ : a (k 0) + a (k 1) = a (k 2) + a (k 3))
    (h₂ : a (k 0) + a (k 1) = a (k 4) + a (k 5)) : False := by
  let partner : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
  let f : Fin 6 → ℝ × ℝ := fun r => (a (k r), a (k (partner r)))
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin 6))
      ((Finset.univ.image a ×ˢ Finset.univ.image a).filter
        fun p => p.1 + p.2 = a (k 0) + a (k 1)) := by
    intro r _
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
    fin_cases r <;> simp [f, partner] <;> linarith
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin 6)) :=
    fun r _ r' _ hrr => hk (ha (congrArg Prod.fst hrr))
  have h6 := Finset.card_le_card_of_injOn f hmaps hinj
  simp only [Finset.card_univ, Fintype.card_fin] at h6
  have := hsmall (a (k 0) + a (k 1))
  omega

/-- **Pairs of `Fin 6` as a disjunction.** A statement about some pair `u < v` of
indices in `Fin 6` holds for one of the 15 explicit pairs. -/
private theorem exists_pair_six {P : Fin 6 → Fin 6 → Prop} (h : ∃ u v, u < v ∧ P u v) :
    P 0 1 ∨ P 0 2 ∨ P 0 3 ∨ P 0 4 ∨ P 0 5 ∨ P 1 2 ∨ P 1 3 ∨ P 1 4 ∨ P 1 5 ∨ P 2 3 ∨ P 2 4 ∨
      P 2 5 ∨ P 3 4 ∨ P 3 5 ∨ P 4 5 := by
  obtain ⟨u, v, huv, hP⟩ := h
  fin_cases u <;> fin_cases v <;> simp_all

/-- **Pairs of `Fin 7` as a disjunction.** A statement about some pair `u < v` of
indices in `Fin 7` holds for one of the 21 explicit pairs. -/
private theorem exists_pair_seven {P : Fin 7 → Fin 7 → Prop} (h : ∃ u v, u < v ∧ P u v) :
    P 0 1 ∨ P 0 2 ∨ P 0 3 ∨ P 0 4 ∨ P 0 5 ∨ P 0 6 ∨ P 1 2 ∨ P 1 3 ∨ P 1 4 ∨ P 1 5 ∨ P 1 6 ∨
      P 2 3 ∨ P 2 4 ∨ P 2 5 ∨ P 2 6 ∨ P 3 4 ∨ P 3 5 ∨ P 3 6 ∨ P 4 5 ∨ P 4 6 ∨ P 5 6 := by
  obtain ⟨u, v, huv, hP⟩ := h
  fin_cases u <;> fin_cases v <;> simp_all

/-! ### Rigid configurations -/

/-- The set `{0, 1, 2, 3, 5, 6}` has 13 sums and 13 differences. -/
private theorem model_six_0_1_2_3_5_6 :
    (Finset.univ.image (![0, 1, 2, 3, 5, 6] : Fin 6 → ℤ) +
        Finset.univ.image (![0, 1, 2, 3, 5, 6] : Fin 6 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 2, 3, 5, 6] : Fin 6 → ℤ) -
        Finset.univ.image (![0, 1, 2, 3, 5, 6] : Fin 6 → ℤ)).card := by
  decide

/-- The set `{0, 1, 2, 3, 6, 7}` has 14 sums and 15 differences. -/
private theorem model_six_0_1_2_3_6_7 :
    (Finset.univ.image (![0, 1, 2, 3, 6, 7] : Fin 6 → ℤ) +
        Finset.univ.image (![0, 1, 2, 3, 6, 7] : Fin 6 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 2, 3, 6, 7] : Fin 6 → ℤ) -
        Finset.univ.image (![0, 1, 2, 3, 6, 7] : Fin 6 → ℤ)).card := by
  decide

/-- The set `{0, 1, 2, 4, 6, 7}` has 15 sums and 15 differences. -/
private theorem model_six_0_1_2_4_6_7 :
    (Finset.univ.image (![0, 1, 2, 4, 6, 7] : Fin 6 → ℤ) +
        Finset.univ.image (![0, 1, 2, 4, 6, 7] : Fin 6 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 2, 4, 6, 7] : Fin 6 → ℤ) -
        Finset.univ.image (![0, 1, 2, 4, 6, 7] : Fin 6 → ℤ)).card := by
  decide

/-- The set `{0, 1, 3, 4, 5, 6}` has 13 sums and 13 differences. -/
private theorem model_six_0_1_3_4_5_6 :
    (Finset.univ.image (![0, 1, 3, 4, 5, 6] : Fin 6 → ℤ) +
        Finset.univ.image (![0, 1, 3, 4, 5, 6] : Fin 6 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 3, 4, 5, 6] : Fin 6 → ℤ) -
        Finset.univ.image (![0, 1, 3, 4, 5, 6] : Fin 6 → ℤ)).card := by
  decide

/-- The set `{0, 1, 3, 5, 6, 7}` has 15 sums and 15 differences. -/
private theorem model_six_0_1_3_5_6_7 :
    (Finset.univ.image (![0, 1, 3, 5, 6, 7] : Fin 6 → ℤ) +
        Finset.univ.image (![0, 1, 3, 5, 6, 7] : Fin 6 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 3, 5, 6, 7] : Fin 6 → ℤ) -
        Finset.univ.image (![0, 1, 3, 5, 6, 7] : Fin 6 → ℤ)).card := by
  decide

/-- The set `{0, 1, 4, 5, 6, 7}` has 14 sums and 15 differences. -/
private theorem model_six_0_1_4_5_6_7 :
    (Finset.univ.image (![0, 1, 4, 5, 6, 7] : Fin 6 → ℤ) +
        Finset.univ.image (![0, 1, 4, 5, 6, 7] : Fin 6 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 4, 5, 6, 7] : Fin 6 → ℤ) -
        Finset.univ.image (![0, 1, 4, 5, 6, 7] : Fin 6 → ℤ)).card := by
  decide

/-- The set `{0, 1, 2, 3, 4, 7, 8}` has 16 sums and 17 differences. -/
private theorem model_seven_0_1_2_3_4_7_8 :
    (Finset.univ.image (![0, 1, 2, 3, 4, 7, 8] : Fin 7 → ℤ) +
        Finset.univ.image (![0, 1, 2, 3, 4, 7, 8] : Fin 7 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 2, 3, 4, 7, 8] : Fin 7 → ℤ) -
        Finset.univ.image (![0, 1, 2, 3, 4, 7, 8] : Fin 7 → ℤ)).card := by
  decide

/-- The set `{0, 1, 2, 3, 4, 8, 9}` has 17 sums and 19 differences. -/
private theorem model_seven_0_1_2_3_4_8_9 :
    (Finset.univ.image (![0, 1, 2, 3, 4, 8, 9] : Fin 7 → ℤ) +
        Finset.univ.image (![0, 1, 2, 3, 4, 8, 9] : Fin 7 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 2, 3, 4, 8, 9] : Fin 7 → ℤ) -
        Finset.univ.image (![0, 1, 2, 3, 4, 8, 9] : Fin 7 → ℤ)).card := by
  decide

/-- The set `{0, 1, 2, 3, 5, 8, 9}` has 18 sums and 19 differences. -/
private theorem model_seven_0_1_2_3_5_8_9 :
    (Finset.univ.image (![0, 1, 2, 3, 5, 8, 9] : Fin 7 → ℤ) +
        Finset.univ.image (![0, 1, 2, 3, 5, 8, 9] : Fin 7 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 2, 3, 5, 8, 9] : Fin 7 → ℤ) -
        Finset.univ.image (![0, 1, 2, 3, 5, 8, 9] : Fin 7 → ℤ)).card := by
  decide

/-- The set `{0, 1, 2, 5, 6, 8, 9}` has 19 sums and 19 differences. -/
private theorem model_seven_0_1_2_5_6_8_9 :
    (Finset.univ.image (![0, 1, 2, 5, 6, 8, 9] : Fin 7 → ℤ) +
        Finset.univ.image (![0, 1, 2, 5, 6, 8, 9] : Fin 7 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 2, 5, 6, 8, 9] : Fin 7 → ℤ) -
        Finset.univ.image (![0, 1, 2, 5, 6, 8, 9] : Fin 7 → ℤ)).card := by
  decide

/-- The set `{0, 1, 2, 6, 7, 9, 10}` has 20 sums and 21 differences. -/
private theorem model_seven_0_1_2_6_7_9_10 :
    (Finset.univ.image (![0, 1, 2, 6, 7, 9, 10] : Fin 7 → ℤ) +
        Finset.univ.image (![0, 1, 2, 6, 7, 9, 10] : Fin 7 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 2, 6, 7, 9, 10] : Fin 7 → ℤ) -
        Finset.univ.image (![0, 1, 2, 6, 7, 9, 10] : Fin 7 → ℤ)).card := by
  decide

/-- The set `{0, 1, 3, 4, 7, 8, 9}` has 19 sums and 19 differences. -/
private theorem model_seven_0_1_3_4_7_8_9 :
    (Finset.univ.image (![0, 1, 3, 4, 7, 8, 9] : Fin 7 → ℤ) +
        Finset.univ.image (![0, 1, 3, 4, 7, 8, 9] : Fin 7 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 3, 4, 7, 8, 9] : Fin 7 → ℤ) -
        Finset.univ.image (![0, 1, 3, 4, 7, 8, 9] : Fin 7 → ℤ)).card := by
  decide

/-- The set `{0, 1, 3, 4, 8, 9, 10}` has 20 sums and 21 differences. -/
private theorem model_seven_0_1_3_4_8_9_10 :
    (Finset.univ.image (![0, 1, 3, 4, 8, 9, 10] : Fin 7 → ℤ) +
        Finset.univ.image (![0, 1, 3, 4, 8, 9, 10] : Fin 7 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 3, 4, 8, 9, 10] : Fin 7 → ℤ) -
        Finset.univ.image (![0, 1, 3, 4, 8, 9, 10] : Fin 7 → ℤ)).card := by
  decide

/-- The set `{0, 1, 4, 5, 6, 7, 8}` has 16 sums and 17 differences. -/
private theorem model_seven_0_1_4_5_6_7_8 :
    (Finset.univ.image (![0, 1, 4, 5, 6, 7, 8] : Fin 7 → ℤ) +
        Finset.univ.image (![0, 1, 4, 5, 6, 7, 8] : Fin 7 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 4, 5, 6, 7, 8] : Fin 7 → ℤ) -
        Finset.univ.image (![0, 1, 4, 5, 6, 7, 8] : Fin 7 → ℤ)).card := by
  decide

/-- The set `{0, 1, 4, 6, 7, 8, 9}` has 18 sums and 19 differences. -/
private theorem model_seven_0_1_4_6_7_8_9 :
    (Finset.univ.image (![0, 1, 4, 6, 7, 8, 9] : Fin 7 → ℤ) +
        Finset.univ.image (![0, 1, 4, 6, 7, 8, 9] : Fin 7 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 4, 6, 7, 8, 9] : Fin 7 → ℤ) -
        Finset.univ.image (![0, 1, 4, 6, 7, 8, 9] : Fin 7 → ℤ)).card := by
  decide

/-- The set `{0, 1, 5, 6, 7, 8, 9}` has 17 sums and 19 differences. -/
private theorem model_seven_0_1_5_6_7_8_9 :
    (Finset.univ.image (![0, 1, 5, 6, 7, 8, 9] : Fin 7 → ℤ) +
        Finset.univ.image (![0, 1, 5, 6, 7, 8, 9] : Fin 7 → ℤ)).card ≤
      (Finset.univ.image (![0, 1, 5, 6, 7, 8, 9] : Fin 7 → ℤ) -
        Finset.univ.image (![0, 1, 5, 6, 7, 8, 9] : Fin 7 → ℤ)).card := by
  decide

/-! ### The case trees -/

/-- Every difference $a_j - a_i$ ($i < j$) except $a_{n-1} - a_0$ is the difference of another
pair. -/
private abbrev Repeated {n : ℕ} (a : Fin (n + 1) → ℝ) : Prop :=
  ∀ i j : Fin (n + 1), i < j → (i ≠ 0 ∨ j ≠ Fin.last n) →
    ∃ u v, u < v ∧ (u ≠ i ∨ v ≠ j) ∧ a j - a i = a v - a u

/-- No real number is the sum of more than five ordered pairs of values of `a`. -/
private abbrev FewRepresentations {n : ℕ} (a : Fin n → ℝ) : Prop :=
  ∀ s : ℝ, ((Finset.univ.image a ×ˢ Finset.univ.image a).filter fun p => p.1 + p.2 = s).card ≤ 5

/-! ### Six reals -/

/-- The branch of the case tree with `a 4 - a 0 = a 5 - a 1` and `a 3 - a 0 = a 5 - a 3`. -/
private theorem case_six_3 (a : Fin 6 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (e1 : a 4 - a 0 = a 5 - a 1)
    (e2 : a 3 - a 0 = a 5 - a 3) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  -- `a 5 - a 2` is also the difference of another pair
  rcases exists_pair_six (hrep 2 5 (by decide) (by decide)) with
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 5 - a 2 = a 4 - a 1`
    -- `a 4 - a 2` is also the difference of another pair
    rcases exists_pair_six (hrep 2 4 (by decide) (by decide)) with
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
      ⟨hne, e4⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 4 - a 2 = a 2 - a 0`
      -- `a 3 - a 2` is also the difference of another pair
      rcases exists_pair_six (hrep 2 3 (by decide) (by decide)) with
        ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
        ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
        ⟨hne, e5⟩
      all_goals simp at hne
      all_goals (exfalso; linarith)
    · -- `a 4 - a 2 = a 3 - a 0`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 3, 5, 6]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 2, 3, 5, 6] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_six_0_1_2_3_5_6
    · -- `a 4 - a 2 = a 5 - a 3`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 3, 5, 6]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 2, 3, 5, 6] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_six_0_1_2_3_5_6

/-- The branch of the case tree with `a 4 - a 0 = a 5 - a 1` and `a 3 - a 0 = a 4 - a 1`. -/
private theorem case_six_2 (a : Fin 6 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (hsmall : FewRepresentations a)
    (e1 : a 4 - a 0 = a 5 - a 1)
    (e2 : a 3 - a 0 = a 4 - a 1) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  -- `a 4 - a 2` is also the difference of another pair
  rcases exists_pair_six (hrep 2 4 (by decide) (by decide)) with
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 4 - a 2 = a 2 - a 0`
    -- `a 5 - a 2` is also the difference of another pair
    rcases exists_pair_six (hrep 2 5 (by decide) (by decide)) with
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
      ⟨hne, e4⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 5 - a 2 = a 3 - a 0`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
    · -- `a 5 - a 2 = a 3 - a 1`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 3, 5, 6, 7]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 3, 5, 6, 7] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_six_0_1_3_5_6_7
    · -- `a 5 - a 2 = a 4 - a 1`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
  · -- `a 4 - a 2 = a 2 - a 1`
    -- `a 3 - a 1` is also the difference of another pair
    rcases exists_pair_six (hrep 1 3 (by decide) (by decide)) with
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
      ⟨hne, e4⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 3 - a 1 = a 2 - a 0`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 3, 4, 5, 6]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 3, 4, 5, 6] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_six_0_1_3_4_5_6
    · -- `a 3 - a 1 = a 5 - a 2`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 3, 4, 5, 6]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 3, 4, 5, 6] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_six_0_1_3_4_5_6
    · -- `a 3 - a 1 = a 5 - a 3`
      -- `a 3 - a 2` is also the difference of another pair
      rcases exists_pair_six (hrep 2 3 (by decide) (by decide)) with
        ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
        ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
        ⟨hne, e5⟩
      all_goals simp at hne
      all_goals (exfalso; linarith)
  · -- `a 4 - a 2 = a 3 - a 1`: three pairs with sum `a 0 + a 5`
    exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
      (show a 0 + a 5 = a 1 + a 4 by linarith)
      (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
  · -- `a 4 - a 2 = a 5 - a 3`
    -- `a 2 - a 1` is also the difference of another pair
    rcases exists_pair_six (hrep 1 2 (by decide) (by decide)) with
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
      ⟨hne, e4⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 2 - a 1 = a 1 - a 0`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
    · -- `a 2 - a 1 = a 3 - a 2`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
    · -- `a 2 - a 1 = a 4 - a 2`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 3, 4, 5, 6]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 3, 4, 5, 6] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_six_0_1_3_4_5_6
    · -- `a 2 - a 1 = a 5 - a 2`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 4, 5, 6, 7]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 4, 5, 6, 7] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_six_0_1_4_5_6_7
    · -- `a 2 - a 1 = a 4 - a 3`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
    · -- `a 2 - a 1 = a 5 - a 3`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 3, 4, 5, 6]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 3, 4, 5, 6] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_six_0_1_3_4_5_6
    · -- `a 2 - a 1 = a 5 - a 4`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim

/-- The branch of the case tree with `a 4 - a 0 = a 5 - a 1`. -/
private theorem case_six_1 (a : Fin 6 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (hsmall : FewRepresentations a)
    (e1 : a 4 - a 0 = a 5 - a 1) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  -- `a 3 - a 0` is also the difference of another pair
  rcases exists_pair_six (hrep 0 3 (by decide) (by decide)) with
    ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
    ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 3 - a 0 = a 4 - a 1`
    exact case_six_2 a ha hrep hsmall e1 e2
  · -- `a 3 - a 0 = a 4 - a 2`
    -- `a 5 - a 2` is also the difference of another pair
    rcases exists_pair_six (hrep 2 5 (by decide) (by decide)) with
      ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
      ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
      ⟨hne, e3⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 5 - a 2 = a 4 - a 1`
      -- `a 3 - a 1` is also the difference of another pair
      rcases exists_pair_six (hrep 1 3 (by decide) (by decide)) with
        ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
        ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
        ⟨hne, e4⟩
      all_goals simp at hne
      any_goals (exfalso; linarith)
      · -- `a 3 - a 1 = a 2 - a 0`
        -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 3, 5, 6]`
        exact card_add_le_card_sub_of_affine a ![0, 1, 2, 3, 5, 6] (a 0) (a 1 - a 0)
          (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
          model_six_0_1_2_3_5_6
      · -- `a 3 - a 1 = a 4 - a 3`
        -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 3, 5, 6]`
        exact card_add_le_card_sub_of_affine a ![0, 1, 2, 3, 5, 6] (a 0) (a 1 - a 0)
          (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
          model_six_0_1_2_3_5_6
      · -- `a 3 - a 1 = a 5 - a 3`
        -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 4, 6, 7]`
        exact card_add_le_card_sub_of_affine a ![0, 1, 2, 4, 6, 7] (a 0) (a 1 - a 0)
          (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
          model_six_0_1_2_4_6_7
  · -- `a 3 - a 0 = a 5 - a 2`: three pairs with sum `a 0 + a 5`
    exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
      (show a 0 + a 5 = a 1 + a 4 by linarith)
      (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
  · -- `a 3 - a 0 = a 4 - a 3`
    -- `a 4 - a 2` is also the difference of another pair
    rcases exists_pair_six (hrep 2 4 (by decide) (by decide)) with
      ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
      ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
      ⟨hne, e3⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 4 - a 2 = a 5 - a 3`
      -- `a 4 - a 1` is also the difference of another pair
      rcases exists_pair_six (hrep 1 4 (by decide) (by decide)) with
        ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
        ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
        ⟨hne, e4⟩
      all_goals simp at hne
      any_goals (exfalso; linarith)
      · -- `a 4 - a 1 = a 5 - a 2`
        -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 3, 6, 7]`
        exact card_add_le_card_sub_of_affine a ![0, 1, 2, 3, 6, 7] (a 0) (a 1 - a 0)
          (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
          model_six_0_1_2_3_6_7
  · -- `a 3 - a 0 = a 5 - a 3`
    exact case_six_3 a ha hrep e1 e2

/-- **6 reals in which every difference but the largest repeats.** Let
$a_0 < \dots < a_{5}$ be real numbers and $A = \{a_0, \dots, a_{5}\}$. Suppose that
every difference $a_j - a_i$ with $i < j$, except $a_{5} - a_0$, also equals $a_v - a_u$ for
another pair $u < v$, and that no real number is the sum $x + y$ of more than five
ordered pairs $(x, y) \in A \times A$. Then $|A + A| \le |A - A|$. -/
public theorem card_add_le_card_sub_of_repeated_six (a : Fin 6 → ℝ) (ha : StrictMono a)
    (hrep : ∀ i j : Fin 6, i < j → (i ≠ 0 ∨ j ≠ Fin.last 5) →
      ∃ u v, u < v ∧ (u ≠ i ∨ v ≠ j) ∧ a j - a i = a v - a u)
    (hsmall : ∀ s : ℝ, ((Finset.univ.image a ×ˢ Finset.univ.image a).filter
      fun p => p.1 + p.2 = s).card ≤ 5) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  -- `a 4 - a 0` is also the difference of another pair
  rcases exists_pair_six (hrep 0 4 (by decide) (by decide)) with
    ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ |
    ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 4 - a 0 = a 5 - a 1`
    exact case_six_1 a ha hrep hsmall e1
  · -- `a 4 - a 0 = a 5 - a 2`
    -- `a 5 - a 1` is also the difference of another pair
    rcases exists_pair_six (hrep 1 5 (by decide) (by decide)) with
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩
    all_goals simp at hne
    all_goals (exfalso; linarith)
  · -- `a 4 - a 0 = a 5 - a 3`
    -- `a 5 - a 1` is also the difference of another pair
    rcases exists_pair_six (hrep 1 5 (by decide) (by decide)) with
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩
    all_goals simp at hne
    all_goals (exfalso; linarith)
  · -- `a 4 - a 0 = a 5 - a 4`
    -- `a 5 - a 1` is also the difference of another pair
    rcases exists_pair_six (hrep 1 5 (by decide) (by decide)) with
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩
    all_goals simp at hne
    all_goals (exfalso; linarith)

/-! ### Seven reals -/

/-- The branch of the case tree with `a 5 - a 0 = a 6 - a 1`, `a 4 - a 0 = a 6 - a 4` and
`a 6 - a 2 = a 5 - a 1`. -/
private theorem case_seven_12 (a : Fin 7 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (e1 : a 5 - a 0 = a 6 - a 1)
    (e2 : a 4 - a 0 = a 6 - a 4)
    (e3 : a 6 - a 2 = a 5 - a 1) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 6 - a 3` is also the difference of another pair
  rcases exists_pair_seven (hrep 3 6 (by decide) (by decide)) with
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 6 - a 3 = a 5 - a 2`
    -- `a 4 - a 2` is also the difference of another pair
    rcases exists_pair_seven (hrep 2 4 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 4 - a 2 = a 2 - a 0`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 3, 4, 7, 8]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 2, 3, 4, 7, 8] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_2_3_4_7_8
    · -- `a 4 - a 2 = a 3 - a 0`
      -- `a 5 - a 3` is also the difference of another pair
      rcases exists_pair_seven (hrep 3 5 (by decide) (by decide)) with
        ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ |
        ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ |
        ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩
      all_goals simp at hne
      all_goals (exfalso; linarith)
    · -- `a 4 - a 2 = a 3 - a 1`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 3, 4, 7, 8]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 2, 3, 4, 7, 8] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_2_3_4_7_8

/-- The branch of the case tree with `a 5 - a 0 = a 6 - a 1` and `a 4 - a 0 = a 6 - a 4`. -/
private theorem case_seven_11 (a : Fin 7 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (e1 : a 5 - a 0 = a 6 - a 1)
    (e2 : a 4 - a 0 = a 6 - a 4) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 6 - a 2` is also the difference of another pair
  rcases exists_pair_seven (hrep 2 6 (by decide) (by decide)) with
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 6 - a 2 = a 5 - a 1`
    exact case_seven_12 a ha hrep e1 e2 e3

/-- The branch of the case tree with `a 5 - a 0 = a 6 - a 1` and `a 4 - a 0 = a 5 - a 4`. -/
private theorem case_seven_10 (a : Fin 7 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (e1 : a 5 - a 0 = a 6 - a 1)
    (e2 : a 4 - a 0 = a 5 - a 4) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 6 - a 2` is also the difference of another pair
  rcases exists_pair_seven (hrep 2 6 (by decide) (by decide)) with
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 6 - a 2 = a 5 - a 1`
    -- `a 5 - a 3` is also the difference of another pair
    rcases exists_pair_seven (hrep 3 5 (by decide) (by decide)) with
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 5 - a 3 = a 6 - a 4`
      -- `a 5 - a 2` is also the difference of another pair
      rcases exists_pair_seven (hrep 2 5 (by decide) (by decide)) with
        ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
        ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
        ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
      all_goals simp at hne
      any_goals (exfalso; linarith)
      · -- `a 5 - a 2 = a 6 - a 3`
        -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 3, 4, 8, 9]`
        exact card_add_le_card_sub_of_affine a ![0, 1, 2, 3, 4, 8, 9] (a 0) (a 1 - a 0)
          (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
          model_seven_0_1_2_3_4_8_9

/-- The branch of the case tree with `a 5 - a 0 = a 6 - a 1` and `a 4 - a 0 = a 5 - a 3`. -/
private theorem case_seven_9 (a : Fin 7 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (e1 : a 5 - a 0 = a 6 - a 1)
    (e2 : a 4 - a 0 = a 5 - a 3) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 6 - a 2` is also the difference of another pair
  rcases exists_pair_seven (hrep 2 6 (by decide) (by decide)) with
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 6 - a 2 = a 5 - a 1`
    -- `a 6 - a 3` is also the difference of another pair
    rcases exists_pair_seven (hrep 3 6 (by decide) (by decide)) with
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
      ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 6 - a 3 = a 5 - a 2`
      -- `a 4 - a 1` is also the difference of another pair
      rcases exists_pair_seven (hrep 1 4 (by decide) (by decide)) with
        ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
        ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
        ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
      all_goals simp at hne
      any_goals (exfalso; linarith)
      · -- `a 4 - a 1 = a 3 - a 0`
        -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 3, 4, 7, 8]`
        exact card_add_le_card_sub_of_affine a ![0, 1, 2, 3, 4, 7, 8] (a 0) (a 1 - a 0)
          (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
          model_seven_0_1_2_3_4_7_8
      · -- `a 4 - a 1 = a 5 - a 4`
        -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 3, 4, 7, 8]`
        exact card_add_le_card_sub_of_affine a ![0, 1, 2, 3, 4, 7, 8] (a 0) (a 1 - a 0)
          (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
          model_seven_0_1_2_3_4_7_8
      · -- `a 4 - a 1 = a 6 - a 4`
        -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 3, 5, 8, 9]`
        exact card_add_le_card_sub_of_affine a ![0, 1, 2, 3, 5, 8, 9] (a 0) (a 1 - a 0)
          (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
          model_seven_0_1_2_3_5_8_9

/-- The branch of the case tree with `a 5 - a 0 = a 6 - a 1`, `a 4 - a 0 = a 5 - a 2` and
`a 6 - a 2 = a 5 - a 1`. -/
private theorem case_seven_8 (a : Fin 7 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (hsmall : FewRepresentations a)
    (e1 : a 5 - a 0 = a 6 - a 1)
    (e2 : a 4 - a 0 = a 5 - a 2)
    (e3 : a 6 - a 2 = a 5 - a 1) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 3 - a 1` is also the difference of another pair
  rcases exists_pair_seven (hrep 1 3 (by decide) (by decide)) with
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 3 - a 1 = a 2 - a 0`: three pairs with sum `a 0 + a 6`
    exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 3, 4] (by decide)
      (show a 0 + a 6 = a 1 + a 5 by linarith)
      (show a 0 + a 6 = a 3 + a 4 by linarith)).elim
  · -- `a 3 - a 1 = a 4 - a 2`
    -- `a 3 - a 2` is also the difference of another pair
    rcases exists_pair_seven (hrep 2 3 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 3 - a 2 = a 1 - a 0`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 3, 4] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 3 + a 4 by linarith)).elim
    · -- `a 3 - a 2 = a 2 - a 0`: three pairs with sum `a 1 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![1, 6, 2, 5, 3, 4] (by decide)
        (show a 1 + a 6 = a 2 + a 5 by linarith)
        (show a 1 + a 6 = a 3 + a 4 by linarith)).elim
    · -- `a 3 - a 2 = a 2 - a 1`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 3, 4] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 3 + a 4 by linarith)).elim
    · -- `a 3 - a 2 = a 4 - a 3`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 3, 4] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 3 + a 4 by linarith)).elim
    · -- `a 3 - a 2 = a 5 - a 3`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 5, 6, 8, 9]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 2, 5, 6, 8, 9] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_2_5_6_8_9
    · -- `a 3 - a 2 = a 6 - a 3`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 6, 7, 9, 10]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 2, 6, 7, 9, 10] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_2_6_7_9_10
    · -- `a 3 - a 2 = a 5 - a 4`: three pairs with sum `a 1 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![1, 6, 2, 5, 3, 4] (by decide)
        (show a 1 + a 6 = a 2 + a 5 by linarith)
        (show a 1 + a 6 = a 3 + a 4 by linarith)).elim
    · -- `a 3 - a 2 = a 6 - a 4`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 5, 6, 8, 9]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 2, 5, 6, 8, 9] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_2_5_6_8_9
    · -- `a 3 - a 2 = a 6 - a 5`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 3, 4] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 3 + a 4 by linarith)).elim
  · -- `a 3 - a 1 = a 4 - a 3`
    -- `a 3 - a 0` is also the difference of another pair
    rcases exists_pair_seven (hrep 0 3 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 3 - a 0 = a 4 - a 2`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 3, 4] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 3 + a 4 by linarith)).elim
    · -- `a 3 - a 0 = a 6 - a 4`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 3, 4] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 3 + a 4 by linarith)).elim
  · -- `a 3 - a 1 = a 5 - a 3`
    -- `a 4 - a 1` is also the difference of another pair
    rcases exists_pair_seven (hrep 1 4 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 4 - a 1 = a 3 - a 0`: three pairs with sum `a 1 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![1, 6, 2, 5, 3, 4] (by decide)
        (show a 1 + a 6 = a 2 + a 5 by linarith)
        (show a 1 + a 6 = a 3 + a 4 by linarith)).elim
    · -- `a 4 - a 1 = a 6 - a 3`: three pairs with sum `a 1 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![1, 6, 2, 5, 3, 4] (by decide)
        (show a 1 + a 6 = a 2 + a 5 by linarith)
        (show a 1 + a 6 = a 3 + a 4 by linarith)).elim
    · -- `a 4 - a 1 = a 6 - a 4`
      -- `a 3 - a 2` is also the difference of another pair
      rcases exists_pair_seven (hrep 2 3 (by decide) (by decide)) with
        ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ |
        ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ |
        ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩
      all_goals simp at hne
      all_goals (exfalso; linarith)
  · -- `a 3 - a 1 = a 6 - a 3`
    -- `a 4 - a 1` is also the difference of another pair
    rcases exists_pair_seven (hrep 1 4 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 4 - a 1 = a 3 - a 0`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 2, 5, 6, 8, 9]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 2, 5, 6, 8, 9] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_2_5_6_8_9
  · -- `a 3 - a 1 = a 5 - a 4`: three pairs with sum `a 0 + a 6`
    exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 3, 4] (by decide)
      (show a 0 + a 6 = a 1 + a 5 by linarith)
      (show a 0 + a 6 = a 3 + a 4 by linarith)).elim
  · -- `a 3 - a 1 = a 6 - a 4`: three pairs with sum `a 1 + a 6`
    exact (false_of_three_pairs ha.injective hsmall ![1, 6, 2, 5, 3, 4] (by decide)
      (show a 1 + a 6 = a 2 + a 5 by linarith)
      (show a 1 + a 6 = a 3 + a 4 by linarith)).elim

/-- The branch of the case tree with `a 5 - a 0 = a 6 - a 1` and `a 4 - a 0 = a 5 - a 2`. -/
private theorem case_seven_7 (a : Fin 7 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (hsmall : FewRepresentations a)
    (e1 : a 5 - a 0 = a 6 - a 1)
    (e2 : a 4 - a 0 = a 5 - a 2) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 6 - a 2` is also the difference of another pair
  rcases exists_pair_seven (hrep 2 6 (by decide) (by decide)) with
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 6 - a 2 = a 5 - a 1`
    exact case_seven_8 a ha hrep hsmall e1 e2 e3

/-- The branch of the case tree with `a 5 - a 0 = a 6 - a 1`, `a 4 - a 0 = a 5 - a 1` and
`a 5 - a 2 = a 6 - a 4`. -/
private theorem case_seven_6 (a : Fin 7 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (hsmall : FewRepresentations a)
    (e1 : a 5 - a 0 = a 6 - a 1)
    (e2 : a 4 - a 0 = a 5 - a 1)
    (e3 : a 5 - a 2 = a 6 - a 4) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 3 - a 0` is also the difference of another pair
  rcases exists_pair_seven (hrep 0 3 (by decide) (by decide)) with
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 3 - a 0 = a 5 - a 2`: three pairs with sum `a 0 + a 5`
    exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
      (show a 0 + a 5 = a 1 + a 4 by linarith)
      (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
  · -- `a 3 - a 0 = a 6 - a 2`: three pairs with sum `a 0 + a 6`
    exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 3] (by decide)
      (show a 0 + a 6 = a 1 + a 5 by linarith)
      (show a 0 + a 6 = a 2 + a 3 by linarith)).elim
  · -- `a 3 - a 0 = a 5 - a 3`
    -- `a 6 - a 2` is also the difference of another pair
    rcases exists_pair_seven (hrep 2 6 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    all_goals (exfalso; linarith)
  · -- `a 3 - a 0 = a 6 - a 3`
    -- `a 6 - a 2` is also the difference of another pair
    rcases exists_pair_seven (hrep 2 6 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 6 - a 2 = a 4 - a 0`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 4] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 2 + a 4 by linarith)).elim
    · -- `a 6 - a 2 = a 5 - a 1`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 4] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 2 + a 4 by linarith)).elim
  · -- `a 3 - a 0 = a 6 - a 4`: three pairs with sum `a 0 + a 5`
    exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
      (show a 0 + a 5 = a 1 + a 4 by linarith)
      (show a 0 + a 5 = a 2 + a 3 by linarith)).elim

/-- The branch of the case tree with `a 5 - a 0 = a 6 - a 1`, `a 4 - a 0 = a 5 - a 1` and
`a 5 - a 2 = a 6 - a 3`. -/
private theorem case_seven_5 (a : Fin 7 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (hsmall : FewRepresentations a)
    (e1 : a 5 - a 0 = a 6 - a 1)
    (e2 : a 4 - a 0 = a 5 - a 1)
    (e3 : a 5 - a 2 = a 6 - a 3) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 4 - a 1` is also the difference of another pair
  rcases exists_pair_seven (hrep 1 4 (by decide) (by decide)) with
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 4 - a 1 = a 3 - a 0`
    -- `a 2 - a 1` is also the difference of another pair
    rcases exists_pair_seven (hrep 1 2 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 2 - a 1 = a 1 - a 0`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
    · -- `a 2 - a 1 = a 3 - a 2`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
    · -- `a 2 - a 1 = a 4 - a 2`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 3] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 2 + a 3 by linarith)).elim
    · -- `a 2 - a 1 = a 5 - a 2`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 4, 5, 6, 7, 8]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 4, 5, 6, 7, 8] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_4_5_6_7_8
    · -- `a 2 - a 1 = a 6 - a 2`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 5, 6, 7, 8, 9]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 5, 6, 7, 8, 9] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_5_6_7_8_9
    · -- `a 2 - a 1 = a 4 - a 3`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
    · -- `a 2 - a 1 = a 5 - a 3`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 3] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 2 + a 3 by linarith)).elim
    · -- `a 2 - a 1 = a 6 - a 3`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 4, 5, 6, 7, 8]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 4, 5, 6, 7, 8] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_4_5_6_7_8
    · -- `a 2 - a 1 = a 5 - a 4`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
    · -- `a 2 - a 1 = a 6 - a 4`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 3] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 2 + a 3 by linarith)).elim
    · -- `a 2 - a 1 = a 6 - a 5`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
  · -- `a 4 - a 1 = a 5 - a 2`: three pairs with sum `a 0 + a 6`
    exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 4] (by decide)
      (show a 0 + a 6 = a 1 + a 5 by linarith)
      (show a 0 + a 6 = a 2 + a 4 by linarith)).elim
  · -- `a 4 - a 1 = a 6 - a 2`
    -- `a 3 - a 0` is also the difference of another pair
    rcases exists_pair_seven (hrep 0 3 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 3 - a 0 = a 4 - a 1`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 3] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 2 + a 3 by linarith)).elim
    · -- `a 3 - a 0 = a 4 - a 2`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 3, 4, 7, 8, 9]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 3, 4, 7, 8, 9] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_3_4_7_8_9
    · -- `a 3 - a 0 = a 5 - a 2`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
    · -- `a 3 - a 0 = a 6 - a 2`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 3] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 2 + a 3 by linarith)).elim
    · -- `a 3 - a 0 = a 4 - a 3`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 3, 4, 8, 9, 10]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 3, 4, 8, 9, 10] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_3_4_8_9_10
    · -- `a 3 - a 0 = a 5 - a 3`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 3, 4, 7, 8, 9]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 3, 4, 7, 8, 9] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_3_4_7_8_9
    · -- `a 3 - a 0 = a 6 - a 3`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
  · -- `a 4 - a 1 = a 6 - a 3`: three pairs with sum `a 0 + a 6`
    exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 4] (by decide)
      (show a 0 + a 6 = a 1 + a 5 by linarith)
      (show a 0 + a 6 = a 2 + a 4 by linarith)).elim
  · -- `a 4 - a 1 = a 6 - a 4`
    -- `a 3 - a 0` is also the difference of another pair
    rcases exists_pair_seven (hrep 0 3 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 3 - a 0 = a 5 - a 2`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
    · -- `a 3 - a 0 = a 6 - a 3`: three pairs with sum `a 0 + a 5`
      exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
        (show a 0 + a 5 = a 1 + a 4 by linarith)
        (show a 0 + a 5 = a 2 + a 3 by linarith)).elim

/-- The branch of the case tree with `a 5 - a 0 = a 6 - a 1`, `a 4 - a 0 = a 5 - a 1` and
`a 5 - a 2 = a 2 - a 1`. -/
private theorem case_seven_4 (a : Fin 7 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (e1 : a 5 - a 0 = a 6 - a 1)
    (e2 : a 4 - a 0 = a 5 - a 1)
    (e3 : a 5 - a 2 = a 2 - a 1) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 3 - a 0` is also the difference of another pair
  rcases exists_pair_seven (hrep 0 3 (by decide) (by decide)) with
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 3 - a 0 = a 4 - a 1`
    -- `a 3 - a 1` is also the difference of another pair
    rcases exists_pair_seven (hrep 1 3 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 3 - a 1 = a 2 - a 0`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 4, 5, 6, 7, 8]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 4, 5, 6, 7, 8] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_4_5_6_7_8
    · -- `a 3 - a 1 = a 6 - a 2`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 4, 5, 6, 7, 8]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 4, 5, 6, 7, 8] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_4_5_6_7_8
    · -- `a 3 - a 1 = a 6 - a 3`
      -- `a 3 - a 2` is also the difference of another pair
      rcases exists_pair_seven (hrep 2 3 (by decide) (by decide)) with
        ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ |
        ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ |
        ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩ | ⟨hne, e6⟩
      all_goals simp at hne
      all_goals (exfalso; linarith)

/-- The branch of the case tree with `a 5 - a 0 = a 6 - a 1`, `a 4 - a 0 = a 5 - a 1` and
`a 5 - a 2 = a 2 - a 0`. -/
private theorem case_seven_3 (a : Fin 7 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (hsmall : FewRepresentations a)
    (e1 : a 5 - a 0 = a 6 - a 1)
    (e2 : a 4 - a 0 = a 5 - a 1)
    (e3 : a 5 - a 2 = a 2 - a 0) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 3 - a 0` is also the difference of another pair
  rcases exists_pair_seven (hrep 0 3 (by decide) (by decide)) with
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ |
    ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩ | ⟨hne, e4⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 3 - a 0 = a 4 - a 1`
    -- `a 6 - a 2` is also the difference of another pair
    rcases exists_pair_seven (hrep 2 6 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 6 - a 2 = a 3 - a 0`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 3] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 2 + a 3 by linarith)).elim
    · -- `a 6 - a 2 = a 3 - a 1`
      -- rigid: `a i = a 0 + (a 1 - a 0) * m i` with `m = ![0, 1, 4, 6, 7, 8, 9]`
      exact card_add_le_card_sub_of_affine a ![0, 1, 4, 6, 7, 8, 9] (a 0) (a 1 - a 0)
        (by linarith) (fun i => by fin_cases i <;> simp <;> linarith)
        model_seven_0_1_4_6_7_8_9
    · -- `a 6 - a 2 = a 4 - a 1`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 3] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 2 + a 3 by linarith)).elim
  · -- `a 3 - a 0 = a 6 - a 2`: three pairs with sum `a 0 + a 6`
    exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 3] (by decide)
      (show a 0 + a 6 = a 1 + a 5 by linarith)
      (show a 0 + a 6 = a 2 + a 3 by linarith)).elim
  · -- `a 3 - a 0 = a 6 - a 3`
    -- `a 3 - a 2` is also the difference of another pair
    rcases exists_pair_seven (hrep 2 3 (by decide) (by decide)) with
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ |
      ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩ | ⟨hne, e5⟩
    all_goals simp at hne
    any_goals (exfalso; linarith)
    · -- `a 3 - a 2 = a 4 - a 3`: three pairs with sum `a 0 + a 6`
      exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 4] (by decide)
        (show a 0 + a 6 = a 1 + a 5 by linarith)
        (show a 0 + a 6 = a 2 + a 4 by linarith)).elim
  · -- `a 3 - a 0 = a 6 - a 4`: three pairs with sum `a 0 + a 6`
    exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 3, 4] (by decide)
      (show a 0 + a 6 = a 1 + a 5 by linarith)
      (show a 0 + a 6 = a 3 + a 4 by linarith)).elim

/-- The branch of the case tree with `a 5 - a 0 = a 6 - a 1` and `a 4 - a 0 = a 5 - a 1`. -/
private theorem case_seven_2 (a : Fin 7 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (hsmall : FewRepresentations a)
    (e1 : a 5 - a 0 = a 6 - a 1)
    (e2 : a 4 - a 0 = a 5 - a 1) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 5 - a 2` is also the difference of another pair
  rcases exists_pair_seven (hrep 2 5 (by decide) (by decide)) with
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ |
    ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩ | ⟨hne, e3⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 5 - a 2 = a 2 - a 0`
    exact case_seven_3 a ha hrep hsmall e1 e2 e3
  · -- `a 5 - a 2 = a 3 - a 0`: three pairs with sum `a 0 + a 5`
    exact (false_of_three_pairs ha.injective hsmall ![0, 5, 1, 4, 2, 3] (by decide)
      (show a 0 + a 5 = a 1 + a 4 by linarith)
      (show a 0 + a 5 = a 2 + a 3 by linarith)).elim
  · -- `a 5 - a 2 = a 2 - a 1`
    exact case_seven_4 a ha hrep e1 e2 e3
  · -- `a 5 - a 2 = a 3 - a 1`: three pairs with sum `a 0 + a 6`
    exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 3] (by decide)
      (show a 0 + a 6 = a 1 + a 5 by linarith)
      (show a 0 + a 6 = a 2 + a 3 by linarith)).elim
  · -- `a 5 - a 2 = a 4 - a 1`: three pairs with sum `a 0 + a 6`
    exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 4] (by decide)
      (show a 0 + a 6 = a 1 + a 5 by linarith)
      (show a 0 + a 6 = a 2 + a 4 by linarith)).elim
  · -- `a 5 - a 2 = a 6 - a 3`
    exact case_seven_5 a ha hrep hsmall e1 e2 e3
  · -- `a 5 - a 2 = a 6 - a 4`
    exact case_seven_6 a ha hrep hsmall e1 e2 e3

/-- The branch of the case tree with `a 5 - a 0 = a 6 - a 1`. -/
private theorem case_seven_1 (a : Fin 7 → ℝ) (ha : StrictMono a) (hrep : Repeated a)
    (hsmall : FewRepresentations a)
    (e1 : a 5 - a 0 = a 6 - a 1) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 4 - a 0` is also the difference of another pair
  rcases exists_pair_seven (hrep 0 4 (by decide) (by decide)) with
    ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
    ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
    ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 4 - a 0 = a 5 - a 1`
    exact case_seven_2 a ha hrep hsmall e1 e2
  · -- `a 4 - a 0 = a 5 - a 2`
    exact case_seven_7 a ha hrep hsmall e1 e2
  · -- `a 4 - a 0 = a 6 - a 2`: three pairs with sum `a 0 + a 6`
    exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 2, 4] (by decide)
      (show a 0 + a 6 = a 1 + a 5 by linarith)
      (show a 0 + a 6 = a 2 + a 4 by linarith)).elim
  · -- `a 4 - a 0 = a 5 - a 3`
    exact case_seven_9 a ha hrep e1 e2
  · -- `a 4 - a 0 = a 6 - a 3`: three pairs with sum `a 0 + a 6`
    exact (false_of_three_pairs ha.injective hsmall ![0, 6, 1, 5, 3, 4] (by decide)
      (show a 0 + a 6 = a 1 + a 5 by linarith)
      (show a 0 + a 6 = a 3 + a 4 by linarith)).elim
  · -- `a 4 - a 0 = a 5 - a 4`
    exact case_seven_10 a ha hrep e1 e2
  · -- `a 4 - a 0 = a 6 - a 4`
    exact case_seven_11 a ha hrep e1 e2

/-- **7 reals in which every difference but the largest repeats.** Let
$a_0 < \dots < a_{6}$ be real numbers and $A = \{a_0, \dots, a_{6}\}$. Suppose that
every difference $a_j - a_i$ with $i < j$, except $a_{6} - a_0$, also equals $a_v - a_u$ for
another pair $u < v$, and that no real number is the sum $x + y$ of more than five
ordered pairs $(x, y) \in A \times A$. Then $|A + A| \le |A - A|$. -/
public theorem card_add_le_card_sub_of_repeated_seven (a : Fin 7 → ℝ) (ha : StrictMono a)
    (hrep : ∀ i j : Fin 7, i < j → (i ≠ 0 ∨ j ≠ Fin.last 6) →
      ∃ u v, u < v ∧ (u ≠ i ∨ v ≠ j) ∧ a j - a i = a v - a u)
    (hsmall : ∀ s : ℝ, ((Finset.univ.image a ×ˢ Finset.univ.image a).filter
      fun p => p.1 + p.2 = s).card ≤ 5) :
    (Finset.univ.image a + Finset.univ.image a).card ≤
      (Finset.univ.image a - Finset.univ.image a).card := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have h34 : a 3 < a 4 := ha (by decide)
  have h45 : a 4 < a 5 := ha (by decide)
  have h56 : a 5 < a 6 := ha (by decide)
  -- `a 5 - a 0` is also the difference of another pair
  rcases exists_pair_seven (hrep 0 5 (by decide) (by decide)) with
    ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ |
    ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ |
    ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩ | ⟨hne, e1⟩
  all_goals simp at hne
  any_goals (exfalso; linarith)
  · -- `a 5 - a 0 = a 6 - a 1`
    exact case_seven_1 a ha hrep hsmall e1
  · -- `a 5 - a 0 = a 6 - a 2`
    -- `a 6 - a 1` is also the difference of another pair
    rcases exists_pair_seven (hrep 1 6 (by decide) (by decide)) with
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩
    all_goals simp at hne
    all_goals (exfalso; linarith)
  · -- `a 5 - a 0 = a 6 - a 3`
    -- `a 6 - a 1` is also the difference of another pair
    rcases exists_pair_seven (hrep 1 6 (by decide) (by decide)) with
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩
    all_goals simp at hne
    all_goals (exfalso; linarith)
  · -- `a 5 - a 0 = a 6 - a 4`
    -- `a 6 - a 1` is also the difference of another pair
    rcases exists_pair_seven (hrep 1 6 (by decide) (by decide)) with
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩
    all_goals simp at hne
    all_goals (exfalso; linarith)
  · -- `a 5 - a 0 = a 6 - a 5`
    -- `a 6 - a 1` is also the difference of another pair
    rcases exists_pair_seven (hrep 1 6 (by decide) (by decide)) with
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ |
      ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩ | ⟨hne, e2⟩
    all_goals simp at hne
    all_goals (exfalso; linarith)

end AdditiveCombinatorics.SmallSumDominantSets
