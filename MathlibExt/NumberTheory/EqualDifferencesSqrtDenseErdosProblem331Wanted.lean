/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Equal differences in square-root dense sets (Erdős Problem 331)

Erdős Problem 331: let `A, B ⊆ ℕ` with `|A ∩ {1, …, N}| ≫ N^{1/2}` and `|B ∩ {1, …, N}| ≫ N^{1/2}`
for all large `N`. Are there infinitely many solutions of `a₁ - a₂ = b₁ - b₂ ≠ 0` with `a_i ∈ A`,
`b_i ∈ B`?
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.NumberTheory.EqualDifferencesSqrtDenseErdosProblem331Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #331, https://www.erdosproblems.com/331 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006826 (`EP-331`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`≫ N^{1/2}` is `≥ c N^{1/2}` for some `c > 0` and all large `N`. Compared with the
formal-conjectures statement `ErdosProblems/331.lean` (equivalent, with the growth written as
`IsBigO`; no code imported).
-/

open Filter

/-- `|A ∩ {1, …, N}| ≫ N^{1/2}` for all large `N`. -/
def HasSqrtGrowth (A : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * Real.sqrt N ≤ (A ∩ Set.Icc 1 N).ncard

/-- The solutions `(a₁, a₂, b₁, b₂) ∈ A × A × B × B` of `a₁ - a₂ = b₁ - b₂ ≠ 0`. -/
def equalDifferenceSolutions (A B : Set ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {q | q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ B ∧ q.2.2.2 ∈ B ∧ q.1 ≠ q.2.1 ∧
    (q.1 : ℤ) - q.2.1 = (q.2.2.1 : ℤ) - q.2.2.2}

/-- Erdős Problem 331: if `|A ∩ [1, N]|, |B ∩ [1, N]| ≫ N^{1/2}` for all large `N`, then
`a₁ - a₂ = b₁ - b₂ ≠ 0` has infinitely many solutions with `a_i ∈ A`, `b_i ∈ B`. -/
def infinitelyManyEqualDifferences : Prop :=
  ∀ A B : Set ℕ, HasSqrtGrowth A → HasSqrtGrowth B → (equalDifferenceSolutions A B).Infinite

/-- `spreadBits n` moves the binary digits of `n` to the even places: `spreadBits n = ∑ᵢ nᵢ 4ⁱ`
where `n = ∑ᵢ nᵢ 2ⁱ` with `nᵢ ∈ {0, 1}`. It satisfies
`spreadBits n = n % 2 + 4 * spreadBits (n / 2)`, so `spreadBits 5 = 17` (`101₂ ↦ 10001₂`). -/
def spreadBits (n : ℕ) : ℕ :=
  if n = 0 then 0 else n % 2 + 4 * spreadBits (n / 2)
termination_by n
decreasing_by omega

theorem spreadBits_eq (n : ℕ) : spreadBits n = n % 2 + 4 * spreadBits (n / 2) := by
  by_cases h : n = 0
  · subst h; simp [spreadBits]
  · rw [spreadBits]; simp [h]

theorem spreadBits_zero : spreadBits 0 = 0 := by simp [spreadBits]

/-- Unique representation: if
`spreadBits s₁ + 2 * spreadBits t₁ = spreadBits s₂ + 2 * spreadBits t₂` then `s₁ = s₂` and
`t₁ = t₂`. This is the statement that every integer is the sum of one element of
each of Ruzsa's two sets in at most one way: the digits of the two summands occupy disjoint places,
so no carries occur. The proof peels off the lowest two binary places, which are
`s % 2 + 2 * (t % 2) < 4`, and applies induction to `s / 2` and `t / 2`. -/
theorem spreadBits_add_two_mul_inj : ∀ n s₁ t₁ s₂ t₂ : ℕ, s₁ + t₁ + s₂ + t₂ = n →
    spreadBits s₁ + 2 * spreadBits t₁ = spreadBits s₂ + 2 * spreadBits t₂ →
      s₁ = s₂ ∧ t₁ = t₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s₁ t₁ s₂ t₂ hn h
    by_cases h0 : n = 0
    · omega
    · rw [spreadBits_eq s₁, spreadBits_eq t₁, spreadBits_eq s₂, spreadBits_eq t₂] at h
      have h3 : spreadBits (s₁ / 2) + 2 * spreadBits (t₁ / 2) =
          spreadBits (s₂ / 2) + 2 * spreadBits (t₂ / 2) := by omega
      obtain ⟨h4, h5⟩ := ih (s₁ / 2 + t₁ / 2 + s₂ / 2 + t₂ / 2) (by omega) _ _ _ _ rfl h3
      omega

theorem spreadBits_injective : Function.Injective spreadBits := fun a b h =>
  (spreadBits_add_two_mul_inj _ a 0 b 0 rfl (by simpa [spreadBits_zero] using h)).1

/-- `spreadBits n ≤ n ^ 2`: `∑ᵢ nᵢ 4ⁱ ≤ (∑ᵢ nᵢ 2ⁱ) ^ 2`. -/
theorem spreadBits_le_sq (n : ℕ) : spreadBits n ≤ n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [spreadBits_zero]
    · rw [spreadBits_eq]
      have := ih (n / 2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one n with hr | hr
      · have hn : n = 2 * (n / 2) := by omega
        rw [hr]
        generalize n / 2 = q at *
        subst hn
        nlinarith
      · have hn : n = 2 * (n / 2) + 1 := by omega
        rw [hr]
        generalize n / 2 = q at *
        subst hn
        have e : (2 * q + 1) ^ 2 = 4 * q ^ 2 + 4 * q + 1 := by ring
        rw [e]
        omega

theorem one_le_spreadBits {n : ℕ} (hn : 1 ≤ n) : 1 ≤ spreadBits n := by
  rcases Nat.eq_zero_or_pos (spreadBits n) with h | h
  · exact absurd (spreadBits_injective (h.trans spreadBits_zero.symm)) (by omega)
  · exact h

/-- Ruzsa's set `A`: the integers `spreadBits n`, whose binary digits are `0` at the odd places and
`n`'s digits at the even places. -/
def evenPlaceNumbers : Set ℕ := Set.range spreadBits

/-- Ruzsa's set `B`: twice the elements of `evenPlaceNumbers`, whose binary digits are `0` at the
even places and `n`'s digits at the odd places. -/
def oddPlaceNumbers : Set ℕ := Set.range fun n => 2 * spreadBits n

private theorem quarter_sqrt_le {N s : ℕ} (hs : 1 ≤ s) (h : N < 2 * (s + 1) ^ 2) :
    (1 / 4 : ℝ) * Real.sqrt N ≤ s := by
  have h1 : (N : ℝ) ≤ (4 * s) ^ 2 := by
    exact_mod_cast (by nlinarith : N ≤ (4 * s) ^ 2)
  have h2 : Real.sqrt N ≤ 4 * s := (Real.sqrt_le_left (by positivity)).2 h1
  linarith

private theorem le_ncard_even (N : ℕ) :
    Nat.sqrt N ≤ (evenPlaceNumbers ∩ Set.Icc 1 N).ncard := by
  have hsub : ((Finset.Icc 1 (Nat.sqrt N)).image spreadBits : Set ℕ) ⊆
      evenPlaceNumbers ∩ Set.Icc 1 N := by
    intro x hx
    simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc] at hx
    obtain ⟨n, ⟨hn1, hn2⟩, rfl⟩ := hx
    refine ⟨⟨n, rfl⟩, one_le_spreadBits hn1, ?_⟩
    calc spreadBits n ≤ n ^ 2 := spreadBits_le_sq n
      _ ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left hn2 2
      _ ≤ N := Nat.sqrt_le' N
  calc Nat.sqrt N = ((Finset.Icc 1 (Nat.sqrt N)).image spreadBits).card := by
        rw [Finset.card_image_of_injective _ spreadBits_injective]; simp
    _ = (((Finset.Icc 1 (Nat.sqrt N)).image spreadBits : Finset ℕ) : Set ℕ).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub ((Set.finite_Icc 1 N).subset Set.inter_subset_right)

private theorem le_ncard_odd (N : ℕ) :
    Nat.sqrt (N / 2) ≤ (oddPlaceNumbers ∩ Set.Icc 1 N).ncard := by
  have hsub : ((Finset.Icc 1 (Nat.sqrt (N / 2))).image fun n => 2 * spreadBits n : Set ℕ) ⊆
      oddPlaceNumbers ∩ Set.Icc 1 N := by
    intro x hx
    simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc] at hx
    obtain ⟨n, ⟨hn1, hn2⟩, rfl⟩ := hx
    have h1 := one_le_spreadBits hn1
    refine ⟨⟨n, rfl⟩, by omega, ?_⟩
    have h2 : spreadBits n ≤ N / 2 :=
      calc spreadBits n ≤ n ^ 2 := spreadBits_le_sq n
        _ ≤ (Nat.sqrt (N / 2)) ^ 2 := Nat.pow_le_pow_left hn2 2
        _ ≤ N / 2 := Nat.sqrt_le' _
    omega
  have hinj : Function.Injective fun n => 2 * spreadBits n := fun a b h =>
    spreadBits_injective (by simpa using h)
  calc Nat.sqrt (N / 2) =
        ((Finset.Icc 1 (Nat.sqrt (N / 2))).image fun n => 2 * spreadBits n).card := by
        rw [Finset.card_image_of_injective _ hinj]; simp
    _ = (((Finset.Icc 1 (Nat.sqrt (N / 2))).image fun n => 2 * spreadBits n : Finset ℕ) :
          Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub ((Set.finite_Icc 1 N).subset Set.inter_subset_right)

/-- `evenPlaceNumbers` has square-root growth: it contains `spreadBits n` for `1 ≤ n ≤ ⌊√N⌋`,
since `spreadBits n ≤ n ^ 2`. -/
theorem hasSqrtGrowth_evenPlaceNumbers : HasSqrtGrowth evenPlaceNumbers := by
  refine ⟨1 / 4, by norm_num, Filter.eventually_atTop.2 ⟨4, fun N hN => ?_⟩⟩
  have hs : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.2 (by omega)
  have hlt : N < 2 * (Nat.sqrt N + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' N
    nlinarith
  calc (1 / 4 : ℝ) * Real.sqrt N ≤ Nat.sqrt N := quarter_sqrt_le hs hlt
    _ ≤ _ := by exact_mod_cast le_ncard_even N

/-- `oddPlaceNumbers` has square-root growth: it contains `2 * spreadBits n` for
`1 ≤ n ≤ ⌊√(N / 2)⌋`. -/
theorem hasSqrtGrowth_oddPlaceNumbers : HasSqrtGrowth oddPlaceNumbers := by
  refine ⟨1 / 4, by norm_num, Filter.eventually_atTop.2 ⟨4, fun N hN => ?_⟩⟩
  have hs : 1 ≤ Nat.sqrt (N / 2) := Nat.sqrt_pos.2 (by omega)
  have hlt : N < 2 * (Nat.sqrt (N / 2) + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt' (N / 2)
    rw [Nat.succ_eq_add_one] at h
    generalize (Nat.sqrt (N / 2) + 1) ^ 2 = X at *
    omega
  calc (1 / 4 : ℝ) * Real.sqrt N ≤ Nat.sqrt (N / 2) := quarter_sqrt_le hs hlt
    _ ≤ _ := by exact_mod_cast le_ncard_odd N

/-- The equation `a₁ - a₂ = b₁ - b₂ ≠ 0` has no solution with `a_i ∈ evenPlaceNumbers` and
`b_i ∈ oddPlaceNumbers`: it gives `a₁ + b₂ = a₂ + b₁`, and then `a₁ = a₂` by unique
representation (`spreadBits_add_two_mul_inj`), a contradiction. -/
theorem equalDifferenceSolutions_even_odd :
    equalDifferenceSolutions evenPlaceNumbers oddPlaceNumbers = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
  obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, hne, hd⟩ := hq
  have hsum : spreadBits s₁ + 2 * spreadBits t₂ = spreadBits s₂ + 2 * spreadBits t₁ := by
    simp only at hs₁ hs₂ ht₁ ht₂
    omega
  exact hne (by rw [← hs₁, ← hs₂, (spreadBits_add_two_mul_inj _ _ _ _ _ rfl hsum).1])

/--
Ruzsa's even- and odd-place sets both have square-root growth but have no common nonzero difference.
Thus the lower-bound version of Erdős Problem 331 has a negative answer. Here `evenPlaceNumbers`
(the values of `spreadBits`) and `oddPlaceNumbers` (twice those values) both satisfy `HasSqrtGrowth`
(`hasSqrtGrowth_evenPlaceNumbers`, `hasSqrtGrowth_oddPlaceNumbers`), and
`equalDifferenceSolutions evenPlaceNumbers oddPlaceNumbers` is empty
(`equalDifferenceSolutions_even_odd`): `a₁ - a₂ = b₁ - b₂` gives `a₁ + b₂ = a₂ + b₁`, and a sum
`a + b` determines `a` and `b` (`spreadBits_add_two_mul_inj`), so `a₁ = a₂`. Hence the solution set
is not infinite. Not proved here: that every integer is some `a + b` (only the uniqueness of the
representation is proved, which is all the argument uses), that the two sets have order `√N` (only
the lower bound that `HasSqrtGrowth` asks for), and any statement about `Nat.digits`: "binary digits
in even or odd places" describes `spreadBits`, which is defined by its recursion. Source: T. F.
Bloom, Erdős Problems, Problem #331, https://www.erdosproblems.com/331; resolution: I. Z. Ruzsa,
counterexample recorded on erdosproblems.com/331: `A` the integers whose binary digits are nonzero
only in even places, `B` the same with odd places; the site records that both grow like `N^{1/2}`
and that each `n ≥ 1` has exactly one representation `n = a + b`.
-/
theorem infinitelyManyEqualDifferences_refuted : ¬ infinitelyManyEqualDifferences := fun h => by
  have := h _ _ hasSqrtGrowth_evenPlaceNumbers hasSqrtGrowth_oddPlaceNumbers
  rw [equalDifferenceSolutions_even_odd] at this
  exact Set.not_infinite.2 Set.finite_empty this

end MathlibExt.NumberTheory.EqualDifferencesSqrtDenseErdosProblem331Wanted
