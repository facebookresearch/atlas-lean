/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
public import MathlibExt.GameTheory.FairDivision.EnvyCycleElimination
import Mathlib.Tactic.Linarith

/-!
# One-half EFX allocations for subadditive valuations

With monotone subadditive valuations, a complete `1/2`-EFX allocation exists
(`exists_isComplete_isApproxEFX_half`). The proof follows Plaut and Roughgarden's algorithm. The
goods are given one at a time, each to an agent nobody envies. When this makes another agent `i`
violate `1/2`-EFX towards the recipient, `i`'s bundle returns to the pool and `i` takes the single
good instead.

## Main results

* `exists_isComplete_isApproxEFX_half`: one-half EFX exists for subadditive valuations.

## Implementation notes

The process runs on the library's partial allocations `γ → Option ι`
(`MathlibExt.GameTheory.FairDivision.EnvyCycleElimination`), and the result is read off as a
`PartialAllocation`. Before a good is given, bundles are rotated along envy cycles until some agent
is unenvied (`exists_clears`). A rotation keeps `1/2`-EFX and lowers no agent's own value
(`Cycle.value_le`). Then:
* if the recipient keeps the good, the sum of the agents' values for their own bundles does not
  drop, and the pool shrinks;
* otherwise subadditivity gives the violating agent more value for the single good than for its
  bundle, as in the source's inequalities (1)–(3), and the sum strictly increases.

There are finitely many partial allocations, and each step reaches one that is larger in the
lexicographic order by that sum and then by the pool, a smaller pool counting as larger. So the
process stops, with every good allocated. The sum alone need not grow at every step, and the pool
can grow in the second case, so neither is a measure on its own.

## References

* B. Plaut and T. Roughgarden, *Almost envy-freeness with general valuations*, SIAM Journal on
  Discrete Mathematics 34(2) (2020); numbering of arXiv:1707.04769v3 (the version read),
  <https://arxiv.org/abs/1707.04769>: §6, Lemma 6.1, Algorithm 3 and Theorem 6.1.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.HalfEFXSubadditive

open Finset
open scoped NNReal
open MathlibExt.GameTheory.FairDivision.Indivisible (bundle)
open MathlibExt.GameTheory.FairDivision.EnvyCycleElimination
open MathlibExt.GameTheory.FairDivision.PartialEFXAllocation

section Process

variable {ι γ : Type*} [Fintype γ] [DecidableEq ι] [DecidableEq γ]

omit [DecidableEq γ] in
private theorem mem_bundle' {κ : Type*} [DecidableEq κ] (A : γ → κ) (k : κ) (g : γ) :
    g ∈ bundle A k ↔ A g = k := by
  simp [Indivisible.bundle]

-- One-half EFX for a partial allocation `A : γ → Option ι` and real valuations `u`, in the form
-- `u i (X j \ {g}) ≤ 2 u i (X i)`.
private def IsHalfEFX (u : ι → Finset γ → ℝ) (A : γ → Option ι) : Prop :=
  ∀ i j, ∀ g ∈ bundle A (some j), u i ((bundle A (some j)).erase g) ≤ 2 * u i (bundle A (some i))

-- A rotation along an envy cycle keeps one-half EFX: it permutes the bundles and weakly raises
-- every agent's own value.
private theorem isHalfEFX_reassign {u : ι → Finset γ → ℝ} {A : γ → Option ι} (c : Cycle u A)
    (h : IsHalfEFX u A) : IsHalfEFX u (reassign A c.donor) := by
  intro i j g hg
  rw [bundle_reassign] at hg ⊢
  have := h i (c.donor j) g hg
  linarith [c.value_le i]

-- Clearing keeps one-half EFX and weakly raises every agent's own value.
private theorem clears_isHalfEFX_value_le {u : ι → Finset γ → ℝ} {A B : γ → Option ι} {n : ℕ}
    (h : Clears u A B n) :
    (IsHalfEFX u A → IsHalfEFX u B) ∧ ∀ i, u i (bundle A (some i)) ≤ u i (bundle B (some i)) := by
  induction h with
  | stopped A _ => exact ⟨id, fun _ => le_rfl⟩
  | @rotate A B n _ c _ ih =>
    exact ⟨fun hA => ih.1 (isHalfEFX_reassign c hA), fun i => (c.value_le i).trans (ih.2 i)⟩

end Process

section Main

variable {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]

-- The sum of the agents' values for their own bundles.
private noncomputable def welfare (u : ι → Finset γ → ℝ) (A : γ → Option ι) : ℝ :=
  ∑ i, u i (bundle A (some i))

-- The number of unallocated goods.
private def poolCard (A : γ → Option ι) : ℕ := #{g | A g = none}

-- `A'` is better than `A`: its welfare is larger, or equal with a smaller pool.
private def Better (u : ι → Finset γ → ℝ) (A' A : γ → Option ι) : Prop :=
  welfare u A < welfare u A' ∨ (welfare u A = welfare u A' ∧ poolCard A' < poolCard A)

omit [DecidableEq γ] in
-- There are finitely many partial allocations, so there is no infinite chain of better ones.
private theorem better_wellFounded (u : ι → Finset γ → ℝ) : WellFounded (Better u) := by
  have : IsTrans (γ → Option ι) (Better u) := ⟨fun a b c hab hbc => by
    unfold Better at *
    rcases hab with h | ⟨h1, h2⟩ <;> rcases hbc with h' | ⟨h1', h2'⟩
    · exact Or.inl (h'.trans h)
    · exact Or.inl (h1' ▸ h)
    · exact Or.inl (h1 ▸ h')
    · exact Or.inr ⟨h1'.trans h1, h2.trans h2'⟩⟩
  have : Std.Irrefl (Better u) := ⟨fun a h => by
    unfold Better at h
    rcases h with h | ⟨-, h⟩ <;> exact lt_irrefl _ h⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

variable {u : ι → Finset γ → ℝ}

omit [Fintype ι] in
-- Giving an unallocated good weakly raises every agent's own value.
private theorem value_le_give (hmono : ∀ i, Monotone (u i)) {B : γ → Option ι} {g : γ}
    (hg : B g = none) (j k : ι) :
    u k (bundle B (some k)) ≤ u k (bundle (give B g j) (some k)) := by
  by_cases hjk : j = k
  · subst hjk
    rw [bundle_give_self B g j hg]
    exact hmono j (subset_insert _ _)
  · rw [bundle_give_of_ne B g hg hjk]

omit [Fintype ι] [DecidableEq ι] in
-- Giving an unallocated good removes it from the pool.
private theorem poolCard_give_lt {B : γ → Option ι} {g : γ} (hg : B g = none) (j : ι) :
    poolCard (give B g j) < poolCard B := by
  unfold poolCard
  refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [mem_filter, mem_univ, true_and, give_apply] at hx ⊢
    split_ifs at hx with hxg
    exact hx
  · have := h (by simp [hg] : g ∈ ({x | B x = none} : Finset γ))
    simp [give_apply] at this

variable [Nonempty ι]

-- The step of the existence proof: from a one-half EFX partial allocation with an unallocated
-- good, a better one-half EFX partial allocation exists.
private theorem exists_better (hmono : ∀ i, Monotone (u i)) (hnonneg : ∀ i S, 0 ≤ u i S)
    (hempty : ∀ i, u i ∅ = 0) (hsub : ∀ i S T, u i (S ∪ T) ≤ u i S + u i T)
    {A : γ → Option ι} (hA : IsHalfEFX u A) {g : γ} (hg : A g = none) :
    ∃ A', IsHalfEFX u A' ∧ Better u A' A := by
  obtain ⟨B, n, hc⟩ := exists_clears u A
  obtain ⟨⟨j, hj⟩, hpool, -, -⟩ := hc.spec
  obtain ⟨hB, hval⟩ := clears_isHalfEFX_value_le hc
  have hB := hB hA
  have hgB : B g = none := (hpool g).2 hg
  have hwAB : welfare u A ≤ welfare u B := sum_le_sum fun i _ => hval i
  have hpAB : poolCard B = poolCard A := by
    unfold poolCard
    congr 1
    ext x
    simp [hpool x]
  have hwBC : welfare u B ≤ welfare u (give B g j) :=
    sum_le_sum fun k _ => value_le_give hmono hgB j k
  by_cases hC : IsHalfEFX u (give B g j)
  · -- The good stays with `j`: the welfare does not drop and the pool shrinks.
    refine ⟨give B g j, hC, ?_⟩
    rcases (hwAB.trans hwBC).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hpAB ▸ poolCard_give_lt hgB j⟩
  · -- Some agent `i` violates one-half EFX: it must be towards `j`, and `i ≠ j`.
    simp only [IsHalfEFX, not_forall, not_le, exists_prop] at hC
    obtain ⟨i, k, h, hh, hlt⟩ := hC
    have hkj : k = j := by
      by_contra hkj
      rw [bundle_give_of_ne B g hgB (Ne.symm hkj)] at hh hlt
      have := hB i k h hh
      linarith [value_le_give hmono hgB j i]
    subst hkj
    have hik : i ≠ k := by
      rintro rfl
      have h1 := hmono i (erase_subset h (bundle (give B g i) (some i)))
      linarith [hnonneg i (bundle (give B g i) (some i))]
    rw [bundle_give_of_ne B g hgB (Ne.symm hik)] at hlt
    -- Subadditivity: `i`'s value for the single good exceeds its value for its bundle.
    have hkey : u i (bundle B (some i)) < u i {g} := by
      have h1 :
          u i ((bundle (give B g k) (some k)).erase h) ≤ u i (insert g (bundle B (some k))) := by
        rw [← bundle_give_self B g k hgB]
        exact hmono i (erase_subset _ _)
      have h2 : u i (insert g (bundle B (some k))) ≤ u i {g} + u i (bundle B (some k)) := by
        rw [insert_eq]
        exact hsub i _ _
      have h3 : u i (bundle B (some k)) ≤ u i (bundle B (some i)) := isSource_iff.1 hj i
      linarith
    -- Return `i`'s bundle to the pool and give `i` the single good.
    let D : γ → Option ι := fun x => if x = g then some i else if B x = some i then none else B x
    have hDi : bundle D (some i) = {g} := by
      ext x
      simp only [mem_bundle', mem_singleton, D]
      split_ifs with h1 h2 <;> simp_all
    have hDk : ∀ l, l ≠ i → bundle D (some l) = bundle B (some l) := by
      intro l hl
      ext x
      simp only [mem_bundle', D]
      split_ifs with h1 h2
      · subst h1
        simp [hgB, Ne.symm hl]
      · simp [h2, Ne.symm hl]
      · rfl
    have hD : IsHalfEFX u D := by
      intro a b x hx
      by_cases hb : b = i
      · subst hb
        rw [hDi] at hx ⊢
        rw [mem_singleton] at hx
        subst hx
        rw [erase_singleton, hempty]
        exact mul_nonneg zero_le_two (hnonneg _ _)
      · rw [hDk b hb] at hx ⊢
        have := hB a b x hx
        by_cases ha : a = i
        · subst ha
          rw [hDi]
          linarith
        · rw [hDk a ha]
          exact this
    refine ⟨D, hD, Or.inl (hwAB.trans_lt ?_)⟩
    refine sum_lt_sum (fun l _ => ?_) ⟨i, mem_univ _, by rw [hDi]; exact hkey⟩
    by_cases hl : l = i
    · subst hl
      rw [hDi]
      exact hkey.le
    · rw [hDk l hl]

end Main

-- From any one-half EFX partial allocation, a complete one is reached.
private theorem exists_complete {ι γ : Type*} [Finite ι] [Nonempty ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] {u : ι → Finset γ → ℝ} (hmono : ∀ i, Monotone (u i))
    (hnonneg : ∀ i S, 0 ≤ u i S) (hempty : ∀ i, u i ∅ = 0)
    (hsub : ∀ i S T, u i (S ∪ T) ≤ u i S + u i T) :
    ∀ A : γ → Option ι, IsHalfEFX u A → ∃ B, IsHalfEFX u B ∧ ∀ g, B g ≠ none := by
  have : Fintype ι := Fintype.ofFinite ι
  intro A
  induction A using (better_wellFounded u).induction with
  | _ A ih =>
    intro hA
    by_cases hfull : ∀ g, A g ≠ none
    · exact ⟨A, hA, hfull⟩
    · simp only [ne_eq, not_forall, not_not] at hfull
      obtain ⟨g, hg⟩ := hfull
      obtain ⟨A', hA', hbetter⟩ := exists_better hmono hnonneg hempty hsub hA hg
      exact ih A' hbetter hA'

/-! ### One-half EFX for subadditive valuations -/

/-- **One-half EFX exists for subadditive valuations.** Let finitely many agents each have a
monotone subadditive valuation of a finite set of goods, with $v_i(S \cup T) \le v_i(S) + v_i(T)$.
Then a complete $\tfrac12$-EFX allocation exists: an allocation $X$ of all the goods with
$v_i(X_i) \ge \tfrac12\, v_i(X_j \setminus \{g\})$ for all agents $i, j$ and goods $g \in X_j$.

Here there is at least one agent, and the valuations are nonnegative and monotone with value $0$
at the empty bundle (`ValuationProfile`).

Source's version: Plaut and Roughgarden prove that their Algorithm 3 terminates with such an
allocation, for subadditive valuations, normalized at the empty bundle and monotone.

Source: B. Plaut and T. Roughgarden, *Almost envy-freeness with general valuations*, SIAM Journal
on Discrete Mathematics 34(2) (2020); numbering of arXiv:1707.04769v3 (the version read),
<https://arxiv.org/abs/1707.04769>: §6, Lemma 6.1, Algorithm 3 and Theorem 6.1 (pp. 22–24). -/
theorem exists_isComplete_isApproxEFX_half {ι γ : Type*} [Fintype ι] [Nonempty ι] [Fintype γ]
    [DecidableEq γ] (v : ValuationProfile ι γ)
    (hsub : ∀ i S T, v.val i (S ∪ T) ≤ v.val i S + v.val i T) :
    ∃ X : PartialAllocation ι γ, IsComplete X ∧ IsApproxEFX v X (1 / 2) := by
  classical
  set u : ι → Finset γ → ℝ := fun i S => (v.val i S : ℝ) with hu
  have hmono : ∀ i, Monotone (u i) := fun i S T h => NNReal.coe_le_coe.2 (v.property.1 i h)
  have hnonneg : ∀ i S, 0 ≤ u i S := fun i S => (v.val i S).coe_nonneg
  have hempty : ∀ i, u i ∅ = 0 := fun i => by simp [hu, v.property.2 i]
  have hsub' : ∀ i S T, u i (S ∪ T) ≤ u i S + u i T := fun i S T => by
    simp only [hu]
    exact_mod_cast hsub i S T
  have h0 : IsHalfEFX u (fun _ : γ => (none : Option ι)) := by
    intro i j g hg
    simp [mem_bundle'] at hg
  obtain ⟨B, hB, hfull⟩ := exists_complete hmono hnonneg hempty hsub' _ h0
  refine ⟨⟨fun i => bundle B (some i), fun i j hij => ?_⟩, ?_, ?_⟩
  · change Disjoint (bundle B (some i)) (bundle B (some j))
    rw [Finset.disjoint_left]
    intro x hi hj
    rw [mem_bundle'] at hi hj
    rw [hi] at hj
    exact hij (Option.some_injective _ hj)
  · change Finset.univ \ Finset.univ.biUnion (fun i => bundle B (some i)) = ∅
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro x _
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hfull x)
    exact mem_biUnion.2 ⟨i, mem_univ _, (mem_bundle' _ _ _).2 hi⟩
  · refine ⟨by norm_num, by norm_num, fun i j g hg => ?_⟩
    have := hB i j g hg
    rw [← NNReal.coe_le_coe]
    push_cast
    simp only [hu] at this
    linarith

end MathlibExt.GameTheory.FairDivision.HalfEFXSubadditive
