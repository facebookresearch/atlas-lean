/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValueAxioms
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.ShapleyValue Finset

namespace MathlibExtTest.GameTheory.ShapleyValueAxioms

/-! ### A dummy with nonzero standalone worth is not a null player -/

/-- A signed additive game on two players: player `0` alone is worth `3`, player `1` alone is
worth `−1`, and the grand coalition is worth `2`. -/
noncomputable def signedGame : CoopGame (Fin 2) :=
  (3 : ℝ) • unanimity {0} + (-1 : ℝ) • unanimity {1}

open scoped Classical in
theorem signedGame_charFun (S : Set (Fin 2)) :
    signedGame.charFun S =
      (if (0 : Fin 2) ∈ S then 3 else 0) + (if (1 : Fin 2) ∈ S then -1 else 0) := by
  simp only [signedGame, charFun_add, charFun_smul]
  rw [unanimity_charFun (by simp), unanimity_charFun (by simp)]
  simp [mul_ite]

example : signedGame.charFun {0} = 3 ∧ signedGame.charFun {1} = -1 ∧
    signedGame.charFun Set.univ = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [signedGame_charFun]

/-- Both players of the signed additive game are dummies. -/
theorem signedGame_isDummy (i : Fin 2) : IsDummy signedGame i := by
  intro S hS
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · by_cases h1 : (1 : Fin 2) ∈ S <;> simp [signedGame_charFun, Set.mem_insert_iff, hS, h10, h1]
  · by_cases h0 : (0 : Fin 2) ∈ S <;>
      simp [signedGame_charFun, Set.mem_insert_iff, hS, h10.symm, h0]

/-- Player `1` is a dummy with standalone worth `−1`, so it is not a null player. -/
example : IsDummy signedGame 1 ∧ ¬ IsNullPlayer signedGame 1 := by
  refine ⟨signedGame_isDummy 1, fun h => ?_⟩
  have := h.charFun_singleton
  norm_num [signedGame_charFun] at this

/-- Shapley's formula pays each dummy its standalone worth, here `3` and `−1`, which do not
vanish. -/
example : shapleyFormula signedGame 0 = 3 ∧ shapleyFormula signedGame 1 = -1 := by
  rw [shapleyFormula_of_isDummy (signedGame_isDummy 0),
    shapleyFormula_of_isDummy (signedGame_isDummy 1)]
  constructor <;> norm_num [signedGame_charFun]

/-- A truly null player: in `3 • u_{0}`, player `1` is null, hence a dummy of standalone worth
`0`, and receives `0`. -/
example : IsNullPlayer ((3 : ℝ) • unanimity ({0} : Finset (Fin 2))) 1 ∧
    IsDummy ((3 : ℝ) • unanimity ({0} : Finset (Fin 2))) 1 ∧
    shapleyFormula ((3 : ℝ) • unanimity ({0} : Finset (Fin 2))) 1 = 0 := by
  have h : IsNullPlayer ((3 : ℝ) • unanimity ({0} : Finset (Fin 2))) 1 :=
    (unanimity_null_of_not_mem (by simp) (by simp)).smul 3
  exact ⟨h, h.isDummy, shapleyFormula_satisfiesNullPlayerAxiom _ _ h⟩

/-! ### Unanimity coefficients of Osborne and Rubinstein's Example 294.3 -/

/-- Osborne and Rubinstein (1994), Example 294.3: a seller (player `0`) and two buyers. The
coalitions containing the seller and at least one buyer are worth `1`, all others `0`. It is
written in the unanimity basis, with a negative coefficient on the grand coalition. -/
noncomputable def market : CoopGame (Fin 3) :=
  unanimity {0, 1} + unanimity {0, 2} + (-1 : ℝ) • unanimity univ

open scoped Classical in
theorem market_charFun (S : Set (Fin 3)) :
    market.charFun S = (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then 1 else 0) +
      (if (0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 1 else 0) -
      (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 1 else 0) := by
  have huniv : ((univ : Finset (Fin 3)) : Set (Fin 3)) = {0, 1, 2} := by
    ext x; fin_cases x <;> simp
  simp only [market, charFun_add, charFun_smul]
  rw [unanimity_charFun (by simp), unanimity_charFun (by simp), unanimity_charFun (by decide),
    huniv]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff, mul_ite, mul_one, mul_zero]
  split_ifs <;> norm_num

/-- The worths are those of Example 294.3. -/
example : market.charFun Set.univ = 1 ∧ market.charFun {0, 1} = 1 ∧ market.charFun {0, 2} = 1 ∧
    market.charFun {1, 2} = 0 ∧ market.charFun {0} = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [market_charFun]

/-- The Möbius coefficients (unanimity coefficients) of the market game: `1` at `{0, 1}` and
`{0, 2}`, `−1` at the grand coalition, `0` at a singleton and at `{1, 2}`. -/
theorem market_mobiusCoeff (R : Finset (Fin 3)) :
    mobiusCoeff market R =
      (if R = {0, 1} then 1 else 0) + (if R = {0, 2} then 1 else 0) - (if R = univ then 1 else 0) := by
  rw [market, mobiusCoeff_add, mobiusCoeff_add, mobiusCoeff_smul,
    mobiusCoeff_unanimity (by decide), mobiusCoeff_unanimity (by decide),
    mobiusCoeff_unanimity (by decide)]
  ring

example : mobiusCoeff market univ = -1 ∧ mobiusCoeff market {0, 1} = 1 ∧
    mobiusCoeff market {1, 2} = 0 ∧ mobiusCoeff market {1} = 0 := by
  simp only [market_mobiusCoeff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (config := { decide := true })

/-- The empty coalition is not a basis index: its coefficient is `0` and its unanimity game is
the zero game. -/
example : mobiusCoeff market ∅ = 0 ∧ unanimity (∅ : Finset (Fin 3)) = 0 :=
  ⟨mobiusCoeff_empty market, unanimity_zero⟩

/-- The coefficients of the unanimity expansion are unique, so any expansion of the market game
has coefficient `−1` at the grand coalition. -/
example {β : Finset (Fin 3) → ℝ}
    (h : market = ∑ T ∈ univ.powerset.filter (fun T => T ≠ ∅), β T • unanimity T) :
    β univ = -1 := by
  rw [mobiusCoeff_unique h (by decide), market_mobiusCoeff]
  simp (config := { decide := true })

/-- The Shapley value of the market game is `(2/3, 1/6, 1/6)` (Osborne and Rubinstein 1994,
Example 294.3), read off its unanimity coefficients. -/
theorem shapleyFormula_market : shapleyFormula market = ![2 / 3, 1 / 6, 1 / 6] := by
  funext i
  rw [market, map_add, map_add, map_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
    shapleyFormula_unanimity (by decide), shapleyFormula_unanimity (by decide),
    shapleyFormula_unanimity (by decide)]
  fin_cases i <;> norm_num (config := { decide := true })

/-- Forced shares with a negative coefficient: any efficient, symmetric, dummy-respecting payoff
for `−2 • u_{0, 1}` gives `−1` to each of players `0` and `1`, and `0` to player `2`. -/
example (x : Fin 3 → ℝ)
    (heff : ∑ j, x j = ((-2 : ℝ) • unanimity ({0, 1} : Finset (Fin 3))).charFun Set.univ)
    (hsym : ∀ j k, AreInterchangeable ((-2 : ℝ) • unanimity ({0, 1} : Finset (Fin 3))) j k →
      x j = x k)
    (hdum : ∀ j, IsDummy ((-2 : ℝ) • unanimity ({0, 1} : Finset (Fin 3))) j →
      x j = ((-2 : ℝ) • unanimity ({0, 1} : Finset (Fin 3))).charFun {j}) :
    x = ![-1, -1, 0] := by
  funext i
  rw [eq_ite_of_smul_unanimity (by decide) (-2) heff hsym hdum i]
  fin_cases i <;> norm_num (config := { decide := true })

/-! ### A nonzero game on `ℕ` whose Möbius coefficients all vanish -/

open scoped Classical in
/-- On the infinite player set `ℕ`, the game worth `1` on the grand coalition and `0` on every
other coalition. -/
noncomputable def grandOnly : CoopGame ℕ where
  charFun S := if S = Set.univ then 1 else 0
  empty := by simp [Set.empty_ne_univ]

/-- Every finite coalition of `ℕ` is worth `0` in `grandOnly`, so every Möbius coefficient of
`grandOnly` vanishes. -/
theorem mobiusCoeff_grandOnly (T : Finset ℕ) : mobiusCoeff grandOnly T = 0 := by
  unfold mobiusCoeff
  refine sum_eq_zero fun R _ => ?_
  have hR : (R : Set ℕ) ≠ Set.univ := fun h => Set.infinite_univ (h ▸ R.finite_toSet)
  simp [grandOnly, hR]

/-- The coefficient is defined for any player set, but `grandOnly` is a nonzero game all of whose
coefficients vanish, so they do not determine it; `game_expansion` and `mobiusCoeff_unique` are
stated for a finite player set. -/
example : grandOnly ≠ 0 ∧ ∀ T : Finset ℕ, mobiusCoeff grandOnly T = 0 := by
  refine ⟨fun h => ?_, mobiusCoeff_grandOnly⟩
  have h1 := congrArg (fun v : CoopGame ℕ => v.charFun Set.univ) h
  simp [grandOnly, charFun_zero] at h1

/-! ### The characterization and the necessity of efficiency -/

/-- Exact shape of Proposition 293.1: uniqueness among efficient additive maps. -/
example {Player : Type*} [Fintype Player] :
    ∃! ψ : CoopGame Player → Player → ℝ,
      (∀ v, ∑ i, ψ v i = v.charFun Set.univ) ∧
      (∀ v i j, AreInterchangeable v i j → ψ v i = ψ v j) ∧
      (∀ v i, IsDummy v i → ψ v i = v.charFun {i}) ∧
      (∀ v w, ψ (v + w) = ψ v + ψ w) :=
  shapley_additive_characterization

/-- The random-order form of Proposition 293.1, at its exact type. -/
example {Player : Type*} [DecidableEq Player] [Fintype Player] {ψ : CoopGame Player → Player → ℝ}
    (heff : ∀ v, ∑ i, ψ v i = v.charFun Set.univ)
    (hsym : ∀ v i j, AreInterchangeable v i j → ψ v i = ψ v j)
    (hdum : ∀ v i, IsDummy v i → ψ v i = v.charFun {i})
    (hadd : ∀ v w, ψ (v + w) = ψ v + ψ w) (v : CoopGame Player) (i : Player) :
    ψ v i =
      (∑ e : Fin (Fintype.card Player) ≃ Player,
        let P := univ.filter fun j => e.symm j < e.symm i
        v.charFun ↑(insert i P) - v.charFun ↑P) / (Fintype.card Player).factorial :=
  eq_average_marginal_of_additive heff hsym hdum hadd v i

/-- The standalone rule pays each player its own worth `v({i})`. -/
noncomputable def standaloneRule {Player : Type*} (v : CoopGame Player) (i : Player) : ℝ :=
  v.charFun {i}

/-- The standalone rule is additive, pays dummies their standalone worth and pays
interchangeable players equally. -/
theorem standaloneRule_axioms {Player : Type*} :
    (∀ v (i j : Player), AreInterchangeable v i j → standaloneRule v i = standaloneRule v j) ∧
    (∀ v (i : Player), IsDummy v i → standaloneRule v i = v.charFun {i}) ∧
    (∀ v w : CoopGame Player, standaloneRule (v + w) = standaloneRule v + standaloneRule w) := by
  refine ⟨fun v i j h => ?_, fun _ _ _ => rfl, fun _ _ => rfl⟩
  have := h ∅ (Set.notMem_empty i) (Set.notMem_empty j)
  simpa [standaloneRule, v.empty] using this

/-- **Efficiency is indispensable.** The standalone rule satisfies SYM, DUM and ADD, but it is
not efficient, so it is not Shapley's formula: in the unanimity game of the two players it pays
nothing while the grand coalition is worth `1`. -/
example : ¬ (∀ v : CoopGame (Fin 2), ∑ i, standaloneRule v i = v.charFun Set.univ) ∧
    (fun v => standaloneRule v) ≠ fun v : CoopGame (Fin 2) => shapleyFormula v := by
  have hne : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  have hval : ∑ i, standaloneRule (unanimity (univ : Finset (Fin 2))) i = 0 := by
    simp only [standaloneRule, unanimity_charFun hne]
    simp
  have hN : (unanimity (univ : Finset (Fin 2))).charFun Set.univ = 1 := by
    simp [unanimity_charFun hne]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h (unanimity univ)
    rw [hval, hN] at this
    norm_num at this
  · have := congrArg (fun ψ => ∑ i, ψ (unanimity (univ : Finset (Fin 2))) i) h
    simp only at this
    rw [hval, shapleyFormula_isEfficient, hN] at this
    norm_num at this

/-- The zero rule is symmetric, additive and gives nothing to null players, but violates DUM:
the dummy `0` of the signed additive game has standalone worth `3`. -/
example : ¬ (∀ (v : CoopGame (Fin 2)) i, IsDummy v i → (0 : ℝ) = v.charFun {i}) := by
  intro h
  have := h signedGame 0 (signedGame_isDummy 0)
  norm_num [signedGame_charFun] at this

/-! ### Cohesive games -/

/-- A sum of unanimity games is cohesive. -/
theorem cohesive_pair :
    IsCohesive (unanimity ({0, 1} : Finset (Fin 3)) + unanimity ({0, 2} : Finset (Fin 3))) := by
  have h := (isCohesive_smul_unanimity ({0, 1} : Finset (Fin 3)) zero_le_one).add
    (isCohesive_smul_unanimity ({0, 2} : Finset (Fin 3)) zero_le_one)
  simpa only [one_smul] using h

/-- Cohesive games are not closed under negation: `−u_N` on two players violates cohesiveness at
the partition into singletons. -/
example : ¬ IsCohesive ((-1 : ℝ) • unanimity (univ : Finset (Fin 2))) := by
  intro h
  have hne : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  have := h.sum_charFun_singleton_le
  simp only [charFun_smul, unanimity_charFun hne] at this
  norm_num [Fin.sum_univ_two] at this

/-- The cohesive form of Proposition 293.1 pins down a map that satisfies the axioms only on
cohesive games. -/
example {ψ : CoopGame (Fin 3) → Fin 3 → ℝ}
    (heff : ∀ v, IsCohesive v → ∑ i, ψ v i = v.charFun Set.univ)
    (hsym : ∀ v, IsCohesive v → ∀ i j, AreInterchangeable v i j → ψ v i = ψ v j)
    (hdum : ∀ v, IsCohesive v → ∀ i, IsDummy v i → ψ v i = v.charFun {i})
    (hadd : ∀ v w, IsCohesive v → IsCohesive w → ψ (v + w) = ψ v + ψ w) :
    ψ (unanimity {0, 1} + unanimity {0, 2}) =
      shapleyFormula (unanimity {0, 1} + unanimity {0, 2}) :=
  eq_shapleyFormula_of_additive_on_cohesive heff hsym hdum hadd cohesive_pair

/-- The market game is cohesive although its dividend at the grand coalition is `−1`: only the
part of a partition that contains the seller can be worth anything, and it is worth at most
`1 = v(N)`. -/
theorem market_isCohesive : IsCohesive market := by
  intro P
  have hval : ∀ S : Finset (Fin 3),
      market.charFun ↑S ≤ if (0 : Fin 3) ∈ S then 1 else 0 := by
    intro S
    rw [market_charFun]
    simp only [Finset.mem_coe]
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2]
  have hN : market.charFun Set.univ = 1 := by norm_num [market_charFun]
  have hle : #(P.parts.filter fun S => (0 : Fin 3) ∈ S) ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      P.eq_of_mem_parts (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  calc ∑ S ∈ P.parts, market.charFun ↑S
      ≤ ∑ S ∈ P.parts, (if (0 : Fin 3) ∈ S then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun S _ => hval S
    _ = (#(P.parts.filter fun S => (0 : Fin 3) ∈ S) : ℝ) := by rw [Finset.sum_boole]
    _ ≤ 1 := by exact_mod_cast hle
    _ = market.charFun Set.univ := hN.symm

/-- **The cohesive form of Proposition 293.1 on a game with a negative dividend.** A map that
satisfies efficiency, SYM, DUM and additivity only on cohesive games, and is unconstrained on
every other game, pays `(2/3, 1/6, 1/6)` in the market game of Example 294.3. That game is
cohesive, but its unanimity expansion `u_{0,1} + u_{0,2} − u_N` has the non-cohesive term
`−u_N`, so the proof cannot evaluate the map on that term. -/
theorem cohesive_axioms_market_value {ψ : CoopGame (Fin 3) → Fin 3 → ℝ}
    (heff : ∀ v, IsCohesive v → ∑ i, ψ v i = v.charFun Set.univ)
    (hsym : ∀ v, IsCohesive v → ∀ i j, AreInterchangeable v i j → ψ v i = ψ v j)
    (hdum : ∀ v, IsCohesive v → ∀ i, IsDummy v i → ψ v i = v.charFun {i})
    (hadd : ∀ v w, IsCohesive v → IsCohesive w → ψ (v + w) = ψ v + ψ w) :
    mobiusCoeff market univ = -1 ∧ ψ market = ![2 / 3, 1 / 6, 1 / 6] := by
  refine ⟨?_, ?_⟩
  · rw [market_mobiusCoeff]
    simp (config := { decide := true })
  · rw [eq_shapleyFormula_of_additive_on_cohesive heff hsym hdum hadd market_isCohesive,
      shapleyFormula_market]

/-- The negated grand-coalition unanimity game in the market expansion is not cohesive, so the
cohesive axioms say nothing about it. -/
theorem neg_unanimity_univ_not_isCohesive :
    ¬ IsCohesive ((-1 : ℝ) • unanimity (univ : Finset (Fin 3))) := by
  intro h
  have hne : (univ : Finset (Fin 3)) ≠ ∅ := by decide
  have := h.sum_charFun_singleton_le
  have hsing : ∀ i : Fin 3, ¬ ∀ y : Fin 3, y = i := fun i h => by
    fin_cases i
    · exact absurd (h 1) (by decide)
    · exact absurd (h 0) (by decide)
    · exact absurd (h 0) (by decide)
  simp only [charFun_smul, unanimity_charFun hne] at this
  norm_num [Fin.sum_univ_three, hsing] at this

/-- The unanimity games of the nonempty coalitions are linearly independent. -/
example : LinearIndependent ℝ
    (fun T : {T : Finset (Fin 3) // T ≠ ∅} => unanimity (T : Finset (Fin 3))) :=
  linearIndependent_unanimity

end MathlibExtTest.GameTheory.ShapleyValueAxioms
