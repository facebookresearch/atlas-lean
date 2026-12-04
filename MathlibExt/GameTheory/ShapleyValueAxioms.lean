/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyRandomOrder
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The additive axiomatic characterization of the Shapley value

Osborne and Rubinstein characterize the Shapley value on the games with a fixed finite set `N`
of players as the only *value* (an efficient map from games to payoff profiles) that is
additive, gives equal payoffs to interchangeable players, and pays every dummy its standalone
worth. No homogeneity for real scalars is assumed. This file proves that characterization for
normalized games (`CoopGame`), with existence supplied by Shapley's formula
(`shapleyFormula`), and a separate version for the cohesive games that the book takes as its
standing domain.

## Main definitions

* `IsDummy v i`: every marginal contribution `v(S ∪ {i}) − v(S)` of `i` equals `v({i})`.
* `AreInterchangeable v i j`: `i` and `j` make the same marginal contribution to every
  coalition containing neither.
* `IsCohesive v`: `v(N) ≥ ∑ₖ v(Sₖ)` for every partition `{S₁, …, S_K}` of `N`.

## Main results

* `isNullPlayer_iff_isDummy_and`: a null player is exactly a dummy of standalone worth `0`; a
  dummy of nonzero standalone worth is not a null player.
* `AreInterchangeable.charFun_swap_image`: interchangeable players can be swapped without
  changing any worth.
* `shapleyFormula_eq_of_areInterchangeable`, `shapleyFormula_of_isDummy`: Shapley's formula
  satisfies the symmetry and dummy axioms.
* `mobiusCoeff_unique`, `mobiusCoeff_unanimity`, `linearIndependent_unanimity`: the unanimity
  games of the nonempty coalitions form a basis; the coefficients of `game_expansion` are
  unique.
* `eq_ite_of_smul_unanimity`: the payoffs of a scaled unanimity game are forced by efficiency,
  symmetry and the dummy axiom for that game alone.
* `eq_shapleyFormula_of_additive`, `shapley_additive_characterization`: Proposition 293.1 of
  Osborne and Rubinstein for all normalized games on a fixed finite set of players;
  `eq_average_marginal_of_additive` states it with the random-order value of Definition 291.2.
* `eq_shapleyFormula_of_additive_on_cohesive`: uniqueness when the axioms are only assumed on
  cohesive games, additivity included.

## Implementation notes

The cohesive version is not a corollary of the global one: a map satisfying the axioms only on
cohesive games is unconstrained elsewhere, and the cohesive games are not closed under
negation. The proof writes a cohesive game `v` as `v + N = P`, where `P` and `N` collect the
unanimity terms of `v` with positive and with negative coefficients, so that `P` and `N` are
sums of nonnegatively scaled unanimity games, which are cohesive. The global theorem is proved
by the same argument with every game allowed.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press (1994), §14.4.2,
  definitions of a dummy and of interchangeable players, axioms SYM, DUM and ADD (p. 292),
  Proposition 293.1 and its proof (pp. 293–294); value (p. 290); Definition 258.1 (cohesive
  games).
* L. S. Shapley, "A value for n-person games", Contributions to the Theory of Games II, Ann. of
  Math. Stud. 28, Princeton Univ. Press (1953), 307–317.
-/

namespace MathlibExt.GameTheory.ShapleyValue

open Finset

variable {Player : Type*}

/-- **Dummy player** (Osborne and Rubinstein 1994, p. 292). Player `i` is a dummy in the game
`v` if its marginal contribution `v(S ∪ {i}) − v(S)` to every coalition `S` not containing `i`
equals its standalone worth `v({i})`. Unlike a null player, a dummy may have nonzero standalone
worth. -/
def IsDummy (v : CoopGame Player) (i : Player) : Prop :=
  ∀ S : Set Player, i ∉ S → v.charFun (insert i S) - v.charFun S = v.charFun {i}

/-- **Interchangeable players** (Osborne and Rubinstein 1994, p. 292). Players `i` and `j` are
interchangeable in the game `v` if `v(S ∪ {i}) − v(S) = v(S ∪ {j}) − v(S)` for every coalition
`S` that contains neither `i` nor `j`. -/
def AreInterchangeable (v : CoopGame Player) (i j : Player) : Prop :=
  ∀ S : Set Player, i ∉ S → j ∉ S →
    v.charFun (insert i S) - v.charFun S = v.charFun (insert j S) - v.charFun S

/-- **Cohesive game** (Osborne and Rubinstein 1994, Definition 258.1). A game `v` on a finite
set `N` of players is cohesive if `v(N) ≥ ∑_{k=1}^K v(Sₖ)` for every partition
`{S₁, …, S_K}` of `N` into nonempty coalitions. -/
def IsCohesive [DecidableEq Player] [Fintype Player] (v : CoopGame Player) : Prop :=
  ∀ P : Finpartition (univ : Finset Player), ∑ S ∈ P.parts, v.charFun ↑S ≤ v.charFun Set.univ

/-! ### Dummies, null players and interchangeable players -/

/-- A null player has standalone worth `0`. -/
theorem IsNullPlayer.charFun_singleton {v : CoopGame Player} {i : Player}
    (h : IsNullPlayer v i) : v.charFun {i} = 0 := by
  have := h ∅ (Set.notMem_empty i)
  simpa [v.empty] using this

/-- **A null player is a dummy.** -/
theorem IsNullPlayer.isDummy {v : CoopGame Player} {i : Player} (h : IsNullPlayer v i) :
    IsDummy v i := by
  intro S hS
  rw [h S hS, h.charFun_singleton, sub_self]

/-- **Null players are the dummies of standalone worth zero.** In particular a dummy whose
standalone worth is nonzero is not a null player. -/
theorem isNullPlayer_iff_isDummy_and {v : CoopGame Player} {i : Player} :
    IsNullPlayer v i ↔ IsDummy v i ∧ v.charFun {i} = 0 := by
  refine ⟨fun h => ⟨h.isDummy, h.charFun_singleton⟩, fun ⟨hd, h0⟩ S hS => ?_⟩
  have := hd S hS
  rw [h0] at this
  exact sub_eq_zero.mp this

/-- A null player of a game is a null player of every scalar multiple of it. -/
theorem IsNullPlayer.smul {v : CoopGame Player} {i : Player} (h : IsNullPlayer v i) (c : ℝ) :
    IsNullPlayer (c • v) i := by
  intro S hS
  rw [charFun_smul, charFun_smul, h S hS]

section Players

variable [DecidableEq Player]

/-- **Interchangeable players can be swapped.** If `i` and `j` are interchangeable in `v`, then
exchanging them maps every coalition to one of the same worth. -/
theorem AreInterchangeable.charFun_swap_image {v : CoopGame Player} {i j : Player}
    (h : AreInterchangeable v i j) (S : Set Player) :
    v.charFun (Equiv.swap i j '' S) = v.charFun S := by
  have hmem : ∀ x, x ∈ Equiv.swap i j '' S ↔ Equiv.swap i j x ∈ S := by
    intro x
    rw [Equiv.image_eq_preimage_symm, Equiv.symm_swap, Set.mem_preimage]
  rcases eq_or_ne i j with rfl | hij
  · rw [Equiv.swap_self, Equiv.coe_refl, Set.image_id]
  -- Swapping `i` and `j` in a coalition that contains `i` but not `j`.
  have key : ∀ {a b : Player}, a ≠ b → AreInterchangeable v a b → a ∈ S → b ∉ S →
      v.charFun (Equiv.swap a b '' S) = v.charFun S := by
    intro a b hab hint ha hb
    set R := S \ {a} with hR
    have haR : a ∉ R := fun hx => hx.2 rfl
    have hbR : b ∉ R := fun hx => hb hx.1
    have hS : S = insert a R := by
      rw [hR, Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha]
    have hσS : Equiv.swap a b '' S = insert b R := by
      ext x
      rw [Equiv.image_eq_preimage_symm, Equiv.symm_swap, Set.mem_preimage, Set.mem_insert_iff]
      by_cases hxa : x = a
      · subst hxa
        rw [Equiv.swap_apply_left]
        exact ⟨fun hx => absurd hx hb, fun hx => (hx.elim (fun e => absurd e hab) haR).elim⟩
      by_cases hxb : x = b
      · subst hxb
        rw [Equiv.swap_apply_right]
        exact ⟨fun _ => Or.inl rfl, fun _ => ha⟩
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact ⟨fun hx => Or.inr ⟨hx, hxa⟩, fun hx => (hx.resolve_left hxb).1⟩
    have := hint R haR hbR
    rw [hσS, hS]
    linarith
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · congr 1
    ext x
    rw [hmem]
    by_cases hxi : x = i
    · subst hxi; rw [Equiv.swap_apply_left]; exact ⟨fun _ => hi, fun _ => hj⟩
    by_cases hxj : x = j
    · subst hxj; rw [Equiv.swap_apply_right]; exact ⟨fun _ => hj, fun _ => hi⟩
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  · exact key hij h hi hj
  · have hji : AreInterchangeable v j i := fun T hjT hiT => (h T hiT hjT).symm
    rw [Equiv.swap_comm]
    exact key hij.symm hji hj hi
  · congr 1
    ext x
    rw [hmem]
    by_cases hxi : x = i
    · subst hxi; rw [Equiv.swap_apply_left]; exact ⟨fun h' => absurd h' hj, fun h' => absurd h' hi⟩
    by_cases hxj : x = j
    · subst hxj; rw [Equiv.swap_apply_right]; exact ⟨fun h' => absurd h' hi, fun h' => absurd h' hj⟩
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

variable [Fintype Player]

/-! ### Shapley's formula satisfies the symmetry and dummy axioms -/

/-- **Symmetry axiom for Shapley's formula** (axiom SYM of Osborne and Rubinstein). Players that
are interchangeable in a game receive equal payoffs. -/
theorem shapleyFormula_eq_of_areInterchangeable {v : CoopGame Player} {i j : Player}
    (h : AreInterchangeable v i j) : shapleyFormula v i = shapleyFormula v j := by
  have := shapleyFormula_isSymmetric (Equiv.swap i j) v h.charFun_swap_image i
  rw [Equiv.swap_apply_left] at this
  exact this.symm

/-- **Shapley's formula on a unanimity game.** It pays `1 / |T|` to each member of a nonempty
coalition `T` in the unanimity game of `T`, and `0` to every other player. -/
theorem shapleyFormula_unanimity {T : Finset Player} (hT : T.Nonempty) (i : Player) :
    shapleyFormula (unanimity T) i = if i ∈ T then 1 / (T.card : ℝ) else 0 :=
  forced_unanimity shapleyFormula shapleyFormula_isEfficient shapleyFormula_isSymmetric
    shapleyFormula_satisfiesNullPlayerAxiom T hT.ne_empty i

/-- **Dummy axiom for Shapley's formula** (axiom DUM of Osborne and Rubinstein). A dummy receives
its standalone worth `v({i})`, which may be nonzero. -/
theorem shapleyFormula_of_isDummy {v : CoopGame Player} {i : Player} (h : IsDummy v i) :
    shapleyFormula v i = v.charFun {i} := by
  set c := v.charFun {i}
  have hne : ({i} : Finset Player) ≠ ∅ := Finset.singleton_ne_empty i
  -- Subtracting `c` times the unanimity game of `{i}` turns `i` into a null player.
  have hnull : IsNullPlayer (v - c • unanimity {i}) i := by
    intro S hS
    rw [sub_eq_add_neg, ← neg_smul, charFun_add, charFun_add, charFun_smul, charFun_smul,
      unanimity_charFun hne, unanimity_charFun hne]
    have h1 : ((({i} : Finset Player) : Set Player) ⊆ insert i S) := by simp
    have h2 : ¬((({i} : Finset Player) : Set Player) ⊆ S) := by simpa using hS
    rw [ite_eq_left h1, ite_eq_right h2]
    have := h S hS
    linarith
  have hsplit : v = (v - c • unanimity {i}) + c • unanimity {i} := by abel
  rw [hsplit, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    shapleyFormula_satisfiesNullPlayerAxiom _ _ hnull,
    shapleyFormula_unanimity (Finset.singleton_nonempty i),
    ite_eq_left (Finset.mem_singleton_self i)]
  simp

/-! ### The unanimity basis -/

omit [DecidableEq Player] [Fintype Player] in
/-- Two functions on finite sets whose sums over all subsets agree are equal. -/
theorem eq_of_sum_powerset_eq {f g : Finset Player → ℝ}
    (h : ∀ S : Finset Player, ∑ R ∈ S.powerset, f R = ∑ R ∈ S.powerset, g R)
    (S : Finset Player) : f S = g S := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    have hS := h S
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self S),
      ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self S)] at hS
    have hrest : ∑ R ∈ S.powerset.erase S, f R = ∑ R ∈ S.powerset.erase S, g R := by
      refine Finset.sum_congr rfl fun R hR => ih R ?_
      rw [Finset.mem_erase, Finset.mem_powerset] at hR
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hR.2, hR.1⟩
    rw [hrest] at hS
    exact add_right_cancel hS

/-- **Uniqueness of unanimity coefficients.** If a game is a combination
`∑_{T ≠ ∅} β_T • u_T` of the unanimity games of the nonempty coalitions, then each coefficient
`β_T` is the Möbius coefficient of the game at `T`. Together with `game_expansion` this shows
that the unanimity games of the nonempty coalitions form a basis of the space of games
(Osborne and Rubinstein 1994, proof of Proposition 293.1). -/
theorem mobiusCoeff_unique {v : CoopGame Player} {β : Finset Player → ℝ}
    (h : v = ∑ T ∈ univ.powerset.filter (fun T => T ≠ ∅), β T • unanimity T)
    {T : Finset Player} (hT : T ≠ ∅) : β T = mobiusCoeff v T := by
  classical
  set f : Finset Player → ℝ := fun R => if R = ∅ then 0 else β R with hf
  have hsum : ∀ S : Finset Player, ∑ R ∈ S.powerset, f R = v.charFun ↑S := by
    intro S
    rw [h, charFun_sum, Finset.sum_filter, Finset.powerset_univ]
    have hS : ∑ R ∈ S.powerset, f R = ∑ R : Finset Player, if R ⊆ S then f R else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext R
      simp
    rw [hS]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hR : R = ∅
    · simp [hR, hf]
    · rw [ite_eq_left hR, charFun_smul, unanimity_charFun hR, Finset.coe_subset]
      by_cases hRS : R ⊆ S <;> simp [hRS, hR, hf]
  have := eq_of_sum_powerset_eq (f := f) (g := mobiusCoeff v)
    (fun S => by rw [hsum, mobius_inversion]) T
  simpa [hf, hT] using this

omit [Fintype Player] in
/-- **Möbius coefficients of a unanimity game.** The unanimity game of a nonempty coalition `T`
has Möbius coefficient `1` at `T` and `0` at every other coalition. -/
theorem mobiusCoeff_unanimity [Finite Player] {T : Finset Player} (hT : T ≠ ∅)
    (R : Finset Player) : mobiusCoeff (unanimity T) R = if R = T then 1 else 0 := by
  classical
  have := Fintype.ofFinite Player
  by_cases hR : R = ∅
  · subst hR
    rw [mobiusCoeff_empty, ite_eq_right (Ne.symm hT)]
  have hexp : unanimity T = ∑ U ∈ univ.powerset.filter (fun U => U ≠ ∅),
      (if U = T then (1 : ℝ) else 0) • unanimity U := by
    have hmem : T ∈ univ.powerset.filter (fun U : Finset Player => U ≠ ∅) := by
      simp [hT]
    rw [Finset.sum_eq_single_of_mem T hmem (fun U _ hU => by rw [ite_eq_right hU, zero_smul]),
      ite_eq_left rfl, one_smul]
  exact (mobiusCoeff_unique hexp hR).symm

omit [DecidableEq Player] [Fintype Player] in
/-- Möbius coefficients of a finite sum of games are the sums of the Möbius coefficients. -/
theorem mobiusCoeff_sum {ι : Type*} (s : Finset ι) (F : ι → CoopGame Player)
    (T : Finset Player) : mobiusCoeff (∑ k ∈ s, F k) T = ∑ k ∈ s, mobiusCoeff (F k) T := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have := mobiusCoeff_smul 0 (0 : CoopGame Player) T
    rwa [zero_smul, zero_mul] at this
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mobiusCoeff_add, ih]

omit [Fintype Player] in
/-- **The unanimity games of the nonempty coalitions are linearly independent.** -/
theorem linearIndependent_unanimity [Finite Player] :
    LinearIndependent ℝ
      (fun T : {T : Finset Player // T ≠ ∅} => unanimity (T : Finset Player)) := by
  classical
  have := Fintype.ofFinite Player
  rw [linearIndependent_iff']
  intro s g hs i hi
  have := congrArg (fun w => mobiusCoeff w i.1) hs
  rw [mobiusCoeff_sum] at this
  have hzero : mobiusCoeff (0 : CoopGame Player) i.1 = 0 := by
    have := mobiusCoeff_smul 0 (0 : CoopGame Player) i.1
    rwa [zero_smul, zero_mul] at this
  rw [hzero] at this
  have hterm : ∀ j ∈ s, mobiusCoeff (g j • unanimity (j : Finset Player)) i.1 =
      if i = j then g j else 0 := fun j _ => by
    simp only [mobiusCoeff_smul, mobiusCoeff_unanimity j.2, Subtype.coe_inj, mul_ite, mul_one,
      mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left hi] at this
  exact this

/-! ### Forced payoffs in scaled unanimity games -/

/-- **Scaled unanimity games force their payoffs.** Let `T` be a nonempty coalition and `c` a
real number. A payoff profile `x` for the game `c • u_T` that is efficient, equal for
interchangeable players and pays every dummy its standalone worth gives `c / |T|` to each member
of `T` and `0` to every other player. Only these conditions on the single game `c • u_T` are
used: no linearity or homogeneity of a value is assumed. -/
theorem eq_ite_of_smul_unanimity {T : Finset Player} (hT : T.Nonempty) (c : ℝ)
    {x : Player → ℝ}
    (heff : ∑ j, x j = (c • unanimity T).charFun Set.univ)
    (hsym : ∀ j k, AreInterchangeable (c • unanimity T) j k → x j = x k)
    (hdum : ∀ j, IsDummy (c • unanimity T) j → x j = (c • unanimity T).charFun {j})
    (i : Player) : x i = if i ∈ T then c / (T.card : ℝ) else 0 := by
  classical
  have hT' : T ≠ ∅ := hT.ne_empty
  -- Players outside `T` are null, hence dummies of standalone worth `0`.
  have hout : ∀ j, j ∉ T → x j = 0 := by
    intro j hj
    have hnull := (unanimity_null_of_not_mem hT' hj).smul c
    rw [hdum j hnull.isDummy, hnull.charFun_singleton]
  -- Members of `T` are interchangeable.
  have hin : ∀ j k, j ∈ T → k ∈ T → x j = x k := by
    intro j k hj hk
    refine hsym j k fun S hjS hkS => ?_
    rcases eq_or_ne j k with rfl | hjk
    · rfl
    have hnj : ¬((T : Set Player) ⊆ insert j S) := fun hsub => by
      rcases hsub (Finset.mem_coe.mpr hk) with h | h
      · exact hjk h.symm
      · exact hkS h
    have hnk : ¬((T : Set Player) ⊆ insert k S) := fun hsub => by
      rcases hsub (Finset.mem_coe.mpr hj) with h | h
      · exact hjk h
      · exact hjS h
    simp only [charFun_smul, unanimity_charFun hT', ite_eq_right hnj, ite_eq_right hnk]
  obtain ⟨j₀, hj₀⟩ := hT
  have htotal : ∑ j ∈ T, x j = c := by
    rw [Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => hout j hj), heff,
      charFun_smul, unanimity_charFun hT', ite_eq_left (Set.subset_univ _), mul_one]
  have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨j₀, hj₀⟩)
  have hj₀val : x j₀ = c / (T.card : ℝ) := by
    rw [Finset.sum_congr rfl (fun j hj => hin j j₀ hj hj₀), Finset.sum_const,
      nsmul_eq_mul] at htotal
    rw [eq_div_iff hcard, mul_comm, htotal]
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi, hin i j₀ hi hj₀, hj₀val]
  · rw [ite_eq_right hi, hout i hi]

/-! ### Cohesive games -/

/-- The zero game is cohesive. -/
theorem isCohesive_zero : IsCohesive (0 : CoopGame Player) := by
  intro P
  simp [charFun_zero]

/-- The sum of two cohesive games is cohesive. -/
theorem IsCohesive.add {v w : CoopGame Player} (hv : IsCohesive v) (hw : IsCohesive w) :
    IsCohesive (v + w) := by
  intro P
  simp only [charFun_add, Finset.sum_add_distrib]
  exact add_le_add (hv P) (hw P)

/-- **Nonnegatively scaled unanimity games are cohesive.** -/
theorem isCohesive_smul_unanimity (T : Finset Player) {c : ℝ} (hc : 0 ≤ c) :
    IsCohesive (c • unanimity T) := by
  classical
  by_cases hT : T = ∅
  · subst hT
    rw [unanimity_zero, smul_zero]
    exact isCohesive_zero
  intro P
  simp only [charFun_smul, unanimity_charFun hT, Finset.coe_subset]
  rw [ite_eq_left (Set.subset_univ _), mul_one]
  by_cases hex : ∃ S₀ ∈ P.parts, T ⊆ S₀
  · obtain ⟨S₀, hS₀, hTS₀⟩ := hex
    obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    rw [Finset.sum_eq_single_of_mem S₀ hS₀ fun S hS hne => ?_, ite_eq_left hTS₀, mul_one]
    rw [ite_eq_right fun hTS => hne (P.eq_of_mem_parts hS hS₀ (hTS ht) (hTS₀ ht)), mul_zero]
  · simp only [not_exists, not_and] at hex
    rw [Finset.sum_eq_zero fun S hS => by rw [ite_eq_right (hex S hS), mul_zero]]
    exact hc

/-- In a cohesive game the grand coalition is worth at least the sum of the standalone worths. -/
theorem IsCohesive.sum_charFun_singleton_le {v : CoopGame Player} (hv : IsCohesive v) :
    ∑ i, v.charFun {i} ≤ v.charFun Set.univ := by
  have := hv ⊥
  rw [Finpartition.parts_bot, Finset.sum_map] at this
  simpa using this

/-! ### The characterization -/

/-- Uniqueness on any class of games that contains `0`, is closed under addition and contains
every positively scaled unanimity game of a nonempty coalition. -/
private theorem eq_shapleyFormula_of_mem (D : CoopGame Player → Prop) (hD0 : D 0)
    (hDadd : ∀ v w, D v → D w → D (v + w))
    (hDu : ∀ T : Finset Player, T.Nonempty → ∀ c : ℝ, 0 < c → D (c • unanimity T))
    {ψ : CoopGame Player → Player → ℝ}
    (heff : ∀ v, D v → ∑ i, ψ v i = v.charFun Set.univ)
    (hsym : ∀ v, D v → ∀ i j, AreInterchangeable v i j → ψ v i = ψ v j)
    (hdum : ∀ v, D v → ∀ i, IsDummy v i → ψ v i = v.charFun {i})
    (hadd : ∀ v w, D v → D w → ψ (v + w) = ψ v + ψ w)
    {v : CoopGame Player} (hv : D v) : ψ v = shapleyFormula v := by
  classical
  have hψ0 : ψ 0 = 0 := by
    have := hadd 0 0 hD0 hD0
    rw [add_zero] at this
    exact left_eq_add.mp this
  -- Agreement on nonnegatively scaled unanimity games.
  have hterm : ∀ T : Finset Player, T ≠ ∅ → ∀ c : ℝ, 0 ≤ c →
      D (c • unanimity T) ∧ ψ (c • unanimity T) = shapleyFormula (c • unanimity T) := by
    intro T hT c hc
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_smul, hψ0, map_zero]
      exact ⟨hD0, rfl⟩
    have hTne := Finset.nonempty_iff_ne_empty.mpr hT
    have hDT := hDu T hTne c hc
    refine ⟨hDT, funext fun i => ?_⟩
    rw [eq_ite_of_smul_unanimity hTne c (heff _ hDT) (hsym _ hDT) (hdum _ hDT) i,
      eq_ite_of_smul_unanimity hTne c (shapleyFormula_isEfficient _)
        (fun _ _ h => shapleyFormula_eq_of_areInterchangeable h)
        (fun _ h => shapleyFormula_of_isDummy h) i]
  -- Agreement on finite sums of such games.
  have hsum : ∀ (s : Finset (Finset Player)) (g : Finset Player → CoopGame Player),
      (∀ T ∈ s, D (g T) ∧ ψ (g T) = shapleyFormula (g T)) →
      D (∑ T ∈ s, g T) ∧ ψ (∑ T ∈ s, g T) = shapleyFormula (∑ T ∈ s, g T) := by
    intro s g hg
    induction s using Finset.induction with
    | empty => simpa [hψ0] using hD0
    | insert T s hT ih =>
      have hgT := hg T (Finset.mem_insert_self T s)
      have ih' := ih fun U hU => hg U (Finset.mem_insert_of_mem hU)
      rw [Finset.sum_insert hT]
      refine ⟨hDadd _ _ hgT.1 ih'.1, ?_⟩
      rw [hadd _ _ hgT.1 ih'.1, map_add, hgT.2, ih'.2]
  -- Split the unanimity expansion into its positive and negative parts: `v + N = P`.
  set 𝒩 := univ.powerset.filter (fun T : Finset Player => T ≠ ∅)
  set m := mobiusCoeff v
  set P := ∑ T ∈ 𝒩, max (m T) 0 • unanimity T
  set N := ∑ T ∈ 𝒩, max (-m T) 0 • unanimity T
  have hP : D P ∧ ψ P = shapleyFormula P := hsum 𝒩 (fun T => max (m T) 0 • unanimity T)
    fun T hT => hterm T (Finset.mem_filter.mp hT).2 _ (le_max_right _ _)
  have hN : D N ∧ ψ N = shapleyFormula N := hsum 𝒩 (fun T => max (-m T) 0 • unanimity T)
    fun T hT => hterm T (Finset.mem_filter.mp hT).2 _ (le_max_right _ _)
  have hvNP : P = v + N := by
    have hmax : ∀ a : ℝ, max a 0 = a + max (-a) 0 := by
      intro a
      rcases le_total 0 a with ha | ha
      · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), add_zero]
      · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), add_neg_cancel]
    calc P = ∑ T ∈ 𝒩, (m T • unanimity T + max (-m T) 0 • unanimity T) :=
          Finset.sum_congr rfl fun T _ => by rw [← add_smul, ← hmax]
      _ = (∑ T ∈ 𝒩, m T • unanimity T) + N := Finset.sum_add_distrib
      _ = v + N := by rw [← game_expansion v]
  have hψ := hadd v N hv hN.1
  rw [← hvNP, hP.2, hvNP, map_add, hN.2] at hψ
  exact (add_right_cancel hψ).symm

/-- **Uniqueness of the Shapley value among additive values** (Osborne and Rubinstein 1994,
Proposition 293.1, uniqueness part). On a fixed finite set of players, a map `ψ` from games to
payoff profiles that is efficient (a value in the book's sense), additive, gives equal payoffs
to interchangeable players (SYM) and pays every dummy its standalone worth (DUM) is Shapley's
formula. No homogeneity for real scalars is assumed. -/
theorem eq_shapleyFormula_of_additive {ψ : CoopGame Player → Player → ℝ}
    (heff : ∀ v, ∑ i, ψ v i = v.charFun Set.univ)
    (hsym : ∀ v i j, AreInterchangeable v i j → ψ v i = ψ v j)
    (hdum : ∀ v i, IsDummy v i → ψ v i = v.charFun {i})
    (hadd : ∀ v w, ψ (v + w) = ψ v + ψ w) (v : CoopGame Player) :
    ψ v = shapleyFormula v :=
  eq_shapleyFormula_of_mem (fun _ => True) trivial (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun v _ => heff v) (fun v _ => hsym v) (fun v _ => hdum v)
    (fun v w _ _ => hadd v w) trivial

/-- **Proposition 293.1 with the value of Definition 291.2.** Under the axioms of
`eq_shapleyFormula_of_additive`, player `i` receives its marginal contribution
`v(Sᵢ(R) ∪ {i}) − v(Sᵢ(R))` to the set `Sᵢ(R)` of its predecessors, averaged over all `n!`
orders `R` of the players (Osborne and Rubinstein 1994, Definition 291.2). -/
theorem eq_average_marginal_of_additive {ψ : CoopGame Player → Player → ℝ}
    (heff : ∀ v, ∑ i, ψ v i = v.charFun Set.univ)
    (hsym : ∀ v i j, AreInterchangeable v i j → ψ v i = ψ v j)
    (hdum : ∀ v i, IsDummy v i → ψ v i = v.charFun {i})
    (hadd : ∀ v w, ψ (v + w) = ψ v + ψ w) (v : CoopGame Player) (i : Player) :
    ψ v i =
      (∑ e : Fin (Fintype.card Player) ≃ Player,
        let P := univ.filter fun j => e.symm j < e.symm i
        v.charFun ↑(insert i P) - v.charFun ↑P) / (Fintype.card Player).factorial := by
  rw [eq_shapleyFormula_of_additive heff hsym hdum hadd v, shapleyFormula_eq_average_marginal]

omit [DecidableEq Player] in
/-- **Proposition 293.1 of Osborne and Rubinstein (1994).** On a fixed finite set of players,
the Shapley value is the only value (efficient map from games to payoff profiles) that satisfies
SYM (interchangeable players receive equal payoffs), DUM (every dummy receives its standalone
worth) and ADD (additivity). The statement does not name that value; it is Shapley's formula
(`shapleyFormula`) by `eq_shapleyFormula_of_additive`. -/
theorem shapley_additive_characterization :
    ∃! ψ : CoopGame Player → Player → ℝ,
      (∀ v, ∑ i, ψ v i = v.charFun Set.univ) ∧
      (∀ v i j, AreInterchangeable v i j → ψ v i = ψ v j) ∧
      (∀ v i, IsDummy v i → ψ v i = v.charFun {i}) ∧
      (∀ v w, ψ (v + w) = ψ v + ψ w) := by
  classical
  refine ⟨fun v => shapleyFormula v,
    ⟨shapleyFormula_isEfficient, fun _ _ _ h => shapleyFormula_eq_of_areInterchangeable h,
      fun _ _ h => shapleyFormula_of_isDummy h, fun v w => map_add shapleyFormula v w⟩, ?_⟩
  rintro ψ ⟨heff, hsym, hdum, hadd⟩
  exact funext (eq_shapleyFormula_of_additive heff hsym hdum hadd)

/-- **Proposition 293.1 on cohesive games.** Osborne and Rubinstein assume throughout that games
are cohesive. If the efficiency, SYM, DUM and additivity axioms are only required of cohesive
games (additivity for pairs of cohesive games), a map from games to payoff profiles still agrees
with Shapley's formula on every cohesive game. Shapley's formula satisfies these axioms, since
it satisfies them on all games. -/
theorem eq_shapleyFormula_of_additive_on_cohesive {ψ : CoopGame Player → Player → ℝ}
    (heff : ∀ v, IsCohesive v → ∑ i, ψ v i = v.charFun Set.univ)
    (hsym : ∀ v, IsCohesive v → ∀ i j, AreInterchangeable v i j → ψ v i = ψ v j)
    (hdum : ∀ v, IsCohesive v → ∀ i, IsDummy v i → ψ v i = v.charFun {i})
    (hadd : ∀ v w, IsCohesive v → IsCohesive w → ψ (v + w) = ψ v + ψ w)
    {v : CoopGame Player} (hv : IsCohesive v) : ψ v = shapleyFormula v :=
  eq_shapleyFormula_of_mem IsCohesive isCohesive_zero (fun _ _ hv hw => hv.add hw)
    (fun T _ _ hc => isCohesive_smul_unanimity T hc.le) heff hsym hdum hadd hv

end Players

end MathlibExt.GameTheory.ShapleyValue
