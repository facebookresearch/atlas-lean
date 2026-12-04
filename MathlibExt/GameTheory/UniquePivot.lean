/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.WeightedVoting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Each order of arrival has exactly one pivotal player

In a simple game the worths of the prefixes of an order of arrival start at `v(∅) = 0` and end
at `v(N) = 1`, so some player turns its predecessors from losing into winning. If the game is
also monotone the prefix worths never fall back to `0`, so no later player can be pivotal: every
order has exactly one pivotal player. Summing over orders, the pivot counts of the players add
up to `n!`. In a nonmonotone simple game one order can have several pivotal players.

Weighted voting games `[q; w]` with `0 < q ≤ w(N)` are monotone simple games, so in each order
exactly one voter brings the running total of weights from below the quota to at least the
quota. When `q > w(N)` no coalition wins and no order has a pivotal player.

## Main results

* `SimpleGame.isPivotal_predecessors_unique`: in a monotone game at most one player per order is
  pivotal for its predecessors.
* `SimpleGame.exists_isPivotal_predecessors`: in a simple game every order has a pivotal player.
* `SimpleGame.existsUnique_isPivotal_predecessors`, `SimpleGame.sum_card_pivotalOrders`: in a
  monotone simple game every order has exactly one, and the pivot counts add up to `n!`.
* `WeightedVoting.existsUnique_isPivotal_weightedGame`,
  `WeightedVoting.existsUnique_quota_crossing`: the same for `[q; w]` with `q ≤ w(N)`.

## References

* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  Exercise 261.1 (simple games), Exercise 289.2 (weighted majority games) and
  Definition 291.2 (orders of arrival).
* L. S. Shapley and M. Shubik, "A Method for Evaluating the Distribution of Power in a Committee
  System", *American Political Science Review* 48 (1954), 787–792.
-/

open Finset
open MathlibExt.GameTheory.ShapleyValue

namespace MathlibExt.GameTheory.SimpleGame

variable {Player : Type*} [Fintype Player]

/-- **At most one pivot per order in a monotone game.** If `v` is monotone, two players that are
both pivotal for their predecessors in the same order are equal: the earlier one's coalition
with it already wins and lies inside the later one's predecessors, which lose. -/
theorem isPivotal_predecessors_unique {v : CoopGame Player} (hm : Monotone v.charFun)
    {e : Fin (Fintype.card Player) ≃ Player} {i j : Player}
    (hi : IsPivotal v ↑(predecessors e i) i) (hj : IsPivotal v ↑(predecessors e j) j) :
    i = j := by
  classical
  have key : ∀ a b : Player, IsPivotal v ↑(predecessors e a) a →
      IsPivotal v ↑(predecessors e b) b → e.symm a < e.symm b → False := by
    intro a b ha hb hab
    have hsub : insert a (predecessors e a) ⊆ predecessors e b := by
      intro x hx
      rw [mem_predecessors]
      rcases mem_insert.mp hx with rfl | hx
      · exact hab
      · exact ((mem_predecessors e a x).mp hx).trans hab
    have hle := hm (coe_subset.mpr hsub)
    rw [coe_insert, ha.2, hb.1] at hle
    norm_num at hle
  rcases lt_trichotomy (e.symm i) (e.symm j) with h | h | h
  · exact (key i j hi hj h).elim
  · exact e.symm.injective h
  · exact (key j i hj hi h).elim

/-- **Every order of a simple game has a pivotal player.** The first prefix of the order that
wins is a winning coalition whose last member is pivotal for the losing prefix before it.
Monotonicity is not needed. -/
theorem exists_isPivotal_predecessors {v : CoopGame Player} (hs : IsSimple v)
    (e : Fin (Fintype.card Player) ≃ Player) :
    ∃ i, IsPivotal v ↑(predecessors e i) i := by
  classical
  have hpos : 0 < Fintype.card Player := by
    by_contra h
    have hempty : (Set.univ : Set Player) = ∅ :=
      Set.univ_eq_empty_iff.mpr (Fintype.card_eq_zero_iff.mp (by omega))
    have := hs.grand
    rw [hempty, v.empty] at this
    norm_num at this
  have hwit : v.charFun ↑(orderPrefix e (Fintype.card Player - 1 + 1)) = 1 := by
    rw [orderPrefix_of_card_le e (by omega), coe_univ]
    exact hs.grand
  have hwin : ∃ k, v.charFun ↑(orderPrefix e (k + 1)) = 1 := ⟨_, hwit⟩
  have hk : v.charFun ↑(orderPrefix e (Nat.find hwin + 1)) = 1 := Nat.find_spec hwin
  have hkn : Nat.find hwin < Fintype.card Player := by
    have := Nat.find_min' hwin hwit
    omega
  let r : Fin (Fintype.card Player) := ⟨Nat.find hwin, hkn⟩
  have hpred : predecessors e (e r) = orderPrefix e (Nat.find hwin) := by
    rw [predecessors_eq_orderPrefix, Equiv.symm_apply_apply]
  have hlose : v.charFun ↑(orderPrefix e (Nat.find hwin)) = 0 := by
    by_cases h0 : Nat.find hwin = 0
    · rw [h0, orderPrefix_zero, coe_empty, v.empty]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hmin := Nat.find_min hwin (show m < Nat.find hwin by omega)
      rw [hm]
      exact (hs.zeroOne _).resolve_right hmin
  refine ⟨e r, ?_, ?_⟩
  · rw [hpred]
    exact hlose
  · rw [hpred, ← coe_insert, ← orderPrefix_succ e r]
    exact hk

/-- **Exactly one pivot per order** (Shapley and Shubik 1954). In a monotone simple game, every
order of arrival has exactly one player who is pivotal for its predecessors. -/
theorem existsUnique_isPivotal_predecessors {v : CoopGame Player} (hs : IsSimple v)
    (hm : Monotone v.charFun) (e : Fin (Fintype.card Player) ≃ Player) :
    ∃! i, IsPivotal v ↑(predecessors e i) i := by
  obtain ⟨i, hi⟩ := exists_isPivotal_predecessors hs e
  exact ⟨i, hi, fun j hj => isPivotal_predecessors_unique hm hj hi⟩

/-- **The pivot counts add up to `n!`.** In a monotone simple game on `n` players, the numbers of
orders in which each player is pivotal add up to the number `n!` of all orders, since each order
has exactly one pivot. -/
theorem sum_card_pivotalOrders [DecidableEq Player] {v : CoopGame Player} (hs : IsSimple v)
    (hm : Monotone v.charFun) :
    ∑ i, (pivotalOrders v i).card = (Fintype.card Player).factorial := by
  have hone : ∀ e : Fin (Fintype.card Player) ≃ Player,
      (univ.filter fun i => e ∈ pivotalOrders v i).card = 1 := by
    intro e
    obtain ⟨i, hi, huniq⟩ := existsUnique_isPivotal_predecessors hs hm e
    rw [card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    rw [mem_singleton, Finset.mem_filter]
    unfold pivotalOrders
    classical
    rw [Finset.mem_filter]
    exact ⟨fun h => huniq j h.2.2, fun h => ⟨mem_univ j, mem_univ e, h ▸ hi⟩⟩
  have hswap : ∑ i, (pivotalOrders v i).card =
      ∑ e : Fin (Fintype.card Player) ≃ Player,
        (univ.filter fun i => e ∈ pivotalOrders v i).card := by
    have hcount : ∀ {α : Type _} [Fintype α] [DecidableEq α] (s : Finset α),
        s.card = ∑ x, if x ∈ s then 1 else 0 := fun s => by simp
    have hcount' : ∀ e : Fin (Fintype.card Player) ≃ Player,
        (univ.filter fun i => e ∈ pivotalOrders v i).card =
          ∑ i, if e ∈ pivotalOrders v i then 1 else 0 := fun e => by simp [sum_boole]
    rw [sum_congr rfl fun i _ => hcount (pivotalOrders v i), sum_comm]
    exact sum_congr rfl fun e _ => (hcount' e).symm
  rw [hswap, sum_congr rfl fun e _ => hone e, sum_const, card_univ, smul_eq_mul, mul_one,
    Fintype.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)), Fintype.card_fin]

end MathlibExt.GameTheory.SimpleGame

namespace MathlibExt.GameTheory.WeightedVoting

open MathlibExt.GameTheory.SimpleGame

variable {Player : Type*} [Fintype Player]
variable {w : Player → ℕ} {q : ℕ} {hq : 0 < q}

/-- **Exactly one pivotal voter per order in `[q; w]`.** If the positive quota is attainable,
`q ≤ w(N)`, every order of the voters has exactly one voter who is pivotal for its
predecessors. -/
theorem existsUnique_isPivotal_weightedGame (hqw : q ≤ ∑ i, w i)
    (e : Fin (Fintype.card Player) ≃ Player) :
    ∃! i, IsPivotal (weightedGame w q hq) ↑(predecessors e i) i :=
  existsUnique_isPivotal_predecessors (isSimple_weightedGame_iff.mpr hqw) monotone_weightedGame e

/-- **Exactly one voter crosses the quota in each order.** If `0 < q ≤ w(N)`, then in every
order exactly one voter `i` has predecessors `P` with `w(P) < q ≤ w(P) + wᵢ`. -/
theorem existsUnique_quota_crossing (hq : 0 < q) (hqw : q ≤ ∑ i, w i)
    (e : Fin (Fintype.card Player) ≃ Player) :
    ∃! i, ∑ j ∈ predecessors e i, w j < q ∧ q ≤ ∑ j ∈ predecessors e i, w j + w i :=
  (existsUnique_congr fun i =>
    isPivotal_weightedGame_coe_iff_of_notMem (hq := hq) (notMem_predecessors_self e i)).mp
    (existsUnique_isPivotal_weightedGame hqw e)

end MathlibExt.GameTheory.WeightedVoting
