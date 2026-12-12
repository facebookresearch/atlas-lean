/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import CSLibExt.Computability.Distributed.TokenRing

/-!
# Dijkstra's token ring under a central daemon

The transition system of Dijkstra's `K`-state token ring under a central daemon, which lets one
privileged machine move at each step, and two of its properties: every configuration has a step,
and from a legitimate configuration the single privilege moves one machine forward at each step.

## Main definitions

* `Cslib.Distributed.TokenRing.central_daemon_lts`: the central-daemon transition system on the
  configurations of a ring of `m + 1` machines with counters in `ZMod K`.

## Main results

* `Cslib.Distributed.TokenRing.exists_step_and_token_circulation`: for at least two machines and
  `K ≥ 2`, every configuration has a step, and in every infinite execution that starts in a
  legitimate configuration the privileged machine at time `t` is `i + t` for a fixed machine `i`.

## References

* E. W. Dijkstra, *Self-stabilization in spite of distributed control*, EWD391 (1973).
* E. W. Dijkstra, *Self-stabilizing systems in spite of distributed control*, Communications of
  the ACM 17(11) (1974), 643–644.
* W. Fokkink, J.-H. Hoepman and J. Pang, *A note on K-state self-stabilization in a ring with
  K = N*, Nordic Journal of Computing (2005).
-/

@[expose] public section

namespace Cslib.Distributed.TokenRing

/-- On a ring of `m + 1` machines, configurations assign one counter modulo `K` to each machine
(an integer counter when `K = 0`). There is a single transition label. A transition from `x` to
`y` exists exactly when one privileged machine makes its prescribed move in `x` and all other
machines keep their values. -/
@[nolint defsWithUnderscore]
def central_daemon_lts (m K : ℕ) : Cslib.LTS (ZMod (m + 1) → ZMod K) Unit where
  Tr := fun x _ y ↦ Step x y

-- A move changes only the moving machine's counter, so it leaves the privilege of every machine
-- `j` other than the mover `i` and its successor `i + 1` unchanged.
private theorem privileged_update_iff_of_ne {n K : ℕ} {x : ZMod (n + 1) → ZMod K}
    {i j : ZMod (n + 1)} (v : ZMod K) (hji : j ≠ i) (hj1 : j ≠ i + 1) :
    privileged (Function.update x i v) j ↔ privileged x j := by
  have hpre : j - 1 ≠ i := fun h => hj1 (by rw [← h, sub_add_cancel])
  unfold privileged
  split_ifs with hj0
  · subst hj0
    rw [Function.update_of_ne hji, Function.update_of_ne (by simpa using hpre)]
  · rw [Function.update_of_ne hji, Function.update_of_ne hpre]

-- With at least two machines and `K ≥ 2`, if `i` is the only privileged machine of `x`, then
-- after the move of `i` the only privileged machine is `i + 1`.
private theorem privileged_move_iff {m K : ℕ} (hm : 1 ≤ m) (hK : 2 ≤ K)
    {x : ZMod (m + 1) → ZMod K} {i : ZMod (m + 1)} (hx : ∀ j, privileged x j ↔ j = i)
    (j : ZMod (m + 1)) :
    privileged (Function.update x i (moveVal x i)) j ↔ j = i + 1 := by
  have : Fact (1 < m + 1) := ⟨by omega⟩
  have : Fact (1 < K) := ⟨by omega⟩
  have h1 : (1 : ZMod (m + 1)) ≠ 0 := one_ne_zero
  -- The mover loses its privilege.
  have hmover : ¬ privileged (Function.update x i (moveVal x i)) i := by
    have hxi : privileged x i := (hx i).2 rfl
    by_cases hi0 : i = 0
    · subst hi0
      have hneg : (-1 : ZMod (m + 1)) ≠ 0 := neg_ne_zero.mpr h1
      simp only [privileged, ↓reduceIte] at hxi ⊢
      rw [Function.update_self, Function.update_of_ne hneg, ← hxi]
      simp only [moveVal, ↓reduceIte]
      intro h
      simp at h
    · have hpre : i - 1 ≠ i := by
        intro h
        simp at h
      simp only [privileged, moveVal, hi0, ↓reduceIte]
      rw [Function.update_self, Function.update_of_ne hpre]
      exact fun h => h rfl
  -- Every privileged machine after the move is the successor of the mover.
  have honly : ∀ k, privileged (Function.update x i (moveVal x i)) k → k = i + 1 := by
    intro k hk
    by_contra hk1
    by_cases hki : k = i
    · exact hmover (hki ▸ hk)
    · exact hki ((hx k).1 ((privileged_update_iff_of_ne _ hki hk1).1 hk))
  refine ⟨honly j, fun hj => ?_⟩
  obtain ⟨k, hk⟩ := exists_privileged (Function.update x i (moveVal x i))
  rw [hj, ← honly k hk]
  exact hk

/-- **Deadlock freedom and rotation of the privilege in Dijkstra's token ring.** Let $m \ge 1$
and $K \ge 2$, and consider Dijkstra's $K$-state token ring on the $m + 1$ machines
$0, 1, \dots, m$, numbered modulo $m + 1$, in which a configuration gives each machine a counter
modulo $K$. Machine $0$ is privileged when its counter equals that of machine $m$, and any other
machine $j$ when its counter differs from that of machine $j - 1$; a configuration is legitimate
when exactly one machine is privileged. In a step of the central daemon, one privileged machine
moves and the others keep their counters: machine $0$ adds $1$ to its counter, and any other
machine $j$ copies the counter of machine $j - 1$. Then every configuration has a step. Moreover,
every infinite execution, a sequence of configurations $x_0, x_1, \dots$ in which each $x_{t+1}$
arises from $x_t$ by a step, that starts in a legitimate configuration $x_0$ has a machine $i$
such that for every $t \ge 0$ the only privileged machine of $x_t$ is $i + t$, modulo $m + 1$.

Source: E. W. Dijkstra, *Self-stabilization in spite of distributed control*, EWD391 (1973),
pp. 4–5 (the version read: the scan of the manuscript in the E. W. Dijkstra Archive,
https://www.cs.utexas.edu/users/EWD/ewd03xx/EWD391.PDF), which states this for the machines
$0, 1, \dots, N$ with counters modulo a constant $K > 1$.

Source: derived here, for Lemma 1 and the proof of Proposition 1 of W. Fokkink, J.-H. Hoepman
and J. Pang, *A note on K-state self-stabilization in a ring with K = N*, Nordic Journal of
Computing (2005) (the version read: the authors' posting,
https://satoss.uni.lu/members/jun/papers/NJC05.pdf), which show, for $N + 1$ processes with
$K \ge N > 1$, that every state has an enabled process and that when the only enabled process
fires, its clockwise neighbour becomes the only enabled process. -/
theorem exists_step_and_token_circulation (m K : ℕ) (hm : 1 ≤ m) (hK : 2 ≤ K) :
    (∀ x : ZMod (m + 1) → ZMod K, ∃ y, Step x y) ∧
    (∀ ss : ℕ → (ZMod (m + 1) → ZMod K),
      (central_daemon_lts m K).OmegaExecution ss (Cslib.ωSequence.const ()) → Legit (ss 0) →
      ∃ i : ZMod (m + 1), ∀ (t : ℕ) (j : ZMod (m + 1)),
        privileged (ss t) j ↔ j = i + (t : ZMod (m + 1))) := by
  refine ⟨fun x => ?_, fun ss hss h0 => ?_⟩
  · obtain ⟨i, hi⟩ := exists_privileged x
    exact ⟨_, i, hi, rfl⟩
  · obtain ⟨i, hi, huniq⟩ := h0
    refine ⟨i, fun t => ?_⟩
    induction t with
    | zero =>
      intro j
      simp only [Nat.cast_zero, add_zero]
      exact ⟨huniq j, fun h => h ▸ hi⟩
    | succ t ih =>
      obtain ⟨k, hk, hstep⟩ : Step (ss t) (ss (t + 1)) := hss t
      have hki : k = i + (t : ZMod (m + 1)) := (ih k).1 hk
      intro j
      rw [hstep, privileged_move_iff hm hK (fun j => by rw [ih j, hki]) j, hki]
      push_cast
      rw [add_assoc]

end Cslib.Distributed.TokenRing
