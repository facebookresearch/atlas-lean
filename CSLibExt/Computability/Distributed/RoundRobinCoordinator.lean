/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.ModEq

/-!
# Round-robin coordinators

In the rotating-coordinator paradigm, the processes are listed in a fixed order $L$ without
repetitions, of length $n \ge 1$, and round $r$ is coordinated by the process at position
$r \bmod n$ of $L$. This module proves the two facts about this schedule that consensus
protocols use: every process coordinates some round of every window of $n$ consecutive rounds,
and if at most $t < n$ processes are faulty, every window of $t + 1$ consecutive rounds has a
round with a correct coordinator.

## Main results

* `Cslib.Distributed.RoundRobin.coordinators_reach_every_process_and_avoid_faulty`: both facts.

## Implementation notes

* Positions in $L$ are counted from $0$, so the coordinator of round $r$ is `L[r % L.length]`.
  With $L = [1, 2, \ldots, n]$ this is the process $(r \bmod n) + 1$ of the processes numbered
  from $1$ to $n$.
* Both facts follow from one observation: the positions $(s + k) \bmod n$ of the rounds
  $s + k$ with $k < n$ are pairwise distinct. The first fact then picks the round of a given
  position; the second compares the $t + 1$ distinct coordinators of a window with the at most
  $t$ faulty processes.
* The faulty processes form an arbitrary `Finset` of at most $t$ elements of the type of
  processes; it need not be contained in $L$.

## References

* [T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*
  (§6.2, Figure 6)][chandra1996unreliable].
-/

@[expose] public section

namespace Cslib.Distributed.RoundRobin

-- The rounds `s + k` with `k < n` have pairwise distinct positions `(s + k) % n`.
private theorem mod_injOn (n s : ℕ) : Set.InjOn (fun k => (s + k) % n) (Set.Iio n) := by
  intro a ha b hb h
  have hab : a ≡ b [MOD n] := Nat.ModEq.add_left_cancel' s h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab

-- Every position `i < n` is the position `(s + k) % n` of some round `s + k` with `k < n`.
private theorem exists_mod_eq {n : ℕ} (s : ℕ) {i : ℕ} (hi : i < n) :
    ∃ k < n, (s + k) % n = i := by
  have hn : 0 < n := by omega
  refine ⟨(i + n - s % n) % n, Nat.mod_lt _ hn, ?_⟩
  have hs : n * (s / n) + s % n = s := Nat.div_add_mod s n
  have hlt : s % n < n := Nat.mod_lt s hn
  have heq : s + (i + n - s % n) = i + n * (s / n + 1) := by
    rw [Nat.mul_succ]
    omega
  rw [Nat.add_mod_mod, heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

/-- **Round-robin coordinators reach every process and avoid faulty ones.** Let $L$ be a list of
$n \ge 1$ processes without repetitions, with positions $0, 1, \ldots, n - 1$, and let the
coordinator of round $r \in \mathbb{N}$ be the process $L[r \bmod n]$ at position $r \bmod n$.
Then, for every $s \in \mathbb{N}$, every process of $L$ is the coordinator of some round $r$
with $s \le r < s + n$. Moreover, let $t < n$ be a natural number and let $F$ be a finite set of
at most $t$ processes, the faulty ones. Then, for every $s \in \mathbb{N}$, some round $r$ with
$s \le r < s + t + 1$ has a coordinator that is not in $F$.

Source: derived here, for the rotating coordinator of [T. D. Chandra and S. Toueg, *Unreliable
failure detectors for reliable distributed systems* (§6.2, Figure 6)][chandra1996unreliable],
stated there with the processes numbered from $1$ to $n$ and the coordinator of round $r$ being
process $(r \bmod n) + 1$. -/
theorem coordinators_reach_every_process_and_avoid_faulty {P : Type*} (L : List P)
    (hL : L.Nodup) (hn : 0 < L.length) :
    (∀ p ∈ L, ∀ s : ℕ, ∃ r, s ≤ r ∧ r < s + L.length ∧
      L[r % L.length]'(Nat.mod_lt r hn) = p) ∧
    ∀ (t : ℕ) (F : Finset P), t < L.length → F.card ≤ t →
      ∀ s : ℕ, ∃ r, s ≤ r ∧ r < s + (t + 1) ∧ L[r % L.length]'(Nat.mod_lt r hn) ∉ F := by
  refine ⟨fun p hp s => ?_, fun t F ht hF s => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨k, hk, hki⟩ := exists_mod_eq s hi
    exact ⟨s + k, by omega, by omega, by simp only [hki]⟩
  · classical
    let g : ℕ → P := fun k => L[(s + k) % L.length]'(Nat.mod_lt _ hn)
    have hinj : Set.InjOn g (Finset.range (t + 1)) := by
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      exact mod_injOn L.length s (show a < L.length by omega) (show b < L.length by omega)
        ((hL.getElem_inj_iff).1 hab)
    have hcard : ((Finset.range (t + 1)).image g).card = t + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hnot : ¬ (Finset.range (t + 1)).image g ⊆ F := fun hsub => by
      have := Finset.card_le_card hsub
      omega
    obtain ⟨x, hx, hxF⟩ := Finset.not_subset.1 hnot
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨s + k, by omega, by simp only [Finset.mem_range] at hk; omega, hxF⟩

end Cslib.Distributed.RoundRobin
