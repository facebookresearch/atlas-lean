/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring

/-!
# Signs of elements of finite subsets of a linear order

For an element `v` and a finite set `S` of a linearly ordered type, write
`s(v, S) = (-1)^{#{t ∈ S | t < v}}`. These are the signs of simplicial boundaries and Čech
differentials.

* `Finset.card_filter_erase_add_ite`: how `#{t ∈ S | t < w}` changes when an element is removed.
* `Finset.neg_one_pow_mul_neg_one_pow_erase_add`: removing two elements in the two orders gives
  opposite signs.
* `Finset.sum_sum_neg_one_pow_smul_eq_zero`: the resulting double alternating sums vanish, the
  computation behind `∂ ∘ ∂ = 0` and `d ∘ d = 0`.
-/

@[expose] public section

namespace Finset

variable {ι : Type*} [LinearOrder ι]

/-- Removing an element $u$ of a finite set $T$ lowers the number of elements below $w$ by one
when $u < w$ and leaves it unchanged otherwise:
$\#\{t \in T \setminus \{u\} \mid t < w\} + [u < w] = \#\{t \in T \mid t < w\}$. -/
theorem card_filter_erase_add_ite {T : Finset ι} {u : ι} (hu : u ∈ T) (w : ι) :
    ((T.erase u).filter (· < w)).card + (if u < w then 1 else 0) = (T.filter (· < w)).card := by
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, h⟩)]
    have : 0 < (T.filter (· < w)).card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, h⟩⟩
    omega
  · rw [Finset.erase_eq_of_notMem (by simp [h])]
    simp

/-- **Removing two elements in either order.** For distinct elements $u, w$ of a finite subset
$T$ of a linearly ordered type and any commutative ring $R$, writing
$s(v, S) = (-1)^{\#\{t \in S \mid t < v\}}$,
$s(u, T)\, s(w, T \setminus \{u\}) + s(w, T)\, s(u, T \setminus \{w\}) = 0$. -/
theorem neg_one_pow_mul_neg_one_pow_erase_add {R : Type*} [CommRing R] {T : Finset ι} {u w : ι}
    (hu : u ∈ T) (hw : w ∈ T) (huw : u ≠ w) :
    (-1 : R) ^ (T.filter (· < u)).card * (-1) ^ ((T.erase u).filter (· < w)).card +
      (-1) ^ (T.filter (· < w)).card * (-1) ^ ((T.erase w).filter (· < u)).card = 0 := by
  have h1 := card_filter_erase_add_ite hu w
  have h2 := card_filter_erase_add_ite hw u
  rw [← h1, ← h2]
  rcases lt_or_gt_of_ne huw with h | h
  · simp only [h, ite_true, not_lt.mpr h.le, ite_false, pow_add, pow_one, add_zero]
    ring
  · simp only [h, ite_true, not_lt.mpr h.le, ite_false, pow_add, pow_one, add_zero]
    ring

/-- **Double alternating sums vanish.** For a finite subset $T$ of a linearly ordered type, a
commutative ring $R$, an $R$-module $A$ and any map $G$ from finite sets to $A$, writing
$s(v, S) = (-1)^{\#\{t \in S \mid t < v\}}$,
$\sum_{u \in T} \sum_{w \in T \setminus \{u\}} s(u, T)\, s(w, T \setminus \{u\}) \cdot
G(T \setminus \{u, w\}) = 0$. -/
theorem sum_sum_neg_one_pow_smul_eq_zero {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (T : Finset ι) (G : Finset ι → A) :
    ∑ u ∈ T, ∑ w ∈ T.erase u, ((-1 : R) ^ (T.filter (· < u)).card *
      (-1) ^ ((T.erase u).filter (· < w)).card) • G ((T.erase u).erase w) = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨u, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    obtain ⟨hu, hwu, hw⟩ := hp
    have hG : (T.erase w).erase u = (T.erase u).erase w := Finset.erase_right_comm
    simp only [hG, ← add_smul]
    rw [neg_one_pow_mul_neg_one_pow_erase_add hu hw (Ne.symm hwu), zero_smul]
  · rintro ⟨u, w⟩ hp _ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    simp only [Sigma.mk.injEq] at h
    exact hp.2.1 h.1
  · rintro ⟨u, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
  · rintro ⟨u, w⟩ _
    rfl

end Finset
