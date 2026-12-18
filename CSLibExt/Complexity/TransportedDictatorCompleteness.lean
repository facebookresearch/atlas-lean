/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.LocalTest
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

@[expose] public section

namespace LocalTestWanted

open Finset
open scoped BigOperators

open Classical in
/-- **Completeness of a dictator test transported along random incident edges.**
Choose a uniform left vertex from a finite nonempty set, a uniform test seed for $q$ probes,
and an independent uniform seed from a finite set of incident edges for each probe.
Each edge leads to a right vertex and carries a permutation from left to right coordinates.
Fix a label on each vertex. Let $p_u$
be the fraction of edges at $u$ carrying its label to the assigned right label. Assume the
local test accepts the dictator at each assigned left label with probability at least
$\beta\ge0$. Reading instead the transported right dictators accepts with probability at
least $\beta\,\mathbb E_u[p_u^q]$, hence at least
$\beta(1-q(1-\mathbb E_u[p_u]))$. Repeated neighbors are allowed; averages over empty seed sets
are zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 7.30(a), pp. 201–202, asks for completeness up to an asymptotic
loss under a high-value labeling in the proof of Theorem 7.40. The finite incident-edge
transport bound for the supplied labeling and verifier is proved here. -/
theorem transported_dictator_completeness {U V J S K : Type*} [Fintype U] [Nonempty U]
    [Fintype J] [Fintype S] (q : ℕ) (T : LocalTest (K → Bool) Bool S (Fin q))
    (dst : U → J → V) (perm : U → J → Equiv.Perm K) (left : U → K) (right : V → K)
    (β : ℝ) (pos : 0 ≤ β)
    (yes : ∀ u, β ≤ 𝔼 s, if T.decision s (fun i => T.query (s, i) (left u)) then (1 : ℝ) else 0) :
    let p := fun u => 𝔼 j, if perm u j (left u) = right (dst u j) then (1 : ℝ) else 0
    let accept := 𝔼 u, 𝔼 s, 𝔼 edges : Fin q → J, if T.decision s (fun i =>
      T.query (s, i) ((perm u (edges i)).symm (right (dst u (edges i))))) then (1 : ℝ) else 0
    β*(𝔼 u, (p u)^q) ≤ accept ∧ β*(1-q*(1-(𝔼 u, p u))) ≤ β*(𝔼 u, (p u)^q) := by
  classical
  intro p accept
  let A u := univ.filter fun j => perm u j (left u) = right (dst u j)
  have frac u : p u = (A u).card / (Fintype.card J : ℝ) := by
    simp [A,p,Fintype.expect_eq_sum_div_card]
  have nonneg u : 0 ≤ p u := by rw [frac u]; positivity
  have prob u : (𝔼 edges : Fin q → J, if ∀ i, edges i ∈ A u then (1 : ℝ) else 0) = (p u)^q := by
    rw [Fintype.expect_eq_sum_div_card,sum_boole,frac u,div_pow]
    have eq : (univ.filter (fun z : Fin q → J => ∀ i, z i ∈ A u)) =
        Fintype.piFinset (fun _ => A u) := by ext; simp [Fintype.mem_piFinset]
    simp [eq]
  let honest u s : ℝ := if T.decision s (fun i => T.query (s, i) (left u)) then 1 else 0
  let act u s (edges : Fin q → J) : ℝ := if T.decision s (fun i =>
    T.query (s, i) ((perm u (edges i)).symm (right (dst u (edges i))))) then 1 else 0
  have point u s edges : honest u s *
      (if ∀ i, edges i ∈ A u then (1 : ℝ) else 0) ≤ act u s edges := by
    by_cases all : ∀ i, edges i ∈ A u
    · have same i : (perm u (edges i)).symm (right (dst u (edges i))) = left u := by
        rw [← (mem_filter.mp (all i)).2]; simp
      simp [all,act,honest,same]
    · simp [all,act]; split <;> norm_num
  constructor
  · rw [mul_expect]; apply expect_le_expect; intro u _
    apply (mul_le_mul_of_nonneg_right (yes u) (pow_nonneg (nonneg u) q)).trans
    have av := expect_le_expect (s := univ) fun s _ =>
      expect_le_expect (s := univ) fun edges _ => point u s edges
    simpa only [← mul_expect,prob, ← expect_mul,honest,act] using av
  · apply mul_le_mul_of_nonneg_left _ pos
    have bern (r : ℕ) (u) : 1-r*(1-p u) ≤ (p u)^r := by
      induction r with
      | zero => simp
      | succ r ih => have h := mul_le_mul_of_nonneg_right ih (nonneg u)
                     rw [pow_succ]; push_cast; nlinarith [mul_nonneg (show 0 ≤ (r:ℝ) by positivity)
                       (sq_nonneg (1-p u))]
    have avg := expect_le_expect (s := univ) fun u _ => bern q u
    simpa only [expect_sub_distrib,Fintype.expect_const, ← mul_expect] using avg

end LocalTestWanted
