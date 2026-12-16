/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Convergence tested along arithmetic subsequences

The indices $6k$ compare the even and triple subsequences; $6k+3$ compare the odd and
triple subsequences. Together these comparisons identify all three limits.
-/

public section

open Topology

namespace Filter

private lemma cofinal_linear_indices (d r : ℕ) (hd : 0 < d) :
    Tendsto (fun k : ℕ ↦ d * k + r) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ (Nat.le_mul_of_pos_left k hd).trans (Nat.le_add_right _ _)) tendsto_id

/-- **Convergence on the two parity classes.** Let $u$ be a sequence in a set $X$ and
$\mathcal F$ a filter on $X$. The sequence $u_n$ tends to $\mathcal F$ as $n\to\infty$
if and only if both $(u_{2k})_{k\ge0}$ and $(u_{2k+1})_{k\ge0}$ tend to $\mathcal F$.
Here convergence to a filter means eventual membership in each of its sets.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.1, Exercises 2.1.20 and 2.1.22, p. 60, https://www.jirka.org/ra/. These exercises concern
limits of real sequences with terms sampled by parity; the filter equivalence is derived here. -/
theorem tendsto_iff_even_and_odd {X : Type*} (u : ℕ → X) (f : Filter X) :
    Tendsto u atTop f ↔ Tendsto (fun k ↦ u (2 * k)) atTop f ∧
      Tendsto (fun k ↦ u (2 * k + 1)) atTop f := by
  constructor
  · intro hu
    exact ⟨by simpa [Function.comp_def] using hu.comp (cofinal_linear_indices 2 0 (by decide)),
      hu.comp (cofinal_linear_indices 2 1 (by decide))⟩
  · rintro ⟨he, ho⟩
    refine tendsto_atTop'.mpr fun s hs ↦ ?_
    obtain ⟨E, hE⟩ := tendsto_atTop'.mp he s hs
    obtain ⟨O, hO⟩ := tendsto_atTop'.mp ho s hs
    refine ⟨2 * max E O, fun n hn ↦ ?_⟩
    have hk : max E O ≤ n / 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · convert hE (n / 2) ((le_max_left E O).trans hk) using 1; congr 1; omega
    · convert hO (n / 2) ((le_max_right E O).trans hk) using 1; congr 1; omega

/-- **Interleaving a sequence with a cofinal sampling of itself.** Let $x,y$ be sequences
in a set $X$, let $s:\mathbb N\to\mathbb N$ tend to infinity, and suppose
$y_{2k}=x_k$ and $y_{2k+1}=x_{s(k)}$ for all $k\ge0$. For every filter $\mathcal F$ on $X$,
$y$ tends to $\mathcal F$ if and only if $x$ does, along increasing natural indices.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.1, Exercise 2.1.20, p. 60, https://www.jirka.org/ra/. The exercise interleaves a real
sequence with its square-indexed terms. With indices starting at zero its sampling map is
$s(k)=(k+1)^2-1$; arbitrary cofinal sampling and a filter as the target are derived here. -/
theorem tendsto_interleaved_sample_iff {X : Type*} {x y : ℕ → X} (s : ℕ → ℕ)
    (hs : Tendsto s atTop atTop) (he : ∀ k, y (2 * k) = x k)
    (ho : ∀ k, y (2 * k + 1) = x (s k)) (f : Filter X) :
    Tendsto y atTop f ↔ Tendsto x atTop f := by
  rw [tendsto_iff_even_and_odd y f]
  simp only [he, ho]
  exact ⟨And.left, fun hx ↦ ⟨hx, hx.comp hs⟩⟩

/-- **Convergence along even, odd and triple indices.** Let $u$ be a sequence in a
Hausdorff topological space. If $u_{2k}\to a$, $u_{2k+1}\to b$ and $u_{3k}\to c$ as
$k\to\infty$, then $a=c$, $b=c$, and the entire sequence tends to $c$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.1, Exercise 2.1.22, p. 60, https://www.jirka.org/ra/. The exercise asks for convergence in
the real line. The Hausdorff formulation with all limits identified is derived here. -/
theorem tendsto_of_even_odd_and_triples {X : Type*} [TopologicalSpace X] [T2Space X]
    {u : ℕ → X} {a b c : X} (he : Tendsto (fun k ↦ u (2 * k)) atTop (𝓝 a))
    (ho : Tendsto (fun k ↦ u (2 * k + 1)) atTop (𝓝 b))
    (ht : Tendsto (fun k ↦ u (3 * k)) atTop (𝓝 c)) : a = c ∧ b = c ∧ Tendsto u atTop (𝓝 c) := by
  have hac : a = c := tendsto_nhds_unique_of_eventuallyEq
    (he.comp (cofinal_linear_indices 3 0 (by decide)))
    (ht.comp (cofinal_linear_indices 2 0 (by decide))) (.of_forall fun k ↦ by
      dsimp [Function.comp_def]; congr 1; omega)
  have hbc : b = c := tendsto_nhds_unique_of_eventuallyEq
    (ho.comp (cofinal_linear_indices 3 1 (by decide)))
    (ht.comp (cofinal_linear_indices 2 1 (by decide))) (.of_forall fun k ↦ by
      dsimp [Function.comp_def]; congr 1; omega)
  exact ⟨hac, hbc, (tendsto_iff_even_and_odd u _).mpr ⟨hac ▸ he, hbc ▸ ho⟩⟩

end Filter
