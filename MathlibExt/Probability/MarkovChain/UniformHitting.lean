/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Hitting a reachable set by a uniform walk

For a walk that chooses an outgoing neighbor uniformly, compute the chance of a hit by a finite
deadline by first-step analysis. On a finite graph the limit is one whenever every vertex has
some path to the target. No assumption of acyclicity or uniform bound on path lengths is needed.
-/

@[expose] public section

namespace Finset

open Filter Topology
open scoped BigOperators

open Classical in
/-- Let `s v` be the finite set of possible next vertices from `v`, all equally probable, and
`B` a target set. The probability of visiting `B` by time `t` (including time zero) is `1` on
`B`, initially `0` elsewhere, and at each further step outside `B` the mean of the preceding
values over `s v`. At a sink outside `B` this empty mean is zero: the walk stays there.

Sources:
L. Calzone et al., Methods, “Boolean formalism, synchronous vs. asynchronous strategy”,
https://doi.org/10.1371/journal.pcbi.1000702 (equal probabilities for outgoing arcs);
first-step recursion derived here for finite successor sets. -/
noncomputable def uniformHitBy {V : Type*} (s : V → Finset V) (B : Set V) : ℕ → V → ℝ
  | 0, v => if v ∈ B then 1 else 0
  | t + 1, v => if v ∈ B then 1 else 𝔼 w ∈ s v, uniformHitBy s B t w

/-- On a finite vertex type `V`, let the walk from `v` choose uniformly among the finite set
`s v` of successors, staying put if there are none. If every vertex has a finite (possibly
empty) path to the target set `B`, then from any `x` the probability of hitting `B` by time `t`
tends to one as `t` tends to infinity.

Sources:
L. Calzone et al., Methods, https://doi.org/10.1371/journal.pcbi.1000702 (uniform walk);
finite-graph convergence derived here by the minimum principle for the first-step recursion. -/
theorem tendsto_uniformHitBy_one {V : Type*} [Finite V] (s : V → Finset V) (B : Set V)
    (reach : ∀ v, ∃ b ∈ B, Relation.ReflTransGen (fun i j => j ∈ s i) v b) (x : V) :
    Tendsto (fun t => uniformHitBy s B t x) atTop (𝓝 1) := by
  classical
  let H := uniformHitBy s B
  have onB {v : V} (hv : v ∈ B) (t : ℕ) : H t v = 1 := by
    cases t <;> simp [H, uniformHitBy, hv]
  have nonneg (t : ℕ) (v : V) : 0 ≤ H t v := by
    induction t generalizing v with
    | zero => simp only [H, uniformHitBy]; split <;> simp
    | succ t ih =>
      by_cases hv : v ∈ B
      · simp [onB hv]
      · simpa only [H, uniformHitBy, ite_eq_right hv] using
          expect_nonneg (s := s v) (fun w _ => ih w)
  have upper (t : ℕ) (v : V) : H t v ≤ 1 := by
    induction t generalizing v with
    | zero => simp only [H, uniformHitBy]; split <;> simp
    | succ t ih =>
      by_cases hv : v ∈ B
      · simp [onB hv]
      · rcases (s v).eq_empty_or_nonempty with he | he
        · simp [H, uniformHitBy, hv, he]
        · simpa only [H, uniformHitBy, ite_eq_right hv] using
          expect_le he (fun w _ => ih w)
  have inc (t : ℕ) (v : V) : H t v ≤ H (t + 1) v := by
    induction t generalizing v with
    | zero =>
      by_cases hv : v ∈ B
      · simp [onB hv]
      · simpa only [H, uniformHitBy, ite_eq_right hv] using nonneg 1 v
    | succ t ih =>
      by_cases hv : v ∈ B
      · simp [onB hv]
      · simpa only [H, uniformHitBy, ite_eq_right hv] using
          expect_le_expect (s := s v) (fun w _ => ih w)
  let L (v : V) := ⨆ t, H t v
  have lim (v : V) : Tendsto (fun t => H t v) atTop (𝓝 (L v)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun t => inc t v))
      ⟨1, by rintro _ ⟨t, rfl⟩; exact upper t v⟩
  have boundary {b : V} (hb : b ∈ B) : L b = 1 :=
    tendsto_nhds_unique (lim b) (by simpa only [onB hb] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have harmonic {v : V} (hv : v ∉ B) : L v = 𝔼 w ∈ s v, L w := by
    apply tendsto_nhds_unique ((lim v).comp (tendsto_add_atTop_nat 1))
    change Tendsto (fun t => H (t + 1) v) atTop _
    simp only [H, uniformHitBy, ite_eq_right hv, expect_eq_sum_div_card]
    exact (tendsto_finsetSum _ fun w _ => lim w).div_const _
  let _ := Fintype.ofFinite V
  obtain ⟨m, -, hm⟩ := exists_min_image univ L ⟨x, mem_univ _⟩
  have hm1 : 1 ≤ L m := by
    by_contra! hlt
    have step {v w : V} (hv : L v = L m) (hw : w ∈ s v) : L w = L m := by
      symm
      apply (hm w (mem_univ _)).eq_of_not_lt
      intro hgt
      have hn : v ∉ B := fun h => hlt.ne (hv.symm.trans (boundary h))
      have := lt_expect (fun z _ => hm z (mem_univ _)) ⟨w, hw, hgt⟩
      exact (lt_irrefl _) (by simpa only [← harmonic hn, hv] using this)
    obtain ⟨b, hb, path⟩ := reach m
    have he : L b = L m := by
      clear hb
      induction path with
      | refl => rfl
      | tail _ e ih => exact step ih e
    exact hlt.ne (he.symm.trans (boundary hb))
  have hx : L x = 1 := le_antisymm (le_of_tendsto' (lim x) (fun t => upper t x))
    (hm1.trans (hm x (mem_univ _)))
  simpa only [hx] using lim x

end Finset
