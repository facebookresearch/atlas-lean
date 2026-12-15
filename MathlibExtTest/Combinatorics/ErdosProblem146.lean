/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem146

open MathlibExt.Combinatorics.ErdosProblem146Wanted

universe u

example (bound : ∀ (V : Type u) [Fintype V] (H : SimpleGraph V) (r : ℕ),
    H.IsBipartite → H.IsDegenerate r → 1 ≤ r →
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)))) : False :=
  DegenerateExtremalClaim_refuted bound

open SimpleGraph Filter Finset

-- Recover the maximum-degree formulation of the color-class condition. The extremal bound
-- still holds for this very graph, with one pair of constants for all sufficiently large orders.
open scoped Classical in
example : ∃ (q : ℕ) (H : SimpleGraph (Fin q)), H.Connected ∧ H.IsBipartite ∧ H.IsDegenerate 2 ∧
    (∀ col : H.Coloring (Fin 2), ∀ s : Fin 2,
      2 < (univ.filter (fun v => col v = s)).sup (fun v => H.degree v)) ∧
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) ≤ extremalNumber n H := by
  obtain ⟨q, H, hc, hb, hd, hs, hbound⟩ := exists_twoDegenerate_extremal_lower_bound
  refine ⟨q, H, hc, hb, hd, fun col s => ?_, hbound⟩
  obtain ⟨v, hv, hvd⟩ := hs col s
  exact hvd.trans (le_sup (f := fun v => H.degree v) (mem_filter.mpr ⟨mem_univ v, hv⟩))

-- In particular, two distinct vertices of degree at least three are needed, not a single
-- high-degree vertex that could serve as a witness under different colorings.
open scoped Classical in
example : ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (x y : Fin q),
    x ≠ y ∧ 3 ≤ H.degree x ∧ 3 ≤ H.degree y := by
  obtain ⟨q, H, _, ⟨col⟩, _, hs, _⟩ := exists_twoDegenerate_extremal_lower_bound
  obtain ⟨x, hx, dx⟩ := hs col 0
  obtain ⟨y, hy, dy⟩ := hs col 1
  refine ⟨q, H, x, y, ?_, dx, dy⟩
  rintro rfl
  exact (by decide : (0 : Fin 2) ≠ 1) (hx.symm.trans hy)
