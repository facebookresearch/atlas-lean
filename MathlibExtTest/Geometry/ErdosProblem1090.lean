/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem1090

/-!
# Tests for Erdős Problem 1090

The cases `k = 3` and `k = 4` give affine lines whose complete intersections with
the finite planar set have at least `k` points and are monochromatic.

Source record `FC-ErdosProblem1090`, ported from FormalConjectures
`ErdosProblems/1090.lean` (`theorem erdos_1090`) and checked against
erdosproblems.com/1090. T. F. Bloom, Erdos Problem #1090 (accessed 26 Nov 2026),
https://www.erdosproblems.com/1090.
-/

namespace MathlibExtTest.Geometry.ErdosProblem1090

open MathlibExt.Geometry.ErdosProblem1090Wanted

open scoped Classical in
private theorem complete_line (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : Finset (Fin 2 → ℝ), ∀ C : A → Fin 2,
      ∃ L : AffineSubspace ℝ (Fin 2 → ℝ),
        k ≤ (A.filter (fun x => x ∈ L)).card ∧
        Module.rank ℝ L.direction ≤ 1 ∧
        ∃ c, ∀ x : A, x.val ∈ L → C x = c := by
  classical
  obtain ⟨A, hA⟩ := conjecture_holds k hk
  refine ⟨A, fun C => ?_⟩
  obtain ⟨S, hSA, hcol, hcard, hcomplete, c, hc⟩ := hA C
  have hfilter : A.filter (fun x => x ∈ affineSpan ℝ (S : Set (Fin 2 → ℝ))) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA, hxL⟩ := Finset.mem_filter.mp hx
      exact hcomplete x hxA hxL
    · intro hx
      exact Finset.mem_filter.mpr ⟨hSA hx, subset_affineSpan ℝ _ hx⟩
  refine ⟨affineSpan ℝ (S : Set (Fin 2 → ℝ)), ?_, ?_, c, ?_⟩
  · simpa only [hfilter] using hcard
  · rw [direction_affineSpan]
    exact hcol
  · intro x hx
    exact hc x.val (hcomplete x.val x.property hx)

open scoped Classical in
example : ∃ A : Finset (Fin 2 → ℝ), ∀ C : A → Fin 2,
    ∃ L : AffineSubspace ℝ (Fin 2 → ℝ),
      3 ≤ (A.filter (fun x => x ∈ L)).card ∧
      Module.rank ℝ L.direction ≤ 1 ∧
      ∃ c, ∀ x : A, x.val ∈ L → C x = c :=
  complete_line 3 (by decide)

open scoped Classical in
example : ∃ A : Finset (Fin 2 → ℝ), ∀ C : A → Fin 2,
    ∃ L : AffineSubspace ℝ (Fin 2 → ℝ),
      4 ≤ (A.filter (fun x => x ∈ L)).card ∧
      Module.rank ℝ L.direction ≤ 1 ∧
      ∃ c, ∀ x : A, x.val ∈ L → C x = c :=
  complete_line 4 (by decide)

end MathlibExtTest.Geometry.ErdosProblem1090
