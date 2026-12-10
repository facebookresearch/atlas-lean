/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/OAI/Combinatorics/ProgressionColoring/Basic.lean` and
`lean/OAI/Combinatorics/ProgressionColoring/UpperBound.lean` (openai/math,
https://github.com/openai/math, revision 3344da59991ed94f9ba711217b29c1d760badfa6):
the statements of `W_one`, `W_one_color`, `W_two` and `W_spec`, adapted here as
`vanDerWaerdenNumber_length_one`, `vanDerWaerdenNumber_one_color`,
`vanDerWaerdenNumber_length_two` and `forcesProgression_vanDerWaerdenNumber`.
The source files and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in lean/formalization.yaml).
-/

module

public import MathlibExt.Combinatorics.Additive.VanDerWaerdenQuantitative

import Mathlib.Data.Fintype.Pigeonhole
import MathlibExt.Combinatorics.Additive.VanDerWaerdenAP

/-!
# Boundary values and attainment of the van der Waerden forcing number

`vanDerWaerdenNumber r k` is the natural infimum of the positive sizes `N` such that every
coloring `c : ℕ → Fin r` has natural numbers `a, d` with `d > 0`, `a + (k - 1) * d < N` and
`c (a + j * d) = c a` for every `j < k`. This file computes it for progressions of length one
(any number `r` of colors), for progressions of length two with `r > 0` colors, and for a single
color with `k > 0`, and shows that for `r > 0` and `k > 0` the infimum is attained.

## Main results

* `vanDerWaerdenNumber_length_one`: `vanDerWaerdenNumber r 1 = 1` for every `r`, including
  `r = 0`.
* `vanDerWaerdenNumber_one_color`: `vanDerWaerdenNumber 1 k = k` for every `k > 0`.
* `vanDerWaerdenNumber_length_two`: `vanDerWaerdenNumber r 2 = r + 1` for every `r > 0`.
* `forcesProgression_vanDerWaerdenNumber`: for `r > 0` and `k > 0` the number is positive and
  forces a progression in the sense of `ForcesProgression`.

## Implementation notes

The proofs use the forcing API of `MetaMathlibExt.VanDerWaerdenQuantitative`: a forcing size
bounds the number from above (`number_le_of_forces`); once a forcing size exists the number is
the least one (`isLeast_forcingSizes`), so a coloring with no progression in `[0, N)` gives
`N < vanDerWaerdenNumber r k` (`lt_number_of_avoids`). For two-term progressions with `r > 0`
colors the upper bound is the pigeonhole principle on the positions `0, …, r`, and the residue
coloring `n ↦ n mod r` has no two-term progression in `[0, r)`. For attainment with `r > 0` and
`k > 0`, a forcing size comes from van der Waerden's theorem on `{1, …, N}`
(`MetaMathlibExt.vanDerWaerden`), shifted down by one.

## References

* OpenAI, [`OAI/Combinatorics/ProgressionColoring/Basic.lean`](
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/Basic.lean)
  and [`OAI/Combinatorics/ProgressionColoring/UpperBound.lean`](
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/UpperBound.lean),
  which prove these four statements for the same number (`W` in `Model.lean` there).
-/

public section

namespace MetaMathlibExt

open VanDerWaerdenQuantitative

-- A progression of positive length `k` with positive step in `[0, N)` needs `k ≤ N`.
private theorem le_of_hasProgression {α : Type*} {c : ℕ → α} {k N : ℕ} (hk : 0 < k)
    (h : HasProgression c k N) : k ≤ N := by
  obtain ⟨a, d, hd, hend, -⟩ := (hasProgression_iff c k N).mp h
  have hmul : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right (k - 1) hd
  omega

-- Van der Waerden's theorem on `{1, …, N}`, shifted to the interval `[0, N)`.
private theorem exists_forcesProgression {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    ∃ N, ForcesProgression r k N := by
  obtain ⟨N, hN⟩ := vanDerWaerden r k hr hk
  have hpos : 0 < N := by
    obtain ⟨a, d, ha, -, hend, -⟩ := hN fun _ => ⟨0, hr⟩
    omega
  refine ⟨N, (forcesProgression_iff r k N).mpr ⟨hpos, fun c => ?_⟩⟩
  obtain ⟨a, d, ha, hd, hend, hc⟩ := hN fun m => c (m.1 - 1)
  refine (hasProgression_iff c k N).mpr ⟨a - 1, d, hd, by omega, fun j hj => ?_⟩
  have hjd : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
  have h := hc j hj (by omega) (by omega) ⟨ha, by omega⟩
  have e : a - 1 + j * d = a + j * d - 1 := by omega
  rw [e]
  exact h

/-- **Van der Waerden number for one-term progressions.** For every natural number $r$, including
$r = 0$, the van der Waerden forcing number satisfies $W(r, 1) = 1$.

Immediate from the definition; derived here.

Provenance: the Lean statement is adapted from OpenAI, [`Basic.lean`, lines 166–169 (`W_one`)](
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/Basic.lean#L166-L169),
with the forcing step in [lines 93–98 (`isRamsey_one`)](
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/Basic.lean#L93-L98). -/
theorem vanDerWaerdenNumber_length_one (r : ℕ) : vanDerWaerdenNumber r 1 = 1 := by
  have hforce : ForcesProgression r 1 1 := by
    refine (forcesProgression_iff r 1 1).mpr ⟨Nat.one_pos, fun c => ?_⟩
    refine (hasProgression_iff c 1 1).mpr ⟨0, 1, Nat.one_pos, by omega, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rfl
  have hpos := ((forcesProgression_iff r 1 _).mp (isLeast_forcingSizes ⟨1, hforce⟩).1).1
  have hle := number_le_of_forces hforce
  omega

/-- **Van der Waerden number with a single color.** For every natural number $k > 0$, the van der
Waerden forcing number satisfies $W(1, k) = k$.

Immediate from the definition; derived here.

Provenance: the Lean statement is adapted from OpenAI, [`Basic.lean`, lines 171–176
(`W_one_color`)](
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/Basic.lean#L171-L176),
with the bounds in [lines 59–64 (`HasMonoAP.length_le`)](
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/Basic.lean#L59-L64)
and [lines 100–104 (`isRamsey_subsingleton`)](
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/Basic.lean#L100-L104). -/
theorem vanDerWaerdenNumber_one_color {k : ℕ} (hk : 0 < k) : vanDerWaerdenNumber 1 k = k := by
  have hforce : ForcesProgression 1 k k := by
    refine (forcesProgression_iff 1 k k).mpr ⟨hk, fun c => ?_⟩
    exact (hasProgression_iff c k k).mpr
      ⟨0, 1, Nat.one_pos, by omega, fun _ _ => Subsingleton.elim _ _⟩
  have hW := (forcesProgression_iff 1 k _).mp (isLeast_forcingSizes ⟨k, hforce⟩).1
  have hlow := le_of_hasProgression hk (hW.2 fun _ => 0)
  have hle := number_le_of_forces hforce
  omega

/-- **Van der Waerden number for two-term progressions.** For every natural number $r > 0$, the
van der Waerden forcing number satisfies $W(r, 2) = r + 1$.

Source: K. Maran, S. P. Reddy, D. Sharma and A. Tripathi, Some results on a class of mixed van
der Waerden numbers, *Rocky Mountain J. Math.* **48** (2018), no. 3, Section 1: by the
pigeonhole principle $w(2; r) = r + 1$ (progression length first, colorings of $[1, n]$).

Provenance: the Lean statement is adapted from OpenAI, [`UpperBound.lean`, lines 289–302 (`W_two`)](
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/UpperBound.lean#L289-L302). -/
theorem vanDerWaerdenNumber_length_two {r : ℕ} (hr : 0 < r) :
    vanDerWaerdenNumber r 2 = r + 1 := by
  have hpair : ∀ (c : ℕ → Fin r) (x y : ℕ), x < y → y < r + 1 → c x = c y →
      HasProgression c 2 (r + 1) := by
    intro c x y hxy hy he
    refine (hasProgression_iff c 2 (r + 1)).mpr ⟨x, y - x, by omega, by omega, fun j hj => ?_⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp
    · rw [one_mul, Nat.add_sub_cancel' hxy.le]
      exact he.symm
  have hforce : ForcesProgression r 2 (r + 1) := by
    refine (forcesProgression_iff r 2 (r + 1)).mpr ⟨Nat.succ_pos r, fun c => ?_⟩
    obtain ⟨x, y, hne, he⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (r + 1) => c i) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hpair c x y h y.isLt he
    · exact hpair c y x h x.isLt he.symm
  have havoid : ¬ HasProgression (fun n => (⟨n % r, Nat.mod_lt n hr⟩ : Fin r)) 2 r := by
    intro h
    obtain ⟨a, d, hd, hend, hc⟩ := (hasProgression_iff _ 2 r).mp h
    have he := congrArg Fin.val (hc 1 (by omega))
    have h1 : (a + 1 * d) % r = a + 1 * d := Nat.mod_eq_of_lt (by omega)
    have h2 : a % r = a := Nat.mod_eq_of_lt (by omega)
    simp only [h1, h2] at he
    omega
  have hlow := lt_number_of_avoids ⟨r + 1, hforce⟩ havoid
  have hle := number_le_of_forces hforce
  omega

/-- **The van der Waerden number is a forcing size.** For natural numbers $r > 0$ and $k > 0$,
the van der Waerden forcing number $N = W(r, k)$ is positive, and every coloring
$c : \mathbb{N} \to \{0, \ldots, r - 1\}$ has natural numbers $a, d$ with $d > 0$,
$a + (k - 1)d < N$ and $c(a + jd) = c(a)$ for every natural $j < k$.

Source: B. Landman, A. Robertson and C. Culver, Some new exact van der Waerden numbers,
*Integers* **5**(2) (2005), #A10, Section 1: van der Waerden's theorem in the form that for
positive integers $k$ and $r$ there is a least positive integer $w(k; r)$ such that every
$r$-coloring of $\{1, \ldots, w(k; r)\}$ contains a monochromatic $k$-term arithmetic
progression. The shift to the interval $[0, N)$ is derived here.

Provenance: the Lean statement is adapted from OpenAI, [`UpperBound.lean`, lines 276–287
(`finite_ramsey` and `W_spec`)](
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/UpperBound.lean#L276-L287),
with the attainment step in [`Basic.lean`, lines 141–148 (`W_spec_of_finite`)](
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/Basic.lean#L141-L148). -/
theorem forcesProgression_vanDerWaerdenNumber {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    ForcesProgression r k (vanDerWaerdenNumber r k) :=
  (isLeast_forcingSizes (exists_forcesProgression hr hk)).1

end MetaMathlibExt
