/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.MeasureTheory.Measure.Real

/-!
# Continuous Turán numbers for patterns with a large coordinate gap

For $n \ge 0$, a pattern with two points separated by more than $n$ in some coordinate cannot
fit into the cube of side length $n$. The whole open cube is then an avoiding competitor.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, pp. 1–37,
  Section 5, p. 24 (definitions of containment and the continuous Turán number).
  <https://math.colgate.edu/~integers/y1/y1.pdf>
* The comparison with the supremum uses `volumeReal_le_opxD` from
  `MathlibExt.Combinatorics.ContinuousTuran`.
-/

namespace MetaMathlibExt

open Set MeasureTheory in
/-- **Full volume for a pattern with a coordinate gap wider than the cube.** Let $n\ge 0$.
If $p,q\in P$ and $n < p_i - q_i$ for some coordinate $i$, then the continuous Turán number
of $P$ in the $d$-dimensional cube of side length $n$ is $n^d$. -/
public theorem opxD_eq_pow_of_lt_sub {d : ℕ} {n : ℝ} (hn : 0 ≤ n) {P : Set (Fin d → ℝ)}
    {p q : Fin d → ℝ} (hp : p ∈ P) (hq : q ∈ P) (i : Fin d) (hgap : n < p i - q i) :
    opxD d n P = n ^ d := by
  let B := Icc (0 : Fin d → ℝ) (fun _ => n)
  let S := univ.pi fun _ : Fin d => Ioo 0 n
  have hB : volume.real B = n ^ d := by
    simpa [B, Measure.real] using
      (Real.volume_Icc_pi_toReal (a := (0 : Fin d → ℝ)) (b := fun _ => n) (fun _ => hn))
  refine le_antisymm ?_ ?_
  · apply Real.sSup_le _ (pow_nonneg hn d)
    rintro _ ⟨T, ⟨_, hT, _⟩, rfl⟩
    exact (measureReal_mono hT isCompact_Icc.measure_ne_top).trans_eq hB
  have hS : IsOpen S := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hSB : S ⊆ B := fun x hx =>
    ⟨fun j => (hx j (mem_univ j)).1.le, fun j => (hx j (mem_univ j)).2.le⟩
  have hvol : volume.real S = n ^ d := by
    simpa [S, Measure.real] using
      (Real.volume_pi_Ioo_toReal (a := fun _ : Fin d => 0) (b := fun _ => n) (fun _ => hn))
  rw [← hvol]
  apply volumeReal_le_opxD hS hSB
  rintro ⟨f, hf, hmem⟩
  have hpq : q i < p i := sub_pos.mp (hn.trans_lt hgap)
  have hlo : 0 ≤ f i (q i) := (hSB (hmem q hq)).1 i
  have hhi : f i (p i) ≤ n := (hSB (hmem p hp)).2 i
  exact hgap.not_ge ((hf i p hp q hq hpq).trans ((sub_le_self _ hlo).trans hhi))

end MetaMathlibExt
