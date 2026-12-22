/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.TelescopeCut.Diagram
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-!
# Sliding from any point of a strip into its successor track
-/

@[expose] public noncomputable section
open ContinuousMap
open scoped unitInterval
namespace Topology.StripDiagram
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

private abbrev clip (s : ℝ) : I := Set.projIcc 0 1 zero_le_one s

private def pasteAtOne (a b : C(I × X, Z)) (h : ∀ x, a (1, x) = b (0, x)) : C(ℝ × X, Z) := by
  let A : C(ℝ × X, Z) := ⟨fun x => a (clip x.1, x.2), a.continuous.comp
    ((continuous_projIcc (h := zero_le_one)).comp continuous_fst |>.prodMk continuous_snd)⟩
  let B : C(ℝ × X, Z) := ⟨fun x => b (clip (x.1 - 1), x.2), b.continuous.comp
    ((continuous_projIcc.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd)⟩
  exact ⟨fun x => if x.1 ≤ 1 then A x else B x, A.continuous.if_le B.continuous
    continuous_fst continuous_const (by
      rintro ⟨s, x⟩ (e : s = 1); subst s
      change a (clip 1, x) = b (clip (1 - 1), x); simpa [clip] using h x)⟩

private lemma paste_first (a b : C(I × X, Z)) (h) (s : I) (x : X) :
    pasteAtOne a b h (s, x) = a (s, x) := by
  change (if (s : ℝ) ≤ 1 then a (clip s, x) else _) = _
  rw [ite_eq_left s.property.2]; simp [clip]

private lemma paste_second (a b : C(I × X, Z)) (h) (s : I) (x : X) :
    pasteAtOne a b h (1 + (s : ℝ), x) = b (s, x) := by
  change (if 1 + (s : ℝ) ≤ 1 then a (clip (1 + s), x) else b (clip (1 + s - 1), x)) = _
  split_ifs with hs
  · have e : s = 0 := Subtype.ext (by change (s : ℝ) = 0; linarith [s.property.1])
    subst s; simpa [clip] using h x
  · rw [add_sub_cancel_left]; simp [clip]

/-- **A strip slides continuously into a prescribed track at its far end.** If the first
family of paths ends where the second starts, a point at strip coordinate $u$ can travel
to the end of the second path by running the concatenation at coordinate $u+(2-u)t$ on
$[0,2]$. The initial slice is the first path, while the far boundary follows the second
path with its original time parameter.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 1, printed p. 320, for the telescope deformations. The stripwise parametrization
is derived here. -/
@[no_expose] def slide (a b : C(I × X, Z)) (h : ∀ x, a (1, x) = b (0, x)) : C(I × I × X, Z) :=
  (pasteAtOne a b h).comp ⟨fun q =>
    ((q.2.1 : ℝ) + (2 - (q.2.1 : ℝ)) * (q.1 : ℝ), q.2.2), by fun_prop⟩

lemma slide_zero (a b : C(I × X, Z)) (h) (u : I) (x : X) : slide a b h (0, u, x) = a (u, x) := by
  unfold slide; change pasteAtOne a b h ((u : ℝ) + (2 - u) * 0, x) = _
  simpa only [mul_zero, add_zero] using paste_first a b h u x
lemma slide_one (a b : C(I × X, Z)) (h) (u : I) (x : X) : slide a b h (1, u, x) = b (1, x) := by
  unfold slide; change pasteAtOne a b h ((u : ℝ) + (2 - u) * 1, x) = _
  rw [show (u : ℝ) + (2 - u) * 1 = 1 + ((1 : I) : ℝ) by change _ = 1 + 1; ring]
  exact paste_second ..
lemma slide_top (a b : C(I × X, Z)) (h) (t : I) (x : X) : slide a b h (t, 1, x) = b (t, x) := by
  unfold slide; change pasteAtOne a b h (1 + (2 - 1) * (t : ℝ), x) = _
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul]; exact paste_second ..

end Topology.StripDiagram
