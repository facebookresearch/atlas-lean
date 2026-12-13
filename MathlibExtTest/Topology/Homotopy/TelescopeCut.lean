/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.TelescopeCut.Reverse
import MathlibExt.Topology.Homotopy.TelescopeCut.Height
import Mathlib.Tactic

open ContinuousMap Topology
open scoped unitInterval
noncomputable section
namespace TelescopeCutTests

-- The vertex spaces can differ. The first map forgets a coordinate, so the terminal
-- projection cannot be implemented by identifying all the stage carriers.
private abbrev varying : ℕ → TopCat
  | 0 => TopCat.of ℝ
  | _ + 1 => TopCat.of (ℝ × ℝ)
private def bonds : ∀ n, C(varying (n + 1), varying n)
  | 0 => .fst
  | n + 1 => ⟨fun x => (2 * x.1 + x.2, x.2 + n), by fun_prop⟩

example (s : I) : ReverseTelescope.projection bonds
    ((ReverseTelescope.diagram bonds).strip 1 (by decide) (s, ((3, 5) : ℝ × ℝ))) = (3 : ℝ) := by rfl
example (s : I) : ReverseTelescope.projection bonds
    ((ReverseTelescope.diagram bonds).strip 3 (by decide) (s, ((1, 3) : ℝ × ℝ))) = (14 : ℝ) := by
  apply (ReverseTelescope.projection_strip bonds 2 s ((1, 3) : ℝ × ℝ)).trans
  norm_num [ReverseTelescope.toTerminal, bonds]; rfl
example (s : I) : ReverseTelescope.projection bonds
    ((ReverseTelescope.diagram bonds).strip 1 (by decide) (s, ((3, 7) : ℝ × ℝ))) =
    ReverseTelescope.projection bonds ((ReverseTelescope.diagram bonds).vertex 0 (3 : ℝ)) := rfl
example (x : ℝ) : ReverseTelescope.projection bonds ((ReverseTelescope.diagram bonds).vertex 0 x) =
    x := (ReverseTelescope.terminal_deformation bonds).2.1 x
example : IsEmbedding ((ReverseTelescope.diagram bonds).vertex 0) :=
  (ReverseTelescope.terminal_deformation bonds).1
example : (ContinuousMap.id _).HomotopicRel (((ReverseTelescope.diagram bonds).vertex 0).comp
    (ReverseTelescope.projection bonds)) (Set.range ((ReverseTelescope.diagram bonds).vertex 0)) :=
  (ReverseTelescope.terminal_deformation bonds).2.2

-- Label strips by actual integers. This nonconstant sequence includes a constant map at
-- index zero, so after crossing the zero strip all inputs have the same value.
private def scale (i : ℤ) : C(TopCat.of ℝ, TopCat.of ℝ) := ⟨fun x => i * x + 1, by fun_prop⟩
private abbrev D := DoubleTelescope.diagram (X := fun _ => TopCat.of ℝ) scale
private abbrev c (k : ℤ) := DoubleTelescope.cut (X := fun _ => TopCat.of ℝ) scale k
private abbrev height := DoubleTelescope.height (X := fun _ => TopCat.of ℝ) scale

example (t : I) (x : ℝ) : (c (-2)).motion (t, D.strip (-1) trivial (1, x)) =
    D.strip (-1) trivial (1, x) :=
  (c (-2)).motion_fixed _ (Or.inr ⟨-1, by decide, trivial, 1, x, rfl⟩) t
example (t : I) (x : ℝ) : height (D.strip (-4) trivial (t, x)) = -4 + (t : ℝ) := by
  norm_num [height, DoubleTelescope.height_strip, D]
example (x : ℝ) : D.strip (-4) trivial (1, x) ∈ Set.range (c (-3)).inclusion := by
  rw [DoubleTelescope.range_height]
  norm_num [D, DoubleTelescope.diagram, Set.mem_Ici, DoubleTelescope.height_vertex,
    DoubleTelescope.height_strip]
example (x : ℝ) : D.strip (-4) trivial (0, x) ∉ Set.range (c (-3)).inclusion := by
  rw [DoubleTelescope.range_height]
  norm_num [D, DoubleTelescope.diagram, Set.mem_Ici, DoubleTelescope.height_vertex,
    DoubleTelescope.height_strip]
example (s : I) (x : ℝ) : height ((c 7).motion (1, D.strip (-100) trivial (s, x))) = 7 := by
  rw [DoubleTelescope.end_height, DoubleTelescope.height_strip]
  norm_num only [Int.cast_neg, Int.cast_ofNat]
  exact max_eq_left (by linarith [s.property.2])
example (x : ℝ) : (c 1).motion (1, D.vertex (-1) x) = D.vertex 1 (1 : ℝ) := by
  apply ((c 1).final_vertex_step (-1) (by decide) x).trans
  apply ((c 1).final_vertex_step 0 (by decide) (scale (-1) x)).trans
  have hz : D.vertex 1 (1 : ℝ) ∈ (c 1).kept := Or.inl ⟨1, by decide, 1, rfl⟩
  have eq : scale 0 (scale (-1) x) = (1 : ℝ) := by simp [scale]
  rw [eq]; exact (c 1).motion_fixed _ hz _
example (k : ℤ) (n : ℕ) : ((DoubleTelescope.indexEquiv scale k) n).val = k + n := rfl
example (k : ℤ) : IsClosed (Set.range (c k).inclusion) := DoubleTelescope.isClosed_tail scale k
example (k : ℤ) (z : (c k).restricted.Telescope) : (c k).collapse ((c k).inclusion z) = z :=
  (DoubleTelescope.tail_deformation scale k).2.1 z

end TelescopeCutTests
