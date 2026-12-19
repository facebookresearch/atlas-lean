/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.CutCircle.Affine
import Mathlib.Tactic

/-!
# Continuous functions preserving the interval operation
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.CutCircle

local notation "W" => Ico (0 : ℝ) 1

lemma window_plus (a b : UnitAddCircle) : window (a + b) = plus (window a, window b) := by
  let := cut; apply window.symm.injective; rw [window.symm_apply_apply, window_back, plus_mark]
  have r (z : UnitAddCircle) : uncut (window z) = z :=
    (window_back _).symm.trans (window.symm_apply_apply z)
  rw [r, r]

/-- **An ordinary continuous self-map preserving half-open modular addition is zero or identity.**
For a function on $[0,1)$ with its usual subspace topology, continuity together with
preservation of addition modulo one for all pairs is equivalent to equality with the
constant zero function or the identity function. Preservation of the identity is not an
additional hypothesis.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27x, Problem 27.9x, printed p. 147, for the half-open interval model and its question about
the group topology. The result here is derived. -/
theorem interval_maps (g : W → W) :
    (Continuous g ∧ ∀ u v, g (plus (u, v)) = plus (g u, g v)) ↔
      g = (fun _ => ⟨0, by simp⟩) ∨ g = id := by
  let := cut
  constructor
  · rintro ⟨c, law⟩
    let m (a : UnitAddCircle) := window.symm (g (window a))
    have add (a b : UnitAddCircle) : m (a + b) = m a + m b := by
      change window.symm (g (window (a + b))) = _
      rw [window_plus, law, window_back, plus_mark]; simp only [m, window_back]
    let f := AddMonoidHom.mk' m add
    have cf : Continuous[cut, cut] f := window.symm.continuous.comp (c.comp window.continuous)
    have read (x : W) : window (f (window.symm x)) = g x := by
      change window (window.symm (g (window (window.symm x)))) = g x; simp
    rcases (rigidity f).mp cf with zero | same
    · left; funext x; rw [← read, zero]; exact Subtype.ext ((window_read 0).trans read_zero)
    · right; funext x; rw [← read, same]; exact window.apply_symm_apply x
  · rintro (rfl | rfl)
    · exact ⟨continuous_const,fun _ _ => Subtype.ext (by simp [plus_read])⟩
    · exact ⟨continuous_id,fun _ _ => rfl⟩

end Topology.CutCircle
