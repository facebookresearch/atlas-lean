/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Tactic

/-!
# The topology obtained by cutting the circle at zero
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.CutCircle

local notation "W" => Ico (0 : ℝ) 1

abbrev turn (x : ℝ) : UnitAddCircle := x

def coord (z : UnitAddCircle) : ℝ := (AddCircle.equivIco (1: ℝ) 0 z).val

lemma coord_mem (z : UnitAddCircle) : coord z ∈ W := by
  simpa only [coord, zero_add] using (AddCircle.equivIco (1: ℝ) 0 z).property

lemma turn_coord (z : UnitAddCircle) : turn (coord z) = z := AddCircle.coe_equivIco
lemma coord_turn (t : ℝ) : coord (turn t) = Int.fract t := by
  simp [coord, turn]
lemma read_inside {x : ℝ} (hx : x ∈ W) : coord (turn x) = x :=
  (coord_turn _).trans (Int.fract_eq_self.mpr hx)
lemma read_zero : coord 0 = 0 := read_inside (x := 0) (by simp)

lemma turn_eq {x y : ℝ} : turn x = turn y ↔ ∃ n : ℤ, (n : ℝ) = x - y := by
  rw [← sub_eq_zero]; change ((↑(x - y) : UnitAddCircle) = 0) ↔ _
  simpa only [zsmul_eq_mul, mul_one] using AddCircle.coe_eq_zero_iff (1: ℝ) (x := x - y)

@[implicit_reducible]
def cut : TopologicalSpace UnitAddCircle := .induced coord inferInstance

@[expose]
def uncut : (W : Set ℝ) → UnitAddCircle := fun x => turn x.val
lemma uncut_cont : Continuous uncut := (AddCircle.continuous_mk' 1).comp continuous_subtype_val
lemma coord_uncut (x : W) : coord (uncut x) = x.val := read_inside x.property

/-- **Reading the representative gives the half-open interval topology on the cut circle.**
Give the period-one additive circle the topology induced by its representative in $[0,1)$.
Reading that representative is a homeomorphism to the interval with its usual subspace
topology. In the opposite direction the interval point is sent to its class modulo one.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27x, Problem 27.9x, printed p. 147, for the half-open interval model and its question about
the group topology. The result here is derived. -/
def window : letI := cut; UnitAddCircle ≃ₜ W := by
  let := cut
  let e := (AddCircle.equivIco (1 : ℝ) 0).trans
    (Homeomorph.setCongr (show Ico (0 : ℝ) (0 + 1) = W by rw [zero_add])).toEquiv
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact (show Continuous[cut, _] coord from continuous_induced_dom).subtype_mk _
  · apply continuous_induced_rng.mpr
    change Continuous (fun x : W => coord (uncut x)); simp_rw [coord_uncut]; fun_prop

lemma window_read (z : UnitAddCircle) : (window z).val = coord z := by rfl
lemma window_back (x : W) : (letI := cut; window.symm x) = uncut x := by rfl

lemma uncut_cut : Continuous[_, cut] uncut := by
  let := cut; exact window.symm.continuous
lemma coord_cont : Continuous[cut, _] coord := @continuous_induced_dom _ _ coord _
lemma standard_le : Continuous[cut, inferInstance] (id : UnitAddCircle → UnitAddCircle) := by
  have w : Continuous[cut, _] (fun z => window z) := by let := cut; exact window.continuous
  have c := @Continuous.comp _ _ _ cut _ _ _ _ uncut_cont w
  exact @Continuous.congr _ _ cut _ _ _ c fun z => turn_coord z

lemma endo_test (f : UnitAddCircle →+ UnitAddCircle) : Continuous[cut, cut] f ↔
    Continuous (fun x : W => coord (f (uncut x))) := by
  let := cut
  constructor
  · intro h; exact coord_cont.comp (h.comp uncut_cut)
  · intro h; apply continuous_induced_rng.mpr
    exact (h.comp (show Continuous[cut, _] window from window.continuous)).congr
      fun z => congrArg (fun w => coord (f w)) (turn_coord z)

end Topology.CutCircle
