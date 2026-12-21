/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalTorus.Orbit
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

/-!
# Real time along continuous paths inside a winding orbit
-/

public noncomputable section
open Set Function Topology
open scoped unitInterval
namespace Topology.IrrationalTorus

local notation "T" => UnitAddCircle × UnitAddCircle

private lemma lift_leaf (a : ℝ) (c : C(I, leaf a)) :
    ∃ v : C(I, ℝ), ∀ t, (c t).val = winding a (v t) := by
  let fst : C(I, UnitAddCircle) := ⟨fun t => (c t).val.1,
    continuous_fst.comp (continuous_subtype_val.comp c.continuous)⟩
  obtain ⟨s,hs⟩ := (c 0).property
  have start : fst 0 = turn s := (congrArg Prod.fst hs).symm
  obtain ⟨v,hv,h0⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).exists_path_lifts fst s start
  have coord (t : I) : turn (v t) = (c t).val.1 := congrFun hv t
  let d (t : I) : transverse a := ⟨(c t).val.2-turn (a*v t),
    (lifted_mem ..).mp (by rw [coord]; exact (c t).property)⟩
  have dc : Continuous d := ((continuous_snd.comp (continuous_subtype_val.comp c.continuous)).sub
    ((AddCircle.continuous_mk' 1).comp (continuous_const.mul v.continuous))).subtype_mk _
  have := transverse_total a
  have zero : d 0 = 0 := by
    apply Subtype.ext; change (c 0).val.2-turn (a*v 0) = 0; rw [h0,← hs]; exact sub_self _
  refine ⟨v,fun t => Prod.ext (coord t).symm ?_⟩
  have e := (TotallyDisconnectedSpace.eq_of_continuous d dc t 0).trans zero
  exact sub_eq_zero.mp (congrArg Subtype.val e)

/-- **Every path in an irrational torus orbit has a unique continuous real-time parameter.**
Fix a basepoint of the translation orbit for direction $(1,a)$, with $a$ irrational. Every
continuous path into the orbit with its inherited topology is given by translating this
basepoint through a unique continuous real-valued path of times. There is no continuity
assumption on a global inverse to the winding map.

Source: Derived for the example requested in the problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.3x, printed p. 158;
29.1x(6), p. 157 gives the flow formula. -/
theorem path_times {a : ℝ} (ha : Irrational a) (z : T) (c : C(I, orbit a z)) :
    ∃! v : C(I, ℝ), ∀ t, (c t).val = winding a (v t)+z := by
  let d : C(I, leaf a) := ⟨fun t => (translate a z).symm (c t),
    (translate a z).symm.continuous.comp c.continuous⟩
  obtain ⟨v,h⟩ := lift_leaf a d
  have read (t : I) : (c t).val = winding a (v t)+z := by
    rw [← h]; change (c t).val = ((translate a z).symm (c t)).val+z
    rw [← translate_read,(translate a z).apply_symm_apply]
  refine ⟨v,read,?_⟩; intro w hw; ext t; apply winding_inj ha
  exact add_right_cancel ((hw t).symm.trans (read t))

end Topology.IrrationalTorus
