/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.GroupPathSectionSpace
public import MathlibExt.Topology.HomotopyGroups
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic

/-! # Nonempty isomorphic fibers without a global section -/
noncomputable section
open CategoryTheory TopCat ContinuousMap Topology Function
universe u

namespace PathFiberSection
variable {X G : TopCat.{u}} [Group G] [IsTopologicalGroup G] (f : X ⟶ G) (x : X)
local notation "π" => homotopyFiberToTotal f 1
local notation "Layer" => {v : homotopyFiber f 1 // π v = x}
local notation "Ω" => Path (1 : G) 1

/-- **One chosen path identifies one strict fiber with the based loop space.**
At a single source point, a path from its image to the identity of the group gives a
homeomorphism from the strict fiber of the projection over that source point to the
based loop space. No global section is required.

Source: Derived here for topological-group-valued maps in the actual path-space model.
See A. Hatcher, *Algebraic Topology*, author's online edition, §4.3, pp. 407, 412 and
Exercise 22 on p. 420 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public def fiberChart (q : Path (f x) 1) : Layer ≃ₜ Ω := by
  let read (z : Layer) : Ω := ⟨q.toContinuousMap⁻¹ * trace f z.val, by
    change (q 0)⁻¹ * trace f z.val 0 = 1; rw [q.source, trace_start, z.2, inv_mul_cancel], by
    change (q 1)⁻¹ * trace f z.val 1 = 1; rw [q.target, trace_end, inv_one, mul_one]⟩
  have c : Continuous read := by
    apply continuous_induced_rng.mpr; apply continuous_of_continuous_uncurry
    exact ((q.continuous.comp continuous_snd).inv).mul (continuous_eval.comp
      (((trace f).continuous.comp
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
  let prod : C(Ω, C(unitInterval, G)) := ⟨fun l ↦ q.toContinuousMap * l.toContinuousMap, by
    have hc : Continuous (fun l : Ω ↦ l.toContinuousMap) := continuous_induced_dom
    apply continuous_of_continuous_uncurry; exact (q.continuous.comp continuous_snd).mul
      (continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd))⟩
  let a := ContinuousMap.const Ω x
  have start (l : Ω) : prod l 0 = f (a l) := by
    change q 0 * l 0 = f x; rw [q.source, l.source, mul_one]
  have stop (l : Ω) : prod l 1 = 1 := by change q 1 * l 1 = 1; rw [q.target, l.target, mul_one]
  let put := assembleFamily (W := TopCat.of Ω) f a prod start stop
  have base (l) : π (put l) = x := assemble_base ..
  have val (l) : trace f (put l) = prod l := assemble_trace ..
  refine { toFun := read, invFun := fun l ↦ ⟨put l, base l⟩, continuous_toFun := c,
           continuous_invFun := put.continuous.subtype_mk _, left_inv := ?_, right_inv := ?_ }
  · intro z; apply Subtype.ext; apply point_ext f ((base (read z)).trans z.2.symm)
    rw [val]; ext t; exact mul_inv_cancel_left _ _
  · intro l; apply Path.ext; funext t; change (q t)⁻¹ * trace f (put l) t = l t
    rw [val]; exact inv_mul_cancel_left _ _

public theorem fiberChart_apply (q : Path (f x) 1) (z : Layer) (t) :
    fiberChart f x q z t = (q t)⁻¹ * trace f z.val t := by rfl

/-- **The circle path projection has loop-space fibers but no global section.**
For the identity map of the geometric circle, each individual fiber of the path-space
projection is homeomorphic to the loop space at one. Nevertheless the projection has
no strict continuous section.

Source: Derived here for topological-group-valued maps in the actual path-space model.
See A. Hatcher, *Algebraic Topology*, author's online edition, §4.3, pp. 407, 412 and
Exercise 22 on p. 420 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem circle_no_section :
    let X := TopCat.of Circle
    let f := 𝟙 X
    (∀ x, Nonempty ({v : homotopyFiber f 1 // homotopyFiberToTotal f 1 v = x} ≃ₜ Path
      (1 : Circle) 1)) ∧
      ¬Nonempty {s : C(X, homotopyFiber f 1) // RightInverse s (homotopyFiberToTotal f 1)} := by
  intro X f; refine ⟨fun x ↦ ⟨fiberChart f x (PathConnectedSpace.somePath _ _)⟩, ?_⟩
  intro sec; have H := (section_iff f).mp sec
  have ctr : ContractibleSpace Circle := (contractible_iff_id_nullhomotopic Circle).mpr ⟨1, H⟩
  obtain ⟨e⟩ := MathlibExt.Topology.HomotopyGroupsWanted.Topology.pi1_circle_mulEquiv_int
  have ht : Subsingleton (HomotopyGroup.Pi 1 Circle (1 : Circle)) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton_congr.mpr inferInstance
  exact (not_subsingleton (α := Multiplicative ℤ)) (e.toEquiv.subsingleton_congr.mp ht)

end PathFiberSection
end
