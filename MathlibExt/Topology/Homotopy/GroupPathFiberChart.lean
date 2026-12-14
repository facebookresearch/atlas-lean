/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.GroupPathSections
import Mathlib.Tactic

/-! # Strict loop coordinates from a section -/
noncomputable section
open CategoryTheory ContinuousMap Topology TopCat Function
universe u

namespace PathFiberSection
variable {X G : TopCat.{u}} [Group G] [IsTopologicalGroup G] (f : X ⟶ G)
local notation "F" => homotopyFiber f 1
local notation "π" => homotopyFiberToTotal f 1
local notation "Sections " A:arg h:arg =>
  {v : C(A, homotopyFiber h 1) // Function.RightInverse v (homotopyFiberToTotal h 1)}
local notation "Ω" => Path (1 : G) 1
variable (s : Sections X f)

private def normalized (z : F) : Ω where
  toContinuousMap := (trace f (s.val (π z)))⁻¹ * trace f z
  source' := by
    change ((trace f (s.val (π z)) 0)⁻¹ * (trace f z 0)) = 1
    rw [trace_start, trace_start, s.2, inv_mul_cancel]
  target' := by
    change ((trace f (s.val (π z)) 1)⁻¹ * (trace f z 1)) = 1
    simp only [trace_end, inv_one, mul_one]

private lemma cmul {W : Type*} [TopologicalSpace W] (a b : W → C(unitInterval, G))
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun w ↦ a w * b w) := by
  apply continuous_of_continuous_uncurry
  exact (continuous_eval.comp ((ha.comp continuous_fst).prodMk continuous_snd)).mul
    (continuous_eval.comp ((hb.comp continuous_fst).prodMk continuous_snd))

private lemma cinv {W : Type*} [TopologicalSpace W] (a : W → C(unitInterval, G))
    (ha : Continuous a) :
    Continuous (fun w ↦ (a w)⁻¹) := by
  apply continuous_of_continuous_uncurry
  exact (continuous_eval.comp ((ha.comp continuous_fst).prodMk continuous_snd)).inv

private lemma cnormalized : Continuous (normalized f s) := by
  apply continuous_induced_rng.mpr
  exact cmul _ _ (cinv _ ((trace f).continuous.comp (s.val.continuous.comp (π).hom.continuous)))
    (trace f).continuous

private def restoreTrace : C(X × Ω, C(unitInterval, G)) :=
  ⟨fun v ↦ trace f (s.val v.1) * v.2.toContinuousMap,
  cmul _ _ ((trace f).continuous.comp (s.val.continuous.comp continuous_fst))
    (continuous_induced_dom.comp continuous_snd)⟩

private def restore : C(X × Ω, F) :=
  assembleFamily (W := TopCat.of (X × Ω)) f .fst (restoreTrace f s)
  (fun v ↦ by change trace f (s.val v.1) 0 * v.2 0 = f v.1; rw
    [trace_start, s.2, v.2.source, mul_one])
  (fun v ↦ by change trace f (s.val v.1) 1 * v.2 1 = 1; rw [trace_end, v.2.target, mul_one])

private lemma restore_base (v : X × Ω) : π (restore f s v) = v.1 := assemble_base ..

private lemma restore_read (v : X × Ω) (t) : trace f (restore f s v) t = trace f
    (s.val v.1) t * v.2 t :=
  DFunLike.congr_fun (assemble_trace (W := TopCat.of (X × Ω)) f .fst (restoreTrace f s) _ _ v) t

/-- **A section gives strict product coordinates for the group-valued homotopy fiber.**
For a map into a topological group and a chosen section, the homotopy fiber is
homeomorphic over the source to its product with the based loop space. At each time
the loop coordinate is the inverse of the section path times the stored path.

Source: Derived here for topological-group-valued maps in the actual path-space model.
See A. Hatcher, *Algebraic Topology*, author's online edition, §4.3, pp. 407, 412 and
Exercise 22 on p. 420 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public def chart : F ≃ₜ X × Ω where
  toFun z := (π z, normalized f s z)
  invFun := restore f s
  continuous_toFun := (π).hom.continuous.prodMk (cnormalized f s)
  continuous_invFun := (restore f s).continuous
  left_inv z := by
    apply point_ext f (restore_base f s _); ext t; rw [restore_read]
    exact mul_inv_cancel_left _ _
  right_inv v := by
    apply Prod.ext (restore_base f s v); apply Path.ext; funext t
    change (trace f (s.val (π (restore f s v))) t)⁻¹ * trace f (restore f s v) t = v.2 t
    rw [restore_base, restore_read, inv_mul_cancel_left]

public theorem chart_base (z : F) : (chart f s z).1 = π z := by rfl

public theorem chart_loop (z : F) (t) : (chart f s z).2 t = (trace f (s.val
    (π z)) t)⁻¹ * trace f z t := by rfl

public theorem chart_symm_base (x : X) (l : Ω) : π ((chart f s).symm (x, l)) = x := restore_base ..

public theorem chart_symm_trace (x : X) (l : Ω) (t) : trace f ((chart f s).symm
    (x, l)) t = trace f (s.val x) t * l t := restore_read ..

public theorem chart_section (x : X) : chart f s (s.val x) = (x, Path.refl 1) := by
  apply Prod.ext; · rw [chart_base, s.2]
  apply Path.ext; funext t; rw [chart_loop, s.2, inv_mul_cancel]; rfl

/-- **Changing a path-fiber section acts by left multiplication on the loop coordinate.**
On changing from one section to another, the new coordinate is obtained by multiplying
the old coordinate on the left by the inverse of the new section path times the old
section path. This is pointwise multiplication in the possibly nonabelian target.

Source: Derived here for topological-group-valued maps in the actual path-space model.
See A. Hatcher, *Algebraic Topology*, author's online edition, §4.3, pp. 407, 412 and
Exercise 22 on p. 420 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem transition (r : Sections X f) (x : X) (l : Ω) (t) :
    (chart f r ((chart f s).symm (x, l))).2 t = ((trace f (r.val x) t)⁻¹ * trace f
      (s.val x) t) * l t := by
  rw [chart_loop, chart_symm_base, chart_symm_trace, mul_assoc]

/-- **Strict product triviality of a group-valued homotopy fiber.**
The projection in the actual path-space model admits a homeomorphism to the product
with the based loop space, commuting exactly with projection to the source, if and
only if it has a continuous right inverse.

Source: Derived here for topological-group-valued maps in the actual path-space model.
See A. Hatcher, *Algebraic Topology*, author's online edition, §4.3, pp. 407, 412 and
Exercise 22 on p. 420 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem product_iff : (∃ e : F ≃ₜ X × Ω, ∀ z, (e z).1 = π z) ↔ Nonempty (Sections X f) := by
  refine ⟨?_, fun ⟨a⟩ ↦ ⟨chart f a, chart_base f a⟩⟩
  rintro ⟨e, h⟩; let a : C(X, F) :=
    (ContinuousMap.ofClass e.symm).comp ((ContinuousMap.id X).prodMk (.const X (Path.refl (1 : G))))
  refine ⟨⟨a, fun x ↦ ?_⟩⟩; rw [← h]; exact congrArg Prod.fst (e.apply_symm_apply (x, Path.refl 1))

end PathFiberSection
end
