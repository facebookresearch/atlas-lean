/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalTorus.Labels
public import MathlibExt.Topology.MetricSpace.OrbitQuotient
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic

/-!
# Every irrational-flow orbit is dense, but different orbits have distinct labels
-/

public noncomputable section
open Set Function Topology
namespace Topology.IrrationalTorus

local notation "T" => UnitAddCircle × UnitAddCircle
local notation "Space" a:arg => Quotient (@AddAction.orbitRel ℝ T _ (flow a))

lemma orbit_dense {a : ℝ} (ha : Irrational a) (z : T) : Dense (orbit a z) := by
  have h : (Homeomorph.addRight z) '' (leaf a : Set T) = orbit a z := by
    ext p; constructor
    · rintro ⟨v,hv,rfl⟩; apply (orbit_test ..).mpr; simpa using hv
    · intro hp; exact ⟨p-z,(orbit_test ..).mp hp,sub_add_cancel ..⟩
  rw [← h]; exact (Homeomorph.addRight z).surjective.denseRange.dense_image
    (Homeomorph.addRight z).continuous (dense_winding ha).2.2

lemma orbit_proper {a : ℝ} (ha : Irrational a) (z : T) : z+axis (1/2) ∉ orbit a z := by
  rw [orbit_test,add_sub_cancel_left]; intro h
  have eq : (turn 0,turn (1/2)) ∈ leaf a := h
  exact half_missing ha (by simpa [turn] using (lifted_mem a 0 _).mp eq)

lemma isometric (a : ℝ) : @IsIsometricVAdd ℝ T _ (flow a).toAddSemigroupAction.toVAdd :=
  @IsIsometricVAdd.mk ℝ T _ (flow a).toAddSemigroupAction.toVAdd
    (fun t => isometry_add_left (winding a t))

private lemma saturated {a : ℝ} (ha : Irrational a) {U : Set (Space a)} (op : IsOpen U)
    (n : U.Nonempty) : U = univ := by
  obtain ⟨q,hq⟩ := n; obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  have read := @AddAction.orbitRel.Quotient.isOpen_iff_infDist ℝ T _ (flow a) _ (isometric a) U
  obtain ⟨e,he,ball⟩ := read.mp op _ hq
  apply eq_univ_of_forall; intro p; obtain ⟨y,rfl⟩ := Quotient.exists_rep p; apply ball
  rw [@AddAction.orbitRel.Quotient.infDist_mk ℝ T _ (flow a) _ (isometric a) x y]
  have : (orbit a y).Nonempty := @AddAction.nonempty_orbit ℝ T _ (flow a) y
  exact ((Metric.mem_closure_iff_infDist_zero this).mp (orbit_dense ha y x)).trans_lt he

/-- **The space of irrational torus-flow orbits is nontrivial and indiscrete.**
Each orbit is a proper dense subset of the Hausdorff two-torus. The quotient retains distinct
points (the zero orbit and the orbit at vertical half a turn already differ), but every nonempty
open subset of that quotient is the entire space.

Source: Derived for the example requested in the problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.3x, printed p. 158;
29.1x(6), p. 157 gives the flow formula. -/
theorem orbit_indiscrete {a : ℝ} (ha : Irrational a) : IndiscreteTopology (Space a) ∧
    project a (axis (1/2)) ≠ project a 0 := by
  constructor
  · apply IndiscreteTopology.of_forall_inseparable; intro x y
    apply inseparable_iff_forall_isOpen.mpr; intro U op; by_cases h : U.Nonempty
    · rw [saturated ha op h]; simp
    · rw [not_nonempty_iff_eq_empty.mp h]; simp
  · intro e; have h := (orbit_test a 0 _).mpr ((same_orbit ..).mp e)
    exact orbit_proper ha 0 (by simpa using h)

end Topology.IrrationalTorus
