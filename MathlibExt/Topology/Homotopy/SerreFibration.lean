/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Serre fibrations

A Serre fibration lifts homotopies parametrized by a closed disk, including the disk
of dimension zero. We use the interval as the first coordinate, as in `liftHomotopy`.

Reference: A. Hatcher, *Algebraic Topology*, §4.2, discussion of Theorem 4.41.
-/

@[expose] public section

open unitInterval

namespace ContinuousMap

variable {E B Y : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Y]

/-- A continuous map is a Serre fibration if each homotopy parametrized by a closed disk
admits a jointly continuous lift extending the prescribed lift at time zero. -/
def IsSerreFibration (p : C(E, B)) : Prop :=
  ∀ (n : ℕ) (g : C(TopCat.disk.{0} n, E)) (H : C(I × TopCat.disk.{0} n, B)),
    (∀ x, H (0, x) = p (g x)) → ∃ L : C(I × TopCat.disk.{0} n, E),
      (∀ x, L (0, x) = g x) ∧ ∀ z, p (L z) = H z

/-- Composites of Serre fibrations are Serre fibrations. -/
theorem IsSerreFibration.comp {p : C(E, B)} {q : C(B, Y)}
    (hq : q.IsSerreFibration) (hp : p.IsSerreFibration) : (q.comp p).IsSerreFibration := by
  intro n g H h
  obtain ⟨K, hK₀, hK⟩ := hq n (p.comp g) H h
  obtain ⟨L, hL₀, hL⟩ := hp n g K hK₀
  exact ⟨L, hL₀, fun z ↦ (congrArg q (hL z)).trans (hK z)⟩

/-- A Serre fibration lifts a path starting at any prescribed point above its initial value.
This is disk lifting in dimension zero; no uniqueness or final point is required. -/
theorem IsSerreFibration.exists_path_lift {p : C(E, B)} (hp : p.IsSerreFibration)
    (γ : C(I, B)) (e : E) (he : γ 0 = p e) :
    ∃ l : C(I, E), l 0 = e ∧ ∀ t, p (l t) = γ t := by
  let x : TopCat.disk.{0} 0 := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨L, h₀, hL⟩ := hp 0 (.const _ e) (γ.comp .fst) (fun _ ↦ he)
  exact ⟨L.comp ((ContinuousMap.id I).prodMk (.const I x)), h₀ x, fun t ↦ hL (t, x)⟩

/-- A covering map is a Serre fibration, by its homotopy lifting theorem. -/
theorem isSerreFibration_of_isCoveringMap {p : C(E, B)} (hp : IsCoveringMap p) :
    p.IsSerreFibration := by
  intro n g H h
  exact ⟨hp.liftHomotopy H g h, hp.liftHomotopy_zero H g h,
    congrFun (hp.liftHomotopy_lifts H g h)⟩

end ContinuousMap
