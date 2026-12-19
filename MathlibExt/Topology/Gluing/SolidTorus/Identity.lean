/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Gluing.SolidTorus.Hemispheres
import Mathlib.Tactic

/-!
# The identity double of a solid torus
-/

public noncomputable section
open Set Metric Topology Function
namespace Topology.SolidTorusGluing
local notation "D" => closedBall (0 : ℂ) 1
local notation "V" => Circle × D
local notation "T" => Circle × Circle
local notation "S" => sphere (0 : WithLp 2 (ℂ × ℝ)) 1
local notation "ι" => Homeomorph.refl T

private def chart (n : Bool) : C(V, Circle × S) :=
  ⟨fun p => (p.1, hemisphere n p.2),
    continuous_fst.prodMk ((continuous_hemisphere n).comp continuous_snd)⟩
private lemma chart_inj (n : Bool) : Injective (chart n) := fun _ _ h =>
  Prod.ext (congrArg (fun p : Circle × S => p.1) h) (hemisphere_inj n (congrArg Prod.snd h))
private lemma chart_cover (y : Circle × S) : y ∈ range (chart true) ∨ y ∈ range (chart false) := by
  rcases hemispheres_cover y.2 with ⟨b, h⟩ | ⟨b, h⟩
  · exact Or.inl ⟨(y.1, b), Prod.ext rfl h⟩
  · exact Or.inr ⟨(y.1, b), Prod.ext rfl h⟩
private lemma chart_cross (p q : V) : chart true p = chart false q ↔
    ∃ b, p = rim b ∧ q = rim (ι b) := by
  constructor
  · intro e; have hl := congrArg (fun z : Circle × S => z.1) e
    obtain ⟨hb, hn⟩ := (meets p.2 q.2).mp (congrArg Prod.snd e)
    refine ⟨(p.1, ⟨p.2.val, mem_sphere_zero_iff_norm.mpr hn⟩), rfl, Prod.ext hl.symm hb.symm⟩
  · rintro ⟨b, rfl, rfl⟩; exact Prod.ext rfl ((meets ..).mpr ⟨rfl, Circle.norm_coe b.2⟩)

/-- **Gluing two solid tori by the identity gives a circle times a two-sphere.**
Identify the boundaries of two copies of $S^1\times D^2$ by $(u,v)\mapsto(u,v)$. Their quotient
is homeomorphic to $S^1\times S^2$, with the longitude unchanged and the two meridian disks
sent to the upper and lower hemispheres in $\mathbb C\oplus_2\mathbb R$.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.23, printed p. 123. The marked coordinate formula is derived here. -/
def identityDouble : Space ι ≃ₜ Circle × S :=
  recognize ι (chart true) (chart false) (chart_inj true) (chart_inj false) chart_cover chart_cross

lemma identity_left (p : V) : identityDouble (left ι p) = (p.1, hemisphere true p.2) := by rfl
lemma identity_right (p : V) : identityDouble (right ι p) = (p.1, hemisphere false p.2) := by rfl

lemma identity_seam (p : T) : (identityDouble (left ι (rim p))).2.val =
    WithLp.toLp 2 ((p.2 : ℂ), (0 : ℝ)) := by
  rw [identity_left]; simp [hemisphere, rim]

lemma identity_cores (u : Circle) :
    (identityDouble (left ι (u, ⟨0, mem_closedBall_self zero_le_one⟩))).2.val =
      WithLp.toLp 2 (0, 1) ∧
    (identityDouble (right ι (u, ⟨0, mem_closedBall_self zero_le_one⟩))).2.val =
      WithLp.toLp 2 (0, -1) := by
  rw [identity_left, identity_right]; simp [hemisphere]

end Topology.SolidTorusGluing
