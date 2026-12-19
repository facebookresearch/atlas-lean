/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.FreeLoopEvaluation
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition

/-!
# Fundamental groups of compact-open mapping spaces under evaluation

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.1, Lemma 1.19, p. 37 and Exercise 20, p. 40.
-/

public noncomputable section

open Topology ContinuousMap FundamentalGroup
open scoped unitInterval

namespace FundamentalGroup.Evaluation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private abbrev ev (x : X) : C(C(X, Y), Y) := ⟨fun f => f x, continuous_eval_const x⟩

/-- **The evaluation subgroup at a continuous map.**
Evaluate loops in the compact-open mapping space based at a specified map at a fixed
source point. Their classes form the image subgroup in the fundamental group of the
target at the image point.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Lemma 1.19, p. 37, for the basepoint track of a homotopy.
The identity-map case is posed as an exercise in §1.1, Exercise 20, p. 40. The subgroup
at an arbitrary map with the compact-open topology is defined here. -/
@[expose] def subgroup (f : C(X, Y)) (x : X) : Subgroup (FundamentalGroup Y (f x)) :=
  (map (⟨fun g => g x, continuous_eval_const x⟩ : C(C(X, Y), Y)) f).range

/-- **Evaluation at a map centralizes its induced fundamental group.**
Every class obtained by evaluating a loop in the compact-open mapping space commutes
with the image of every based loop from the source. This holds for any spaces: only the
loop parameter interval, not the source of the maps, is required to be locally compact.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Lemma 1.19, p. 37, for the basepoint-track identity.
Centrality at the identity is posed as an exercise in §1.1, Exercise 20, p. 40. The
compact-open centralizer bound for an arbitrary map is derived here. -/
theorem le_centralizer (f : C(X, Y)) (x : X) :
    subgroup f x ≤ Subgroup.centralizer (map f x).range := by
  rintro _ ⟨v, rfl⟩; apply Subgroup.mem_centralizer_iff.mpr; rintro _ ⟨u, rfl⟩
  let a := loopRepresentative u
  let p := loopRepresentative v
  let b := a.map f.continuous
  let c := p.map (ev x).continuous
  let restrictLoop : C(C(X, Y), FreeLoop.Space Y) :=
    ⟨fun g => FreeLoop.ofPath (a.map g.continuous),
      (continuous_precomp a.toContinuousMap).subtype_mk _⟩
  let P : Path (FreeLoop.ofPath b) (FreeLoop.ofPath b) := p.map restrictLoop.continuous
  have tr : (P.map (FreeLoop.eval Y).continuous).cast b.source.symm b.source.symm = c := by
    ext t; change (p t) (a 0) = (p t) x; rw [a.source]
  have h := (FreeLoop.exists_path_iff b b c).mp ⟨P, tr ▸ Path.Homotopic.refl c⟩
  have hu : fromPath (Path.Homotopic.Quotient.mk b) = map f x u := by
    change (FundamentalGroupoid.map f).mapEnd _ (fromPath (Path.Homotopic.Quotient.mk a)) = _
    rw [fromPath_loopRepresentative]; rfl
  have hv : fromPath (Path.Homotopic.Quotient.mk c) = map (ev x) f v := by
    change (FundamentalGroupoid.map (ev x)).mapEnd _ (fromPath (Path.Homotopic.Quotient.mk p)) = _
    rw [fromPath_loopRepresentative]; rfl
  rw [← hu, ← hv]; apply CategoryTheory.End.ext; exact (Path.Homotopic.Quotient.eq.mpr h).symm

/-- **Loops of self-maps at the identity evaluate in the center.**
The track of a point under a self-homotopy of the identity represents a central element
of its fundamental group. In fact the image of the whole fundamental group of the
compact-open self-map space based at the identity lies in the center.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 20, p. 40, for a homotopy of the identity; the compact-open
subgroup bound is derived here using the basepoint-track argument of Lemma 1.19, p. 37. -/
theorem id_le_center (x : X) : subgroup (ContinuousMap.id X) x ≤
    Subgroup.center (FundamentalGroup X x) := by
  intro v hv; apply Subgroup.mem_center_iff.mpr; intro u
  exact Subgroup.mem_centralizer_iff.mp (le_centralizer (ContinuousMap.id X) x hv) u
    ⟨u, DFunLike.congr_fun ((mapOfEq_rfl (ContinuousMap.id X) x).symm.trans (mapOfEq_id x rfl)) u⟩

/-- **The basepoint track of a self-homotopy belongs to the evaluation image.**
A homotopy from a map back to itself gives a loop in its compact-open mapping space.
Evaluating that loop realizes the class of the original parametrized basepoint track.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 20, p. 40, for self-homotopies of the identity. The image
statement at an arbitrary map is derived here. -/
theorem homotopy_track_mem (f : C(X, Y)) (x : X) (H : f.Homotopy f) :
    fromPath (Path.Homotopic.Quotient.mk (H.evalAt x)) ∈ subgroup f x := by
  let p : Path f f := ⟨H.curry, H.curry_zero, H.curry_one⟩
  exact ⟨fromPath (Path.Homotopic.Quotient.mk p), rfl⟩

/-- **Evaluation classes are precisely self-homotopy tracks for a locally compact source.**
At a map out of a locally compact space, an element of the target fundamental group
lies in the evaluation image if and only if it is the basepoint track of an actual
self-homotopy of that map.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 20, p. 40, for centrality of identity-map tracks. The exact
compact-open image description for locally compact sources is derived here. -/
theorem mem_iff_selfHomotopy [LocallyCompactSpace X] (f : C(X, Y)) (x : X)
    (q : FundamentalGroup Y (f x)) : q ∈ subgroup f x ↔
      ∃ H : f.Homotopy f, fromPath (Path.Homotopic.Quotient.mk (H.evalAt x)) = q := by
  refine ⟨?_, fun ⟨H, eq⟩ => eq ▸ homotopy_track_mem f x H⟩
  rintro ⟨v, rfl⟩; let p := loopRepresentative v
  let H : f.Homotopy f :=
    { toContinuousMap := p.toContinuousMap.uncurry
      map_zero_left := fun z => DFunLike.congr_fun p.source z
      map_one_left := fun z => DFunLike.congr_fun p.target z }
  exact ⟨H, congrArg (map (ev x) f) (fromPath_loopRepresentative v)⟩

/-- **A self-homotopy of the identity traces a central fundamental-group element.**
At each point its time track, with the given parametrization and endpoints, represents
a class in the center of the fundamental group at that point.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 20, p. 40; see Lemma 1.19, p. 37. -/
theorem id_track_mem_center (x : X) (H : (ContinuousMap.id X).Homotopy (ContinuousMap.id X)) :
    fromPath (Path.Homotopic.Quotient.mk (H.evalAt x)) ∈ Subgroup.center (FundamentalGroup X x) :=
  id_le_center x (homotopy_track_mem _ _ H)

/-- **Moving the map transports its evaluation subgroup.**
Along a path of maps in the compact-open topology, basepoint change by the evaluated
path takes the evaluation subgroup at the initial map exactly to that at the final map.
No path is chosen in the target independently of the given path of maps.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Lemma 1.19, p. 37, for basepoint tracks. The transport
formula for evaluation subgroups is derived here. -/
theorem transport_subgroup {f g : C(X, Y)} (P : Path f g) (x : X) :
    (subgroup f x).map
      (fundamentalGroupMulEquivOfPath (P.map (continuous_eval_const x))).toMonoidHom =
        subgroup g x := by
  ext u; constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨fundamentalGroupMulEquivOfPath P v,
      map_fundamentalGroupMulEquivOfPath (ev x) P v⟩
  · rintro ⟨v, rfl⟩; obtain ⟨w, rfl⟩ := (fundamentalGroupMulEquivOfPath P).surjective v
    exact ⟨map (ev x) f w, ⟨w, rfl⟩, (map_fundamentalGroupMulEquivOfPath (ev x) P w).symm⟩

/-- **Nullhomotopic maps have full evaluation subgroup.**
If a map is homotopic to a constant, every based class in its target is realized by
evaluation. This asserts surjectivity onto the full target fundamental group, not that
all loops of maps with a given evaluation are homotopic.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Lemma 1.19, p. 37, for transport along a homotopy. The
surjectivity statement for nullhomotopic maps is derived here. -/
theorem eq_top_of_homotopic_const {f : C(X, Y)} {y : Y}
    (h : (ContinuousMap.const X y).Homotopic f) (x : X) : subgroup f x = ⊤ := by
  obtain ⟨H⟩ := h
  let P : Path (ContinuousMap.const X y) f := ⟨H.curry, H.curry_zero, H.curry_one⟩
  rw [← transport_subgroup P x]; apply top_unique; intro u _
  let e := fundamentalGroupMulEquivOfPath (P.map (ev x).continuous)
  obtain ⟨v, rfl⟩ := e.surjective u
  refine ⟨v, ?_, rfl⟩
  let q : Path (ContinuousMap.const X y) (ContinuousMap.const X y) :=
    (loopRepresentative v).map (continuous_const' (X := X))
  exact ⟨fromPath (Path.Homotopic.Quotient.mk q), fromPath_loopRepresentative v⟩

end FundamentalGroup.Evaluation
