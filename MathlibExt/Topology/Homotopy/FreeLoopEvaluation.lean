/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.LoopRepresentatives
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Topology.Algebra.Algebra

/-!
# Prescribed basepoint tracks in the free loop space

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.1, Lemma 1.19, p. 37, and Exercises 6 and 20, pp. 38 and 40.
-/

public noncomputable section

open Topology FundamentalGroup Path.Homotopic
open scoped unitInterval

namespace FreeLoop

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- **The free loop space in the interval model.**
Its points are continuous interval maps with equal endpoint values, with the subspace
topology from the compact-open mapping space. The common endpoint is allowed to move.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 6, p. 38, for conjugacy and free homotopy classes of maps
from the circle. The compact-open interval model is used here. -/
abbrev Space (X : Type*) [TopologicalSpace X] := {f : C(I, X) // f 0 = f 1}

abbrev ofPath (a : Path x x) : Space X := ⟨a.toContinuousMap, a.source.trans a.target.symm⟩

abbrev eval (X : Type*) [TopologicalSpace X] : C(Space X, X) :=
  ⟨fun l => l.val 0, (continuous_eval_const 0).comp continuous_subtype_val⟩

-- Forget only the endpoints' definitional casts, not the parametrization of the track.
private def track {a : Path x x} {b : Path y y} (P : Path (ofPath a) (ofPath b)) : Path x y :=
  (P.map (eval X).continuous).cast a.source.symm b.source.symm

private lemma square {a : Path x x} {b : Path y y} (P : Path (ofPath a) (ofPath b)) :
    (a.trans (track P)).Homotopic ((track P).trans b) := by
  let H : a.toContinuousMap.Homotopy b.toContinuousMap :=
    { toFun := fun z => (P z.1).val z.2
      continuous_toFun := continuous_eval.comp
        ((continuous_subtype_val.comp (P.continuous.comp continuous_fst)).prodMk continuous_snd)
      map_zero_left := fun t => congrArg (fun q : Space X => q.val t) P.source
      map_one_left := fun t => congrArg (fun q : Space X => q.val t) P.target }
  obtain ⟨G⟩ := Path.Homotopic.map_trans_evalAt H Path.id
  refine ⟨(G.pathCast a.source.symm b.target.symm).cast ?_ ?_⟩
  · ext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs with h
    · rfl
    · exact (P _).property.symm
  · ext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs <;> rfl

-- An endpoint-fixed deformation of a based loop is a path of free loops with constant track.
private def slide {a b : Path x x} (H : a.Homotopy b) : Path (ofPath a) (ofPath b) where
  toFun t := ofPath (H.eval t)
  continuous_toFun := H.toHomotopy.curry.continuous.subtype_mk _
  source' := congrArg ofPath H.eval_zero
  target' := congrArg ofPath H.eval_one

private lemma slide_track {a b : Path x x} (H : a.Homotopy b) (t : I) :
    (eval X) (slide H t) = x := H.source t

-- Move the starting point of a loop along an initial segment of a path.
private def initialPart (c : Path x y) (t : I) : Path x (c t) where
  toFun s := c (s * t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private def moving (a : Path x x) (c : Path x y) (t : I) : Path (c t) (c t) :=
  ((initialPart c t).symm.trans a).trans (initialPart c t)

private lemma moving_cont (a : Path x x) (c : Path x y) :
    Continuous fun t => ofPath (moving a c t) := by
  apply Continuous.subtype_mk; apply ContinuousMap.continuous_of_continuous_uncurry
  have hp : Continuous ↿(initialPart c) := c.continuous.comp (continuous_snd.mul continuous_fst)
  have ha : Continuous (fun z : I × I => a z.2) := a.continuous.comp continuous_snd
  have hc := Path.trans_continuous_family (fun t => (initialPart c t).symm)
    (Path.symm_continuous_family _ hp) (fun _ : I => a) ha
  exact Path.trans_continuous_family (fun t => (initialPart c t).symm.trans a) hc (initialPart c) hp

private def conjugated (a : Path x x) (c : Path x y) : Path y y := (c.symm.trans a).trans c

private lemma moving_zero (a : Path x x) (c : Path x y) :
    ofPath (moving a c 0) = ofPath (conjugated a (Path.refl x)) := by
  apply Subtype.ext; ext s
  simp only [moving, conjugated, Path.coe_toContinuousMap, Path.trans_apply]
  split_ifs <;> simp [initialPart]

private lemma moving_one (a : Path x x) (c : Path x y) :
    ofPath (moving a c 1) = ofPath (conjugated a c) := by
  apply Subtype.ext; ext s
  simp only [moving, conjugated, Path.coe_toContinuousMap, Path.trans_apply]
  split_ifs <;> simp [initialPart]

private def travel (a : Path x x) (c : Path x y) :
    Path (ofPath (conjugated a (Path.refl x))) (ofPath (conjugated a c)) :=
  ⟨⟨fun t => ofPath (moving a c t), moving_cont a c⟩, moving_zero a c, moving_one a c⟩

/-- **Free loop paths with a prescribed basepoint track.**
Two parametrized loops can be joined in the compact-open free loop space with a specified
homotopy class of basepoint tracks exactly when that class intertwines the loop classes.
The loops may start at different points. On the right, paths are composed chronologically.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Lemma 1.19 and proof, p. 37, for transport along the
basepoint track. Free loop conjugacy is posed as an exercise in §1.1, Exercise 6, p. 38.
The prescribed-track formulation for compact-open interval loops is derived here. -/
theorem exists_path_iff (a : Path x x) (b : Path y y) (c : Path x y) :
    (∃ P : Path (ofPath a) (ofPath b),
      ((P.map (eval X).continuous).cast a.source.symm b.source.symm).Homotopic c) ↔
      (a.trans c).Homotopic (c.trans b) := by
  constructor
  · rintro ⟨P, h⟩
    exact ((Path.Homotopic.refl a).hcomp h.symm).trans
      ((square P).trans (h.hcomp (Path.Homotopic.refl b)))
  · intro h
    have start : a.Homotopic (conjugated a (Path.refl x)) := by
      apply Path.Homotopic.Quotient.eq.mp; simp [conjugated]
    have finish : (conjugated a c).Homotopic b := by
      have e := Path.Homotopic.Quotient.eq.mpr h
      apply Path.Homotopic.Quotient.eq.mp
      simpa [conjugated, ← Path.Homotopic.Quotient.trans_assoc] using
        congrArg (fun z => (Path.Homotopic.Quotient.mk c.symm).trans z) e
    let P := ((slide start.some).trans (travel a c)).trans (slide finish.some)
    refine ⟨P, ?_⟩
    have eq : track P = ((Path.refl x).trans c).trans (Path.refl y) := by
      ext t; simp only [track, Path.cast_coe, P, Path.map_trans, Path.trans_apply]; split_ifs
      all_goals first | apply slide_track | exact (moving a c _).source
    rw [show (P.map (eval X).continuous).cast a.source.symm b.source.symm = track P from rfl, eq]
    exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans c)

/-- **The evaluation image at a free loop is its centralizer in the fundamental group.**
At a based loop considered as a point of the free loop space, evaluation sends the
fundamental group of that mapping space onto exactly the elements commuting with the
loop class. This is an equality of subgroups, not an assertion that evaluation is injective.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Lemma 1.19, p. 37, for basepoint transport. Conjugacy
of freely homotopic loops is posed as an exercise in §1.1, Exercise 6, p. 38. The exact
image of the free loop evaluation homomorphism is derived here. -/
theorem evaluation_range (a : Path x x) :
    (mapOfEq (eval X) (x := ofPath a) a.source).range =
      Subgroup.centralizer {fromPath (Path.Homotopic.Quotient.mk a)} := by
  ext q; rw [Subgroup.mem_centralizer_iff]; simp only [Set.mem_singleton_iff, forall_eq]
  let c := loopRepresentative q
  have Q := fromPath_loopRepresentative q
  let v := fromPath (Path.Homotopic.Quotient.mk a)
  have comm : v * q = q * v ↔
      (a.trans c).Homotopic (c.trans a) := by
    dsimp only [v]; conv_lhs => rw [← Q]
    exact eq_comm.trans ((CategoryTheory.End.ext_iff).trans Path.Homotopic.Quotient.eq)
  rw [comm, ← exists_path_iff]; constructor
  · rintro ⟨v, rfl⟩; refine ⟨loopRepresentative v, Path.Homotopic.Quotient.eq.mp ?_⟩
    exact congrArg FundamentalGroup.toPath ((fromPath_mapOfEq_loopRepresentative _ _ v).trans
      (fromPath_loopRepresentative _).symm)
  · rintro ⟨P, h⟩; refine ⟨fromPath (Path.Homotopic.Quotient.mk P), ?_⟩
    rw [mapOfEq_apply]; apply CategoryTheory.End.ext
    simpa [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_map, c] using
      (Path.Homotopic.Quotient.eq.mpr h).trans (mk_loopRepresentative q)

end FreeLoop
