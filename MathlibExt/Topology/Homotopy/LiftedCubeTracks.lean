/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.HomotopyGroupCovering
import Mathlib.Tactic

/-! # Covering homotopies of cubes whose entire boundary moves along one path -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval Topology.Homotopy
namespace HigherDeck
variable {E X N : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- **A covering lifts a cubical homotopy with its boundary track and both end cubes prescribed.**
Fix the initial and final lifted cubes. Suppose every point on the boundary
of the base cube traces the projection of a path between the two lifted basepoints.
There is a unique homotopy between the specified lifts projecting to the given homotopy
and having exactly that path on the boundary. The cube must have a nonempty index set.

Source: Derived in connection with the comparison posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 4, p. 358; covering homotopy property, Proposition 1.30, p. 60. -/
public theorem lift_cube_track [Nonempty N] (p : C(E, X)) (hp : IsCoveringMap p) {a b : E}
    (η : Path a b) (u : GenLoop N E a) (v : GenLoop N E b)
    (H : (p.comp u.val).Homotopy (p.comp v.val))
    (hh : ∀ t z, z ∈ Cube.boundary N → H (t, z) = p (η t)) :
    ∃! K : u.val.Homotopy v.val, (∀ t z, p (K (t, z)) = H (t, z)) ∧
      ∀ t z, z ∈ Cube.boundary N → K (t, z) = η t := by
  have h0 (z) : H (0, z) = p (u z) := H.apply_zero z
  let F := hp.liftHomotopy H.toContinuousMap u.val h0
  have lift (t z) : p (F (t, z)) = H (t, z) := congrFun (hp.liftHomotopy_lifts ..) (t, z)
  have zero (z) : F (0, z) = u z := hp.liftHomotopy_zero ..
  have sides (z) (hz : z ∈ Cube.boundary N) : (fun t ↦ F (t, z)) = η := by
    apply hp.eq_of_comp_eq (F.continuous.comp (continuous_id.prodMk continuous_const)) η.continuous
      _ (0 : I) ((zero z).trans ((u.2 z hz).trans η.source.symm))
    exact funext fun t ↦ (lift t z).trans (hh t z hz)
  obtain ⟨i⟩ : Nonempty N := inferInstance
  let z₀ : N → I := fun _ ↦ 0
  have hz₀ : z₀ ∈ Cube.boundary N := ⟨i, Or.inl rfl⟩
  have one : (fun z ↦ F (1, z)) = v := by
    apply hp.eq_of_comp_eq (F.continuous.comp (continuous_const.prodMk continuous_id))
      v.val.continuous
      _ z₀ ((congrFun (sides z₀ hz₀) 1).trans (η.target.trans (v.2 z₀ hz₀).symm))
    exact funext fun z ↦ (lift 1 z).trans (H.apply_one z)
  let K : u.val.Homotopy v.val := ⟨F, zero, congrFun one⟩
  refine ⟨K, ⟨lift, fun t z hz ↦ congrFun (sides z hz) t⟩, ?_⟩
  intro K' hk; ext ⟨t, z⟩
  have e := (hp.eq_liftHomotopy_iff' h0 K'.toContinuousMap).mpr
    ⟨funext (fun ⟨s, w⟩ ↦ hk.1 s w), K'.apply_zero⟩
  exact DFunLike.congr_fun e (t, z)

/-- **A boundary track between two cubical homotopy classes.**
The classes at the initial and final basepoints admit representative cubes and a homotopy
from the first representative to the second whose value at every boundary point and every
time is the corresponding value of the prescribed path.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.1, pp. 341–342, for change of basepoint in positive finite
dimension. The relation for an arbitrary cube index set is defined here. -/
@[expose]
public def Tracks {a b : X} (γ : Path a b) (u : HomotopyGroup N X a)
    (v : HomotopyGroup N X b) : Prop :=
  ∃ (w : GenLoop N X a) (z : GenLoop N X b), ⟦w⟧ = u ∧ ⟦z⟧ = v ∧
    ∃ H : w.val.Homotopy z.val, ∀ t x, x ∈ Cube.boundary N → H (t, x) = γ t

-- Replace the projection of a representative by a prescribed representative of the same
-- class downstairs, without changing the upstairs class.
private lemma matchRepresentative (p : C(E, X)) (hp : IsCoveringMap p) {e : E}
    (u : GenLoop N E e) (w : GenLoop N X (p e))
    (he : (⟦w⟧ : HomotopyGroup N X (p e)) = HomotopyGroup.mapOfEq p rfl ⟦u⟧) :
    ∃ v : GenLoop N E e, (⟦v⟧ : HomotopyGroup N E e) = ⟦u⟧ ∧ p.comp v.val = w.val := by
  obtain ⟨H⟩ : GenLoop.Homotopic (GenLoop.mapOfEq p rfl u) w := Quotient.exact he.symm
  have h0 (z) : H (0, z) = p (u z) := H.apply_zero z
  let F := hp.liftHomotopy H.toContinuousMap u.val h0
  have lift (t z) : p (F (t, z)) = H (t, z) := congrFun (hp.liftHomotopy_lifts ..) (t, z)
  have zero (z) : F (0, z) = u z := hp.liftHomotopy_zero ..
  have side (z) (hz : z ∈ Cube.boundary N) (t : I) : F (t, z) = e := by
    refine (hp.const_of_comp (g := fun s : I ↦ F (s, z))
      (F.continuous.comp (continuous_id.prodMk continuous_const)) ?_ t 0).trans
      ((zero z).trans (u.2 z hz))
    intro t t'; rw [lift, lift, H.eq_fst t hz, H.eq_fst t' hz]
  let v : GenLoop N E e := ⟨F.curry 1, fun z hz ↦ side z hz 1⟩
  have H' : GenLoop.Homotopic u v :=
    ⟨{ toFun := F
       continuous_toFun := F.continuous
       map_zero_left := zero
       map_one_left := fun _ ↦ rfl
       prop' := fun t z hz ↦ (side z hz t).trans (u.2 z hz).symm }⟩
  exact ⟨v, (Quotient.sound H').symm, ContinuousMap.ext fun z ↦ (lift 1 z).trans (H.apply_one z)⟩

/-- **Coverings detect boundary tracks for cubes with any nonempty index set.**
Fix a path upstairs and two cubical homotopy classes based at its endpoints. The classes
are related by a homotopy tracing that path on the boundary exactly when their projections
are related along the projected path. The index set may be a singleton or infinite.

Source: Derived in connection with the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 4, p. 358. -/
public theorem covering_tracks [Nonempty N] (p : C(E, X)) (hp : IsCoveringMap p) {a b : E}
    (η : Path a b) (u : HomotopyGroup N E a) (v : HomotopyGroup N E b) :
    Tracks (η.map p.continuous) (HomotopyGroup.mapOfEq p rfl u) (HomotopyGroup.mapOfEq p rfl v) ↔
      Tracks η u v := by
  constructor
  · induction u using Quotient.inductionOn with | h A => ?_
    induction v using Quotient.inductionOn with | h B => ?_
    rintro ⟨w, z, hw, hz, H, sides⟩
    obtain ⟨A', ha, ea⟩ := matchRepresentative p hp A w hw
    obtain ⟨B', hb, eb⟩ := matchRepresentative p hp B z hz
    obtain ⟨K, ⟨_, hk⟩, _⟩ := lift_cube_track p hp η A' B' (H.cast ea.symm eb.symm) sides
    exact ⟨A', B', ha, hb, K, hk⟩
  · rintro ⟨A, B, rfl, rfl, H, tr⟩
    refine ⟨GenLoop.mapOfEq p rfl A, GenLoop.mapOfEq p rfl B, rfl, rfl,
      (Homotopy.refl p).comp H, ?_⟩
    exact fun t z hz ↦ congrArg p (tr t z hz)

end HigherDeck
end
