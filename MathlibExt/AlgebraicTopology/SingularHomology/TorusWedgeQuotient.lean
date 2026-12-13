/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.CubeBoundarySphere
public import MathlibExt.Topology.Covering.CyclicWedge
import MathlibExt.Topology.Homotopy.SphereSimplyConnected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

/-! # Collapsing the coordinate wedge of the two-torus -/
noncomputable section
open Set Function Topology Metric ContinuousMap
open scoped unitInterval
namespace TorusWedge
local notation "T" => UnitAddCircle × UnitAddCircle
local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "W" => CyclicWedgeCover.base (0 : UnitAddCircle)

private def turn (t : I) : UnitAddCircle := (t.val : UnitAddCircle)
private lemma turn_zero (t : I) : turn t = 0 ↔ t = 0 ∨ t = 1 := by
  by_cases h : t = 1
  · subst t; simp [turn, AddCircle.coe_period]
  · have ht : t.val < 1 := lt_of_le_of_ne t.2.2 (fun e ↦ h (Subtype.ext e))
    exact (AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨t.2.1, ht⟩).trans
      ⟨fun e ↦ Or.inl (Subtype.ext e), fun o ↦ congrArg Subtype.val (o.resolve_right h)⟩
private lemma turn_fiber {t u : I} (eq : turn t = turn u) (nt : turn t ≠ 0) : t = u := by
  have lt {s : I} (h : turn s ≠ 0) : s.val < 1 :=
    lt_of_le_of_ne s.2.2 (fun e ↦ h ((turn_zero s).mpr (Or.inr (Subtype.ext e))))
  apply Subtype.ext
  exact AddCircle.injOn_coe_Ico (1 : ℝ) 0
    (by simpa using And.intro t.2.1 (lt nt))
    (by simpa using And.intro u.2.1 (lt (eq ▸ nt))) eq
private lemma turn_onto (x : UnitAddCircle) : ∃ s, turn s = x := by
  obtain ⟨r, hr, e⟩ := AddCircle.eq_coe_Ico x; exact ⟨⟨r, hr.1, hr.2.le⟩, e⟩
private def square : C(Fin 2 → I, T) :=
  ⟨fun u ↦ (turn (u 0), turn (u 1)), by unfold turn; fun_prop⟩
private lemma square_q : IsQuotientMap square := by
  apply IsQuotientMap.of_surjective_continuous _ square.continuous
  rintro ⟨x, y⟩; obtain ⟨s, rfl⟩ := turn_onto x; obtain ⟨t, rfl⟩ := turn_onto y
  exact ⟨![s, t], rfl⟩
private lemma rim (z : Fin 2 → I) : square z ∈ W ↔ z ∈ Cube.boundary _ := by
  change turn (z 0) = 0 ∨ turn (z 1) = 0 ↔ ∃ i, z i = 0 ∨ z i = 1
  rw [turn_zero, turn_zero]; constructor
  · exact fun h ↦ h.elim (fun e ↦ ⟨0, e⟩) (fun e ↦ ⟨1, e⟩)
  · rintro ⟨i, h⟩; fin_cases i; exacts [Or.inl h, Or.inr h]
private lemma square_fiber {u v} (e : square u = square v) (h : square u ∉ W) : u = v := by
  funext i; fin_cases i
  · exact turn_fiber (congrArg Prod.fst e) (fun k ↦ h (Or.inl k))
  · exact turn_fiber (congrArg Prod.snd e) (fun k ↦ h (Or.inr k))

/-- **The quotient of the two-torus by its coordinate circles is a two-sphere.**
For any chosen point of the unit two-sphere there is a quotient map from the two-torus
whose fiber over that point is the two coordinate circles through the origin. Outside
that fiber the map identifies no distinct points.

Source: This is the quotient used in the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 12, p. 156. The choice of target mark is derived here. -/
public theorem exists_collapse (s : S) : ∃ q : C(T, S), IsQuotientMap q ∧
    (∀ x, q x = s ↔ x ∈ W) ∧ ∀ x y, q x = q y ↔ x = y ∨ x ∈ W ∧ y ∈ W := by
  obtain ⟨Q, hQ, pole, eq⟩ := Cube.exists_boundaryQuotientMap_sphere (n := 2) s
  have factors : FactorsThrough Q square := by
    intro a b e; apply (eq a b).mpr; by_cases h : square a ∈ W
    · exact Or.inr ⟨(rim a).mp h, (rim b).mp (e ▸ h)⟩
    · exact Or.inl (square_fiber e h)
  let q := square_q.lift Q factors
  have read (a) : q (square a) = Q a := DFunLike.congr_fun (square_q.lift_comp Q factors) a
  refine ⟨q, IsQuotientMap.of_surjective_continuous (fun y ↦ ?_) q.continuous, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := hQ.surjective y; exact ⟨_, read a⟩
  · intro x; obtain ⟨a, rfl⟩ := square_q.surjective x; rw [read, pole, rim]
  · intro x y; obtain ⟨a, rfl⟩ := square_q.surjective x; obtain ⟨b, rfl⟩ := square_q.surjective y
    rw [read, read, eq, rim, rim]; constructor
    · exact Or.imp (congrArg square) id
    · rintro (h | h); exacts [(eq ..).mp (factors h), Or.inr h]

/-- **The sphere identification of the torus wedge quotient is unique over the torus.**
For two quotient maps to the sphere that collapse just the coordinate wedge, there is a
unique homeomorphism of the target taking the image of every torus point under the first
map to its image under the second.

Source: Derived for the quotient posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 12, p. 156. -/
public theorem identification (q r : C(T, S)) (hq : IsQuotientMap q) (hr : IsQuotientMap r)
    (eq : ∀ x y, q x = q y ↔ x = y ∨ x ∈ W ∧ y ∈ W)
    (er : ∀ x y, r x = r y ↔ x = y ∨ x ∈ W ∧ y ∈ W) :
    ∃! e : S ≃ₜ S, ∀ x, e (q x) = r x := by
  have f : FactorsThrough r q := fun a b h ↦ (er a b).mpr ((eq a b).mp h)
  have g : FactorsThrough q r := fun a b h ↦ (eq a b).mpr ((er a b).mp h)
  have l (x) := DFunLike.congr_fun (hq.lift_comp r f) x
  have t (x) := DFunLike.congr_fun (hr.lift_comp q g) x
  let e : S ≃ₜ S :=
    { toFun := hq.lift r f
      invFun := hr.lift q g
      left_inv := fun y ↦ by obtain ⟨x, rfl⟩ := hq.surjective y
                             exact (congrArg (hr.lift q g) (l x)).trans (t x)
      right_inv := fun y ↦ by obtain ⟨x, rfl⟩ := hr.surjective y
                              exact (congrArg (hq.lift r f) (t x)).trans (l x)
      continuous_toFun := (hq.lift r f).continuous
      continuous_invFun := (hr.lift q g).continuous }
  refine ⟨e, l, fun e' he ↦ ?_⟩
  apply Homeomorph.ext; intro y; obtain ⟨x, rfl⟩ := hq.surjective y
  exact (he x).trans (l x).symm

/-- **Every continuous map from the two-sphere to the two-torus contracts at a chosen mark.**
Given a marked point on the sphere, the map is homotopic to the constant at its value
there by a homotopy that fixes that value throughout.

Source: Nullhomotopy is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 12, p. 156. The stationary marked value is derived here. -/
public theorem reverse_null (f : C(S, T)) (s : S) : f.HomotopicRel (ContinuousMap.const S (f s))
    {s} := by
  have : SimplyConnectedSpace S := simplyConnectedSpace_sphere_of_three_le_finrank (by simp)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 2)) S
  let p : C(ℝ, UnitAddCircle) := ⟨(↑), (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous⟩
  have lift (g : C(S, UnitAddCircle)) : ∃ G : C(S, ℝ), ∀ x, p (G x) = g x := by
    obtain ⟨a, _, ha⟩ := AddCircle.eq_coe_Ico (g s)
    obtain ⟨G, ⟨_, h⟩, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
      g s a ha
    exact ⟨G, congrFun h⟩
  obtain ⟨A, hA⟩ := lift (ContinuousMap.fst.comp f)
  obtain ⟨B, hB⟩ := lift (ContinuousMap.snd.comp f)
  let H (g : C(S, ℝ)) (z : I × S) := (1 - (z.1 : ℝ)) * g z.2 + z.1 * g s
  refine ⟨{ toFun := fun z ↦ (p (H A z), p (H B z))
            continuous_toFun := by unfold H; fun_prop
            map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro x; simpa [H] using Prod.ext (hA x) (hB x)
  · intro x; simpa [H] using Prod.ext (hA s) (hB s)
  · intro t x hx; have eq : x = s := hx; subst x
    have fix (g : C(S, ℝ)) : H g (t, s) = g s := by unfold H; ring
    exact Prod.ext ((congrArg p (fix A)).trans (hA s)) ((congrArg p (fix B)).trans (hB s))

end TorusWedge
end
