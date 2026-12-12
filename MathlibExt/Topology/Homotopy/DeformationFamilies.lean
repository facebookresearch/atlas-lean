/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Contractible
public import MathlibExt.Topology.ContinuousMap.ParametricPrecomposition

/-!
# Families of deformation retractions onto a fixed subspace

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Chapter 0, pp. 2–3 and Exercise 13, p. 19;
  Appendix, Proposition A.14, pp. 530–531. Page numbers are printed pages.
-/

public noncomputable section

open Set Topology ContinuousMap
open scoped unitInterval

namespace Set

variable {X : Type*} [TopologicalSpace X]

/-- **The space of deformation retractions onto a fixed subspace.**
An element is a continuous map $R:I\times X\to X$ which starts at the identity, fixes
every point of the specified subspace $A$ at all times, and takes all of $X$ into $A$ at
time one. The topology is the subspace topology inherited from the compact-open topology
on maps $I\times X\to X$. The final retraction is part of the data, not prescribed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, pp. 2–3, for deformation retractions, and Exercise 13,
p. 19, which poses the jointly continuous family problem. The compact-open topology on
this space of deformations is specified here. -/
abbrev DeformationRetraction (A : Set X) := {R : C(I × X, X) //
  (∀ x, R (0, x) = x) ∧ (∀ x, R (1, x) ∈ A) ∧ ∀ t x, x ∈ A → R (t, x) = x}

namespace DeformationRetraction

variable {A : Set X}

@[simp] lemma start (R : A.DeformationRetraction) (x : X) : R.val (0, x) = x := R.property.1 x
lemma finish (R : A.DeformationRetraction) (x : X) : R.val (1, x) ∈ A := R.property.2.1 x
lemma fixed (R : A.DeformationRetraction) (t : I) {x : X} (hx : x ∈ A) : R.val (t, x) = x :=
  R.property.2.2 t x hx

/-- **The terminal subspace-valued retraction.**
Evaluation of a deformation retraction at time one takes its values in the specified
subspace and is the identity on that subspace.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, p. 3, for the endpoint retraction and its
subspace-valued interpretation. -/
def terminal (R : A.DeformationRetraction) : C(X, A) :=
  ⟨fun x => ⟨R.val (1, x), R.finish x⟩, (R.val.continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _⟩
lemma terminal_apply (R : A.DeformationRetraction) (x : X) :
    (R.terminal x).val = R.val (1, x) := by rfl

lemma terminal_fixed (R : A.DeformationRetraction) (a : A) : R.terminal a.val = a :=
  Subtype.ext (R.fixed 1 a.property)

-- Express the same deformation as a homotopy relative to A with its actual terminal map.
def toHomotopyRel (R : A.DeformationRetraction) :
    (ContinuousMap.id X).HomotopyRel ((ContinuousMap.subtypeVal A).comp R.terminal) A :=
  ⟨⟨R.val, R.start, fun _ => rfl⟩, fun t _ hx => R.fixed t hx⟩

-- Accept relative homotopies already in the library, without asking how the endpoint was built.
def ofHomotopyRel {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r A)
    (h : ∀ x, r x ∈ A) : A.DeformationRetraction :=
  ⟨H.toHomotopy.toContinuousMap, H.apply_zero, fun x => H.apply_one x ▸ h x,
    fun t _ hx => H.eq_fst t hx⟩

lemma ofHomotopyRel_apply {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r A)
    (h : ∀ x, r x ∈ A) (t : I) (x : X) : (ofHomotopyRel H h).val (t, x) = H (t, x) := by rfl

private def schedule : Path ((1, 0) : I × I) (0, 1) :=
  ((Path.refl 1).prod Path.id).trans (Path.id.symm.prod (Path.refl 1))

private lemma full (s : I) : (schedule s).1 = 1 ∨ (schedule s).2 = 1 := by
  rw [schedule, Path.trans_apply]; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma continuous_time_mul {D : Type*} [TopologicalSpace D] {f g : D → I}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun d => f d * g d) :=
  ((continuous_subtype_val.comp hf).mul (continuous_subtype_val.comp hg)).subtype_mk _

-- With G fixed, changing the two time coordinates is precomposition by this family over I.
private def change (G : A.DeformationRetraction) : C(I × (I × X), I × X) :=
  ⟨fun w => ((schedule w.1).1 * w.2.1, G.val ((schedule w.1).2 * w.2.1, w.2.2)),
    (continuous_time_mul (schedule.continuous.comp continuous_fst).fst continuous_snd.fst).prodMk
      (G.val.continuous.comp ((continuous_time_mul (schedule.continuous.comp continuous_fst).snd
        continuous_snd.fst).prodMk continuous_snd.snd))⟩

/-- **Interpolation through deformation retractions.**
Given two deformations $F,G$ of $X$ onto $A$, each intermediate stage is another deformation
onto $A$. The interpolation uses the two deformations in succession with separate clocks;
at the middle stage its value at $(t,x)$ is $F(t,G(t,x))$.

Source: Existence of a continuous family is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
Chapter 0, Exercise 13, p. 19. The specified interpolation is derived here. -/
def interpolate (F G : A.DeformationRetraction) (s : I) : A.DeformationRetraction :=
  ⟨F.val.comp ((change G).curry s), by
    refine ⟨?_, ?_, ?_⟩
    · intro x; change F.val (_, G.val (_, x)) = x; simp
    · intro x; change F.val ((schedule s).1 * 1, G.val ((schedule s).2 * 1, x)) ∈ A
      simp only [mul_one]; rcases full s with he | he
      · rw [he]; exact F.finish _
      · rw [he, F.fixed _ (G.finish x)]; exact G.finish x
    · intro t x hx; change F.val (_, G.val (_, x)) = x; rw [G.fixed _ hx, F.fixed _ hx]⟩

@[simp] lemma interpolate_zero (F G : A.DeformationRetraction) : interpolate F G 0 = F := by
  apply Subtype.ext; ext ⟨t, x⟩
  change F.val ((schedule 0).1 * t, G.val ((schedule 0).2 * t, x)) = _
  rw [schedule.source]; simp

@[simp] lemma interpolate_one (F G : A.DeformationRetraction) : interpolate F G 1 = G := by
  apply Subtype.ext; ext ⟨t, x⟩
  change F.val ((schedule 1).1 * t, G.val ((schedule 1).2 * t, x)) = _
  rw [schedule.target]; simp

lemma interpolate_half (F G : A.DeformationRetraction) (t : I) (x : X) :
    (interpolate F G (⟨1 / 2, by constructor <;> norm_num⟩ : I)).val (t, x) =
      F.val (t, G.val (t, x)) := by
  have e : schedule (⟨1 / 2, by constructor <;> norm_num⟩ : I) = (1, 1) := by
    rw [schedule, Path.trans_apply, dite_eq_left (by norm_num)]
    exact Prod.ext rfl (Subtype.ext (by change 2 * (1 / 2 : ℝ) = 1; norm_num))
  change F.val (_, G.val (_, x)) = _; rw [e]; simp

-- A homotopy of the entire maps I × X → X, not just of the terminal retractions.
def family (F G : A.DeformationRetraction) : F.val.Homotopy G.val where
  toFun w := (interpolate F G w.1).val w.2
  continuous_toFun := F.val.continuous.comp (change G).continuous
  map_zero_left w := by rw [interpolate_zero]
  map_one_left w := by rw [interpolate_one]

lemma family_slice (F G : A.DeformationRetraction) (s : I) :
    (family F G).curry s = (interpolate F G s).val := by rfl

/-- **A jointly continuous family joins any two deformation retractions.**
For any space $X$ and any subspace $A$, two given deformation retractions onto $A$ can be
joined by a family parametrized by the unit interval. The evaluation on both time coordinates
and the point of $X$ is jointly continuous. For each outer parameter the inner map starts
at the identity, ends in $A$, and fixes $A$ throughout. No closedness, separation or local
compactness hypothesis is imposed.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
Chapter 0, Exercise 13, p. 19. -/
theorem exists_joint_family (F G : A.DeformationRetraction) :
    ∃ H : F.val.Homotopy G.val, ∀ s : I,
      (∀ x, H (s, 0, x) = x) ∧ (∀ x, H (s, 1, x) ∈ A) ∧
        ∀ t x, x ∈ A → H (s, t, x) = x :=
  ⟨family F G, fun s => (interpolate F G s).property⟩

/-- **Homotopy of the actual terminal retractions relative to the subspace.**
Evaluate a joining family of deformations of $X$ onto $A$ at inner time one. This gives a
homotopy between the two terminal maps $X\to A$, with values in $A$, fixing every point
of $A$ throughout. The terminal maps need not have been equal.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 13, p. 19, poses the joining-family problem.
The homotopy of the subspace-valued terminal retractions is derived here. -/
def terminalHomotopy (F G : A.DeformationRetraction) : F.terminal.HomotopyRel G.terminal A where
  toFun q := (interpolate F G q.1).terminal q.2
  continuous_toFun := ((family F G).continuous.comp (continuous_fst.prodMk
    (continuous_const.prodMk continuous_snd))).subtype_mk _
  map_zero_left x := by rw [interpolate_zero]
  map_one_left x := by rw [interpolate_one]
  prop' s x hx := Subtype.ext (((interpolate F G s).fixed 1 hx).trans (F.fixed 1 hx).symm)

/-- **The compact-open space of deformation retractions contracts to a chosen member.**
Fix a deformation retraction $G$ of $X$ onto $A$. The compact-open space of all such
deformations admits a homotopy from its identity to the constant map at $G$. No local
compactness of $X$ is needed, and stationarity of $G$ as a point of this function space is
not asserted.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 13, p. 19, poses the continuous-family
question for a given pair. This simultaneous compact-open contraction is derived here. -/
def contractTo (G : A.DeformationRetraction) : (ContinuousMap.id A.DeformationRetraction).Homotopy
    (ContinuousMap.const _ G) where
  toFun w := interpolate w.2 G w.1
  continuous_toFun := ((ContinuousMap.continuous_precomp_family (change G) (Y := X)).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left F := interpolate_zero F G
  map_one_left F := interpolate_one F G

lemma contractTo_apply (G F : A.DeformationRetraction) (s : I) :
    contractTo G (s, F) = interpolate F G s := by rfl

/-- **The space of deformation retractions is contractible exactly when nonempty.**
For a fixed subspace $A$ of any topological space $X$, the compact-open space of
deformation retractions onto $A$ is contractible if and only if at least one exists.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 13, p. 19, asks for a continuous family
joining two given deformations. The contractibility characterization is derived here. -/
theorem contractible_iff_nonempty : ContractibleSpace A.DeformationRetraction ↔
    Nonempty A.DeformationRetraction := by
  constructor
  · intro h; infer_instance
  · rintro ⟨G⟩; exact (contractible_iff_id_nullhomotopic _).mpr ⟨G, ⟨contractTo G⟩⟩

/-- **The space of fiber-preserving deformation retractions.**
Given a map $q:X\to B$, restrict the space of deformations onto $A$ to those that keep
$q(x)$ unchanged along every track. This space, with the compact-open subspace topology,
is contractible if and only if at least one such deformation exists. No separation or local
compactness condition on $X$ is needed, and $q$ need not be continuous.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 13, p. 19, for the unconstrained joining-family
problem posed there. The fiber-preserving compact-open statement is derived here. -/
theorem fiberwise_contractible_iff {B : Type*} (q : X → B) :
    let S := {F : A.DeformationRetraction // ∀ t x, q (F.val (t, x)) = q x}
    ContractibleSpace S ↔ Nonempty S := by
  intro S; constructor
  · intro h; infer_instance
  · rintro ⟨G⟩
    have keep (F : S) (s t : I) (x : X) : q ((interpolate F.val G.val s).val (t, x)) = q x :=
      (F.property _ _).trans (G.property _ x)
    refine (contractible_iff_id_nullhomotopic _).mpr ⟨G, ⟨?_⟩⟩
    exact { toFun := fun w => ⟨interpolate w.2.val G.val w.1, keep w.2 w.1⟩
            continuous_toFun := ((contractTo G.val).continuous.comp
              (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
            map_zero_left := fun F => Subtype.ext (interpolate_zero ..)
            map_one_left := fun F => Subtype.ext (interpolate_one ..) }

end DeformationRetraction
end Set
