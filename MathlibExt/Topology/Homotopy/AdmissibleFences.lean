/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Fences of admissible maps and homotopies relative to a set

## References

* J. A. Barmak and E. G. Minian,
  [*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
  Proposition 4.1, p. 10.
-/

public section

open Set Filter Topology ContinuousMap SimpleGraph Relation
open scoped unitInterval

namespace ContinuousMap.Fence

variable {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- The weak comparison must have one direction on the entire source.
abbrev Below (f g : C(X, Y)) : Prop := ∀ x, f x ⤳ g x

/-- **Comparison graph of an admissible family of maps.**
The vertices label continuous maps in the family. Distinct labels are adjacent when one
map specializes pointwise to the other, in the same direction at every source point.
Here a point specializes to another if every open neighborhood of the latter contains it.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 4.1, p. 10, for comparable maps in finite spaces. The indexed graph and the
allowance for repeated labels are used here. -/
abbrev graph (u : S → C(X, Y)) : SimpleGraph S := SimpleGraph.fromRel (fun a b => Below (u a) (u b))

private lemma reach_of_below (u : S → C(X, Y)) {a b : S} (h : Below (u a) (u b)) :
    (graph u).Reachable a b := by
  by_cases he : a = b
  · subst b; rfl
  · exact Adj.reachable (G := graph u) ⟨he, Or.inl h⟩

-- A jump has only its two endpoint maps as time slices. This preserves any slice constraint,
-- not just equality on the common values of the endpoints; joint continuity needs no
-- hypothesis on the source topology.
private lemma one_jump (u : S → C(X, Y)) {a b : S} (h : Below (u a) (u b)) :
    (u a).HomotopicWith (u b) (· ∈ range u) := by
  classical
  let T : Set (I × X) := Prod.fst ⁻¹' {1}
  have closed : IsClosed T := isClosed_singleton.preimage continuous_fst
  let H : C(I × X, Y) := ⟨T.piecewise (u b ∘ Prod.snd) (u a ∘ Prod.snd),
    closed.continuous_piecewise_of_specializes ((u b).continuous.comp continuous_snd)
      ((u a).continuous.comp continuous_snd) (fun p => h p.2)⟩
  refine ⟨⟨⟨H, ?_, ?_⟩, ?_⟩⟩
  · intro x; simp [H, T, Set.piecewise]
  · intro x; simp [H, T, Set.piecewise]
  · intro t; by_cases ht : t = 1
    · exact ⟨b, ContinuousMap.ext (fun x => by simp [H, T, Set.piecewise, ht])⟩
    · exact ⟨a, ContinuousMap.ext (fun x => by simp [H, T, Set.piecewise, ht])⟩

private lemma homotopic_of_reachable (u : S → C(X, Y)) {a b : S}
    (h : (graph u).Reachable a b) : (u a).HomotopicWith (u b) (· ∈ range u) := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact HomotopicWith.refl _ ⟨_, rfl⟩
  | tail _ e ih =>
    rcases e.2 with up | down
    · exact ih.trans (one_jump u up)
    · exact ih.trans (one_jump u down).symm

private lemma nearby [Finite X] [AlexandrovDiscrete Y] {f g : C(X, Y)}
    (H : f.Homotopy g) (s : I) : ∀ᶠ t in 𝓝 s, Below (H.curry t) (H.curry s) := by
  apply eventually_all.mpr; intro x
  filter_upwards [(H.evalAt x).continuous.continuousAt.preimage_mem_nhds
    (isOpen_nhdsKer.mem_nhds (subset_nhdsKer (s := {H (s, x)}) rfl))] with t ht
  exact mem_nhdsKer_singleton.mp ht

private lemma cross_interval {G : SimpleGraph S} (k : I → S) (a b : S)
    (step : ∀ s, ∀ᶠ t in 𝓝 s, G.Reachable (k t) (k s))
    (start : G.Reachable a (k 0)) (finish : G.Reachable (k 1) b) : G.Reachable a b := by
  let U := {t | G.Reachable a (k t)}
  have cl : IsClopen U := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro s hs
      filter_upwards [step s] with t h ht; exact hs (ht.trans h)
    · rw [isOpen_iff_mem_nhds]; intro s hs
      filter_upwards [step s] with t h; exact hs.trans h.symm
  have last : (1 : I) ∈ U := cl.eq_univ ⟨0, start⟩ ▸ mem_univ _
  exact last.trans finish

private lemma reach_of_slices (u : S → C(X, Y)) {a b : S}
    (H : (u a).HomotopyWith (u b) (· ∈ range u))
    (h : ∀ s, ∀ᶠ t in 𝓝 s, Below (H.toHomotopy.curry t) (H.toHomotopy.curry s)) :
    (graph u).Reachable a b := by
  let k (t : I) := (H.prop t).choose
  have slice (t) : u (k t) = H.toHomotopy.curry t := (H.prop t).choose_spec
  apply cross_interval k a b
  · intro s; filter_upwards [h s] with t ht; apply reach_of_below; rwa [slice, slice]
  · apply reach_of_below; rw [slice, Homotopy.curry_zero]; exact fun _ => specializes_rfl
  · apply reach_of_below; rw [slice, Homotopy.curry_one]; exact fun _ => specializes_rfl

/-- **A finite family of allowed slices has a graph test without a finite domain.**
Suppose only finitely many distinct maps may occur during a homotopy. Two allowed maps can
be joined through this family precisely when their labels are connected in its comparison
graph. Both the source and target topologies are unrestricted.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 4.1, p. 10, for finite spaces and fixed-value constraints. The finite-family
criterion for arbitrary spaces is derived here. -/
theorem homotopicWith_iff_reachable_of_finite_range
    (u : S → C(X, Y)) (hu : (range u).Finite) (a b : S) :
    (u a).HomotopicWith (u b) (· ∈ range u) ↔ (graph u).Reachable a b := by
  refine ⟨?_, homotopic_of_reachable u⟩; rintro ⟨H⟩; apply reach_of_slices u H; intro s
  have := hu.to_subtype
  let h (t : I) : range u := ⟨H.toHomotopy.curry t, H.prop t⟩
  have hc : Continuous h := H.toHomotopy.curry.continuous.subtype_mk _
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (isOpen_nhdsKer.mem_nhds (subset_nhdsKer (s := {h s}) rfl))] with t ht
  have spec : h t ⤳ h s := mem_nhdsKer_singleton.mp ht
  exact specializes_pi.mp (ContinuousMap.specializes_coe.mpr (spec.map continuous_subtype_val))

/-- **Homotopies through an admissible family are exactly comparison-graph walks.**
Let the source be finite and let arbitrary intersections of opens in the target be open.
Two labeled maps can be joined by a homotopy all of whose slices belong to the given
family if and only if their labels are joined by a finite walk in its comparison graph.
The family can impose any constraint on a time slice, not only fixed values on a subset.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 4.1, p. 10, for finite spaces and fixed-value constraints. Arbitrary slice
constraints, repeated labels and Alexandrov targets are derived here. -/
theorem homotopicWith_iff_reachable [Finite X] [AlexandrovDiscrete Y]
    (u : S → C(X, Y)) (a b : S) :
    (u a).HomotopicWith (u b) (· ∈ range u) ↔ (graph u).Reachable a b := by
  exact ⟨fun ⟨H⟩ => reach_of_slices u H (nearby H.toHomotopy), homotopic_of_reachable u⟩

/-- **Free homotopy is reachability in the comparison graph of all maps.**
For a finite source and an Alexandrov target, two maps are freely homotopic exactly when
there is a finite comparison walk between them with no restrictions on the intermediate
continuous maps.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 4.1, p. 10, for finite spaces. The arbitrary Alexandrov target is derived here. -/
theorem homotopic_iff_reachable [Finite X] [AlexandrovDiscrete Y] (f g : C(X, Y)) :
    f.Homotopic g ↔ (graph (id : C(X, Y) → C(X, Y))).Reachable f g := by
  rw [← homotopicWith_iff_reachable]; constructor
  · rintro ⟨H⟩; exact ⟨⟨H, fun t => ⟨H.curry t, rfl⟩⟩⟩
  · rintro ⟨H⟩; exact ⟨H.toHomotopy⟩

-- A peak encodes an up-step immediately followed by a down-step. Either can be equality.
private lemma reachable_iff_peaks (u : S → C(X, Y)) (a b : S) : (graph u).Reachable a b ↔
    ReflTransGen (fun i j => ∃ k, Below (u i) (u k) ∧ Below (u j) (u k)) a b := by
  constructor
  · intro hr; rw [reachable_iff_reflTransGen] at hr; induction hr with
    | refl => rfl
    | @tail i j _ e ih =>
      rcases e.2 with h | h
      · exact ih.tail ⟨j, h, fun _ => specializes_rfl⟩
      · exact ih.tail ⟨i, fun _ => specializes_rfl, h⟩
  · intro hr; induction hr with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨k, l, r⟩ := e; exact ih.trans ((reach_of_below u l).trans (reach_of_below u r).symm)

/-- **Relative homotopy is equivalent to an alternating fence fixed on the marked set.**
Two continuous maps from a finite space to an Alexandrov space are homotopic relative to
a marked subset exactly when there is a finite fence between them. Each section of the
fence goes up to a common upper map and then down. All maps, including the upper maps,
agree with the starting map on the marked subset. An empty fence is permitted.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 4.1, p. 10, for finite spaces. The Alexandrov target is a generalization;
repeating an endpoint permits the fence to end in either direction. -/
theorem homotopicRel_iff_fence [Finite X] [AlexandrovDiscrete Y] (f g : C(X, Y)) (A : Set X) :
    f.HomotopicRel g A ↔ ∃ hg : EqOn g f A,
      ReflTransGen (fun i j : {h : C(X, Y) // EqOn h f A} =>
        ∃ k : {h : C(X, Y) // EqOn h f A}, Below i.val k.val ∧ Below j.val k.val)
        ⟨f, eqOn_refl ..⟩ ⟨g, hg⟩ := by
  let F := {h : C(X, Y) // EqOn h f A}
  let u : F → C(X, Y) := Subtype.val
  have key (hg : EqOn g f A) : f.HomotopicRel g A ↔
      (graph u).Reachable ⟨f, eqOn_refl ..⟩ ⟨g, hg⟩ := by
    have h := homotopicWith_iff_reachable u ⟨f, eqOn_refl ..⟩ ⟨g, hg⟩
    have pred : (fun k => k ∈ range u) = fun k : C(X, Y) => ∀ x ∈ A, k x = f x := by
      have hr : range u = {k : C(X, Y) | EqOn k f A} := Subtype.range_val_subtype
      rw [hr]; rfl
    rw [pred] at h; exact h
  constructor
  · intro h; have hg : EqOn g f A := fun x hx => (h.some.fst_eq_snd hx).symm
    exact ⟨hg, (reachable_iff_peaks u _ _).mp ((key hg).mp h)⟩
  · rintro ⟨hg, h⟩; exact (key hg).mpr ((reachable_iff_peaks u _ _).mpr h)

end ContinuousMap.Fence
