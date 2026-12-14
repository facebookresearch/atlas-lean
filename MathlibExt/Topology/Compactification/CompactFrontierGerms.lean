/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Compactification.RemainderCuts
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic

/-! # Cocompact predicate germs and proper pullback on the Stone–Čech remainder -/

public noncomputable section

open Set Function Filter Topology TopologicalSpace

namespace RemainderCuts

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
local notation "R(" X ")" => ((range (stoneCechUnit : X → StoneCech X))ᶜ : Set (StoneCech X))
local notation "η" => (stoneCechUnit (α := X))
local notation "ι" => (stoneCechUnit (α := Y))
local notation "germ" => (fun A : Set X ↦ ((fun x ↦ x ∈ A) : Germ (cocompact X) Prop))
local notation "cuts" => (Set.ofPred (fun g : Germ (cocompact X) Prop ↦
  ∃ A : Set X, IsCompact (frontier A) ∧ germ A = g))

variable [LocallyCompactSpace X] [T2Space X]

private lemma t35 (Z : Type*) [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z] :
    T35Space Z := (OnePoint.isOpenEmbedding_coe (X := Z)).isEmbedding.t35Space

private lemma collar (x : X) : ∃ V : Set (StoneCech X), IsOpen V ∧ η x ∈ V ∧
    ∃ K : Set X, IsCompact K ∧ V ⊆ η '' K := by
  let := t35 X; obtain ⟨K, kc, kx⟩ := exists_compact_mem_nhds x
  obtain ⟨V, vo, eq⟩ :=
    isEmbedding_stoneCechUnit.isInducing.isOpen_iff.mp (isOpen_interior (s := K))
  refine ⟨V, vo, show x ∈ η ⁻¹' V from eq ▸ mem_interior_iff_mem_nhds.mpr kx, K, kc, ?_⟩
  refine (denseRange_stoneCechUnit.open_subset_closure_inter vo).trans (closure_minimal ?_
    (kc.image continuous_stoneCechUnit).isClosed)
  rintro _ ⟨v, ⟨y, rfl⟩⟩; exact ⟨y, interior_subset (eq ▸ v), rfl⟩

private lemma realize (C : Clopens R(X)) : ∃ A : Set X, IsCompact (frontier A) ∧ trace A = C := by
  let := t35 X
  have core : IsOpen (range η) := isOpen_iff_mem_nhds.mpr (by
    rintro _ ⟨x, rfl⟩; obtain ⟨V, vo, vx, K, _, sub⟩ := collar x
    exact mem_of_superset (vo.mem_nhds vx) (sub.trans (image_subset_range ..)))
  let j := (Subtype.val : R(X) → StoneCech X)
  have cm : IsClosedMap j := core.isClosed_compl.isClosedMap_subtype_val
  have d : Disjoint (j '' (C : Set R(X))) (j '' (C : Set R(X))ᶜ) :=
    disjoint_compl_right.image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)
  obtain ⟨g, z, o, _⟩ := exists_continuous_zero_one_of_isClosed (cm _ C.isClosed)
    (cm _ C.isOpen.isClosed_compl) d
  let A := {x : X | g (η x) < 1 / 2}
  have low : trace A ⊆ (C : Set R(X)) := by
    intro p hp; by_contra no
    have bound : closure (η '' A) ⊆ {q | g q ≤ 1 / 2} := closure_minimal
      (by rintro _ ⟨x, h, rfl⟩; exact (show g (η x) < 1 / 2 from h).le)
      (isClosed_le g.continuous continuous_const)
    have h : g p.val ≤ 1 / 2 := bound hp; have eq : g p.val = 1 := o ⟨p, no, rfl⟩; linarith
  have high : trace Aᶜ ⊆ (C : Set R(X))ᶜ := by
    intro p hp c
    have bound : closure (η '' Aᶜ) ⊆ {q | 1 / 2 ≤ g q} := closure_minimal
      (by rintro _ ⟨x, h, rfl⟩; exact le_of_not_gt (show ¬ g (η x) < 1 / 2 from h))
      (isClosed_le continuous_const g.continuous)
    have h : 1 / 2 ≤ g p.val := bound hp; have eq : g p.val = 0 := z ⟨p, c, rfl⟩; linarith
  have good := (complementary A).1.mpr (disjoint_compl_right.mono low high)
  refine ⟨A, good, low.antisymm (fun p hp ↦ ?_)⟩
  by_contra no; exact high ((complementary A).2 good |>.2 ▸ no) hp

omit [LocallyCompactSpace X] in
private lemma le_cut (A B : Set X) : germ A ≤ germ B ↔ IsCompact (closure (A \ B)) := by
  change (∀ᶠ x in cocompact X, x ∈ A → x ∈ B) ↔ _
  rw [Filter.Eventually, mem_cocompact]; constructor
  · rintro ⟨K, kc, sub⟩; apply kc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ kc.isClosed; intro x hx; by_contra no; exact hx.2 (sub no hx.1)
  · intro c; exact ⟨_, c, fun x hx a ↦ by by_contra b; exact hx (subset_closure ⟨a, b⟩)⟩

/-- **Clopens of the remainder are compact-frontier germs.**

For a locally compact Hausdorff space, take those predicate germs off compact sets that
are represented by a subset with compact frontier. Ordered by implication off a compact
set, these germs are order-isomorphic to the clopen subsets of the Stone–Čech remainder.
The isomorphism sends each representative to its actual closure trace at infinity.

Source: Marked order isomorphism derived here. D. S. Lipham,
[*Compactification of cut-point spaces*](https://arxiv.org/pdf/1909.10646v1), §1.1, p. 3,
recalls the classical Freudenthal compactification and its compact-boundary separation
property; §3, p. 4, records the Stone–Čech open-piece splitting fact. -/
theorem representation : ∃ e : cuts ≃o Clopens R(X), ∀ (A : Set X) (h : IsCompact (frontier A)),
    (e ⟨germ A, A, h, rfl⟩ : Set R(X)) = trace A := by
  classical
  let := t35 X
  choose rep good val using fun x : cuts ↦ x.prop
  let f (x : cuts) : Clopens R(X) := ⟨trace (rep x), (complementary _).2 (good x) |>.1⟩
  have comp (x y : cuts) : f x ≤ f y ↔ x ≤ y := by
    change trace (rep x) ⊆ trace (rep y) ↔ x.val ≤ y.val
    rw [trace_le _ _ (good y), ← le_cut, val, val]
  have readout (A : Set X) (h : IsCompact (frontier A)) :
      (f ⟨germ A, A, h, rfl⟩ : Set R(X)) = trace A := by
    let x : cuts := ⟨germ A, A, h, rfl⟩
    change trace (rep x) = trace A; apply subset_antisymm
    · rw [trace_le _ _ h, ← le_cut]; exact (val x).le
    · rw [trace_le _ _ (good x), ← le_cut]; exact (val x).ge
  have sur : Surjective f := by
    intro C; obtain ⟨A, h, eq⟩ := realize C
    exact ⟨⟨germ A, A, h, rfl⟩, SetLike.coe_injective ((readout A h).trans eq)⟩
  let e := Equiv.ofBijective f
    ⟨fun a b h ↦ le_antisymm ((comp ..).mp h.le) ((comp ..).mp h.ge), sur⟩
  exact ⟨⟨e, comp ..⟩, readout⟩

variable [LocallyCompactSpace Y] [T2Space Y]
local notation "extβ" => (fun f : C(X, Y) ↦
  stoneCechExtend (Continuous.comp continuous_stoneCechUnit (ContinuousMap.continuous f)))

/-- **Properness is exactly preservation of the remainder.**

For a continuous map between locally compact Hausdorff spaces, its Stone–Čech extension
sends every remainder point to a remainder point if and only if the original map is proper.

Source: Proper-map readout derived here. D. S. Lipham,
[*Compactification of cut-point spaces*](https://arxiv.org/pdf/1909.10646v1), §1.1, p. 3,
for the compactification terminology only. -/
theorem proper_iff (f : C(X, Y)) : IsProperMap f ↔ MapsTo (extβ f) R(X) R(Y) := by
  let := t35 X; let := t35 Y
  have ce : Continuous (extβ f) := continuous_stoneCechExtend _
  have agree (x) : extβ f (η x) = ι (f x) := stoneCechExtend_stoneCechUnit _ x
  constructor
  · intro pr p hp ⟨y, eq⟩
    obtain ⟨V, vo, vy, K, kc, vk⟩ := collar y
    have cl := denseRange_stoneCechUnit.open_subset_closure_inter (vo.preimage ce)
    have sub : (extβ f ⁻¹' V) ∩ range η ⊆ η '' (f ⁻¹' K) := by
      rintro _ ⟨hit, ⟨a, rfl⟩⟩; obtain ⟨b, bk, be⟩ := vk (show ι (f a) ∈ V from agree a ▸ hit)
      exact ⟨a, show f a ∈ K from isEmbedding_stoneCechUnit.injective be ▸ bk, rfl⟩
    exact hp (image_subset_range _ _ ((cl.trans (closure_minimal sub
      ((pr.isCompact_preimage kc).image continuous_stoneCechUnit).isClosed))
      (show extβ f p ∈ V from eq ▸ vy)))
  · intro maps; apply isProperMap_iff_isCompact_preimage.mpr; refine ⟨f.continuous, ?_⟩
    intro K kc; apply isEmbedding_stoneCechUnit.isCompact_iff.mpr
    have eq : η '' (f ⁻¹' K) = extβ f ⁻¹' (ι '' K) := by
      ext p; constructor
      · rintro ⟨a, h, rfl⟩; exact ⟨_, h, (agree a).symm⟩
      · rintro ⟨b, bk, bp⟩; by_cases core : p ∈ range η
        · obtain ⟨a, rfl⟩ := core
          have same := isEmbedding_stoneCechUnit.injective (bp.trans (agree a))
          exact ⟨a, show f a ∈ K from same ▸ bk, rfl⟩
        · exact (maps core ⟨b, bp⟩).elim
    rw [eq]; exact (((kc.image continuous_stoneCechUnit).isClosed).preimage ce).isCompact

/-- **Trace of a compact-frontier cut under proper pullback.**

Under a continuous proper map of locally compact Hausdorff spaces, the inverse image of
a compact-frontier cut again has compact frontier. Its trace is exactly the inverse image
of the original trace under the restricted Stone–Čech map on remainders.

Source: Proper pullback formula derived here. D. S. Lipham,
[*Compactification of cut-point spaces*](https://arxiv.org/pdf/1909.10646v1), §1.1, p. 3,
for compact-boundary separation in the classical Freudenthal context only. -/
theorem pullback (f : C(X, Y)) (hf : IsProperMap f) (A : Set Y) (ha : IsCompact (frontier A)) :
    IsCompact (frontier (f ⁻¹' A)) ∧ trace (f ⁻¹' A) =
      (fun p : R(X) ↦ (⟨extβ f p.val, (proper_iff f).mp hf p.prop⟩ : R(Y))) ⁻¹' trace A := by
  let := t35 X; let := t35 Y
  have co := (hf.isCompact_preimage ha).of_isClosed_subset isClosed_frontier
    (f.continuous.frontier_preimage_subset A)
  have sub (S : Set Y) {p : R(X)} (hp : p ∈ trace (f ⁻¹' S)) : extβ f p.val ∈ closure (ι '' S) := by
    apply (closure_minimal (t := extβ f ⁻¹' closure (ι '' S)) _
      (isClosed_closure.preimage (continuous_stoneCechExtend _))) hp
    rintro _ ⟨x, h, rfl⟩
    change stoneCechExtend (continuous_stoneCechUnit.comp f.continuous) (η x) ∈ closure (ι '' S)
    rw [stoneCechExtend_stoneCechUnit]; exact subset_closure ⟨_, h, rfl⟩
  refine ⟨co, subset_antisymm (fun _ h ↦ sub A h) (fun p hp ↦ ?_)⟩
  by_contra miss; have hc : p ∈ trace (f ⁻¹' Aᶜ) := (complementary _).2 co |>.2 ▸ miss
  exact disjoint_left.mp ((complementary A).1.mp ha) hp (sub Aᶜ hc)

end RemainderCuts
