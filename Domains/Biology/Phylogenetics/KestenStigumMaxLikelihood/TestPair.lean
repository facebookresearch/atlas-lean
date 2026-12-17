/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.BatteryComb

/-!
# Test pairs in one tree

The facts about a co-hanging test pair `(y, z)` with leaf sets `SY`, `SZ` in a tree that the
proof of Proposition 1 uses: the leaves lie below their roots; the leaf sets are disjoint
unless the pair degenerates to a single leaf; the edge above each leaf lies on the linkage; and
the expectation of the product of the two estimates is `TV(Y) TV(Z) e^{-d(y, z)}`.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

/- A co-hanging test pair in a tree, with its two test subtrees. -/
structure TestPair (T : UTree X) where
  y : List Bool
  z : List Bool
  SY : Finset X
  SZ : Finset X
  tY : RTree X
  tZ : RTree X
  RY : RTreeU X
  RZ : RTreeU X
  hy : usub T y = some tY
  hz : usub T z = some tZ
  hRY : prune SY tY = some RY
  hRZ : prune SZ tZ = some RZ
  hSY : RY.labels.toFinset = SY
  hSZ : RZ.labels.toFinset = SZ
  hYZ : Disjoint (edgesBelow T y SY) (edgesBelow T z SZ)
  hco : Disjoint (pathE y z) (edgesBelow T y SY ∪ edgesBelow T z SZ)

namespace TestPair

variable {T : UTree X} (P : TestPair T)

theorem y_ne_nil : P.y ≠ [] := ne_nil_of_usub P.hy

theorem z_ne_nil : P.z ≠ [] := ne_nil_of_usub P.hz

theorem bY (hnd : T.labels.Nodup) : ∀ x ∈ P.SY, x ∈ T.labels ∧ P.y <+: uaddr T x :=
  below_of_prune hnd P.hy P.hRY P.hSY

theorem bZ (hnd : T.labels.Nodup) : ∀ x ∈ P.SZ, x ∈ T.labels ∧ P.z <+: uaddr T x :=
  below_of_prune hnd P.hz P.hRZ P.hSZ

omit [DecidableEq X] in
theorem labels_ne_nil (R : RTreeU X) : R.labels ≠ [] := by
  induction R with
  | leaf x => simp [RTreeU.labels, RTreeU.leaves]
  | unary w t ih => rw [RTreeU.labels_unary]; exact ih
  | node a l b r ihl _ => rw [RTreeU.labels_node]; simp [ihl]

theorem SY_nonempty : P.SY.Nonempty := by
  rw [← P.hSY]
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil P.RY)
  exact ⟨x, List.mem_toFinset.mpr hx⟩

theorem SZ_nonempty : P.SZ.Nonempty := by
  rw [← P.hSZ]
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil P.RZ)
  exact ⟨x, List.mem_toFinset.mpr hx⟩

end TestPair

omit [DecidableEq X] in
/- A leaf address has no proper extension that is a vertex. -/
theorem eq_of_leaf_prefix {T : UTree X} {a b : List Bool} {x : X}
    (ha : usub T a = some (.leaf x)) (hab : a <+: b) (hb : (usub T b).isSome) : b = a := by
  obtain ⟨q, rfl⟩ := hab
  rcases a with _ | ⟨c, p⟩
  · simp [usub] at ha
  · have hq : q = [] := by
      cases c <;> simp only [usub] at ha hb <;> simp only [List.cons_append, rsub_append,
        ha, Option.bind_some] at hb <;>
      rcases q with _ | ⟨d, q'⟩ <;> first | rfl | simp [rsub] at hb
    rw [hq, List.append_nil]

theorem uaddr_inj {T : UTree X} {x x' : X} (hx : x ∈ T.labels) (hx' : x' ∈ T.labels)
    (h : uaddr T x = uaddr T x') : x = x' := by
  have h1 := usub_uaddr hx
  rw [h, usub_uaddr hx'] at h1
  simpa using h1.symm

namespace TestPair

variable {T : UTree X} (P : TestPair T)

/- The leaf sets of a test pair are disjoint unless both roots are a single common leaf. -/
theorem eq_of_mem_inter (hnd : T.labels.Nodup) {x : X} (hxY : x ∈ P.SY) (hxZ : x ∈ P.SZ) :
    P.y = P.z ∧ uaddr T x = P.y := by
  have hy := (P.bY hnd x hxY).2
  have hz := (P.bZ hnd x hxZ).2
  have hy0 := P.y_ne_nil
  have hz0 := P.z_ne_nil
  have key : ∀ (u v : List Bool) (Su Sv : Finset X), u ≠ [] → u <+: v → u ≠ v →
      x ∈ Su → v <+: uaddr T x → v ∈ edgesBelow T u Su ∧ v ∈ ancE v ∧ v ∉ ancE u := by
    intro u v Su Sv hu0 huv hne hxu hvx
    have hlen : u.length < v.length :=
      lt_of_le_of_ne huv.length_le fun h => hne (huv.eq_of_length h)
    have hv0 : v ≠ [] := fun h => by rw [h] at hlen; simp at hlen
    have hv1 : v ≠ [false] := fun h => by
      rw [h] at hlen; have := List.length_pos_of_ne_nil hu0
      simp only [List.length_cons, List.length_nil] at hlen; omega
    refine ⟨mem_edgesBelow_iff.mpr ⟨huv, Ne.symm hne, x, hxu, hvx⟩,
      (mem_ancE_iff hv0).mpr ⟨List.prefix_refl _, hv0, hv1⟩, fun h => ?_⟩
    have := ((mem_ancE_iff hu0).mp h).1.length_le
    omega
  have hyz : P.y = P.z := by
    by_contra hne
    rcases prefix_or_prefix hy hz with hyz | hzy
    · obtain ⟨h1, h2, h3⟩ := key P.y P.z P.SY P.SZ hy0 hyz hne hxY hz
      exact Finset.disjoint_left.mp P.hco (Finset.mem_symmDiff.mpr (Or.inr ⟨h2, h3⟩))
        (Finset.mem_union_left _ h1)
    · obtain ⟨h1, h2, h3⟩ := key P.z P.y P.SZ P.SY hz0 hzy (Ne.symm hne) hxZ hy
      exact Finset.disjoint_left.mp P.hco (Finset.mem_symmDiff.mpr (Or.inl ⟨h2, h3⟩))
        (Finset.mem_union_right _ h1)
  refine ⟨hyz, ?_⟩
  by_contra hne
  have h1 := mem_edgesBelow_iff.mpr ⟨hy, hne, x, hxY, List.prefix_refl _⟩
  have h2 := mem_edgesBelow_iff.mpr ⟨hz, by rw [← hyz]; exact hne, x, hxZ,
    List.prefix_refl _⟩
  exact Finset.disjoint_left.mp P.hYZ h1 h2

end TestPair

-- The edge at a leaf (the root edge if the leaf is the root `[false]`).
def pend (T : UTree X) (x : X) : List Bool := if uaddr T x = [false] then [true] else uaddr T x

namespace TestPair

variable {T : UTree X} (P : TestPair T)

-- The pendant-edge lemma for a leaf of the first test subtree; the second follows by symmetry.
theorem pend_mem_aux {y z : List Bool} {SY SZ : Finset X} {tY tZ : RTree X}
    (hy : usub T y = some tY) (hz : usub T z = some tZ)
    (bY : ∀ x ∈ SY, x ∈ T.labels ∧ y <+: uaddr T x) (bZ : ∀ x ∈ SZ, x ∈ T.labels ∧ z <+: uaddr T x)
    (hSZ : SZ.Nonempty) (hS : Disjoint SY SZ) {x : X} (hx : x ∈ SY) :
    pend T x ∈ edgesBelow T y SY ∪ pathE y z := by
  have hy0 := ne_nil_of_usub hy
  have hz0 := ne_nil_of_usub hz
  obtain ⟨hxl, hyx⟩ := bY x hx
  by_cases hne : uaddr T x = y
  · have hleaf : usub T y = some (.leaf x) := hne ▸ usub_uaddr hxl
    have hyz : y ≠ z := by
      rintro rfl
      obtain ⟨x', hx'⟩ := hSZ
      have h1 := eq_of_leaf_prefix hleaf (bZ x' hx').2 (by rw [usub_uaddr (bZ x' hx').1]; rfl)
      have : x' = x := uaddr_inj (bZ x' hx').1 hxl (h1.trans hne.symm)
      exact Finset.disjoint_left.mp hS hx (this ▸ hx')
    refine Finset.mem_union_right _ ?_
    by_cases hroot : y = [false]
    · have hp : pend T x = [true] := by simp [pend, hne, hroot]
      rw [hp]
      refine Finset.mem_symmDiff.mpr (Or.inr ⟨?_, by rw [hroot]; simp [ancE]⟩)
      rcases z with _ | ⟨c, q⟩
      · exact absurd rfl hz0
      · cases c
        · exfalso
          have h1 := eq_of_leaf_prefix hleaf (show y <+: false :: q by
            rw [hroot]; exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩) (by rw [hz]; rfl)
          exact hyz h1.symm
        · exact (mem_ancE_iff (by simp)).mpr ⟨List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
            by simp, by simp⟩
    · have hp : pend T x = y := by simp [pend, hne, hroot]
      rw [hp]
      refine Finset.mem_symmDiff.mpr (Or.inl ⟨(mem_ancE_iff hy0).mpr ⟨List.prefix_refl _, hy0,
        hroot⟩, fun h => ?_⟩)
      have h1 := eq_of_leaf_prefix hleaf ((mem_ancE_iff hz0).mp h).1 (by rw [hz]; rfl)
      exact hyz h1.symm
  · have hlen : y.length < (uaddr T x).length :=
      lt_of_le_of_ne hyx.length_le fun h => hne (hyx.eq_of_length h).symm
    have h1 : uaddr T x ≠ [false] := fun h => by
      rw [h] at hlen; have := List.length_pos_of_ne_nil hy0
      simp only [List.length_cons, List.length_nil] at hlen; omega
    have hp : pend T x = uaddr T x := by simp [pend, h1]
    rw [hp]
    exact Finset.mem_union_left _ (mem_edgesBelow_iff.mpr ⟨hyx, hne, x, hx, List.prefix_refl _⟩)

/- **The edge at each leaf of a test pair lies on its linkage.** -/
theorem pend_mem_linkage (hnd : T.labels.Nodup) (hS : Disjoint P.SY P.SZ) {x : X}
    (hx : x ∈ P.SY ∪ P.SZ) :
    pend T x ∈ edgesBelow T P.y P.SY ∪ edgesBelow T P.z P.SZ ∪ pathE P.y P.z := by
  rcases Finset.mem_union.mp hx with h | h
  · rcases Finset.mem_union.mp (pend_mem_aux P.hy P.hz (P.bY hnd) (P.bZ hnd) P.SZ_nonempty hS h)
      with h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h')
    · exact Finset.mem_union_right _ h'
  · rcases Finset.mem_union.mp (pend_mem_aux P.hz P.hy (P.bZ hnd) (P.bY hnd) P.SY_nonempty
      hS.symm h) with h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
    · refine Finset.mem_union_right _ ?_
      unfold pathE at h' ⊢; rwa [symmDiff_comm]

end TestPair

namespace TestPair

variable {T : UTree X} (P : TestPair T)

theorem RY_lengths (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) : ∀ w ∈ P.RY.lengths, 0 ≤ w :=
  fun w hw => hT w (usub_lengths_subset P.hy w (prune_lengths_subset P.hRY w hw))

theorem RZ_lengths (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) : ∀ w ∈ P.RZ.lengths, 0 ≤ w :=
  fun w hw => hT w (usub_lengths_subset P.hz w (prune_lengths_subset P.hRZ w hw))

/- **The correlation of the two estimates of a test pair**:
`E[α ŝ_y ŝ_z] = α TV(Y) TV(Z) e^{-d(y, z)}`. -/
theorem pmfExp_U [Fintype X] (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hnd : T.labels.Nodup)
    (hS : Disjoint P.SY P.SZ) (α : ℝ) :
    pmfExp (leafLaw T) (fun σ => α * sHat P.RY σ * sHat P.RZ σ) =
      α * tvMargU P.RY * tvMargU P.RZ * Real.exp (-edist T P.y P.z) := by
  have hf : ∀ σ σ' : X → Bool, (∀ x ∈ P.SY ∪ P.SZ, σ x = σ' x) →
      α * sHat P.RY σ * sHat P.RZ σ = α * sHat P.RY σ' * sHat P.RZ σ' := by
    intro σ σ' h
    rw [sHat_congr P.RY fun x hx => h x (Finset.mem_union_left _
        (P.hSY ▸ List.mem_toFinset.mpr hx)),
      sHat_congr P.RZ fun x hx => h x (Finset.mem_union_right _
        (P.hSZ ▸ List.mem_toFinset.mpr hx))]
  have hndR : (RTreeU.node (edist T P.y P.z) P.RY 0 P.RZ).labels.Nodup := by
    rw [RTreeU.labels_node, List.nodup_append]
    refine ⟨prune_labels_nodup P.hRY (usub_labels_nodup hnd P.hy),
      prune_labels_nodup P.hRZ (usub_labels_nodup hnd P.hz), fun x hx x' hx' hxx => ?_⟩
    subst hxx
    exact Finset.disjoint_left.mp hS (P.hSY ▸ List.mem_toFinset.mpr hx)
      (P.hSZ ▸ List.mem_toFinset.mpr hx')
  rw [pmfExp_leafLaw_eq_twoCluster hT hnd P.hy P.hz P.hRY P.hRZ P.hSY P.hSZ P.hYZ P.hco hS hf]
  have : (fun σ => α * sHat P.RY σ * sHat P.RZ σ) = fun σ => α * (sHat P.RY σ * sHat P.RZ σ) := by
    funext σ; ring
  rw [this, pmfExp_const_mul, pmfExp_sHat_mul P.RY P.RZ (edist_nonneg hT P.hy P.hz) le_rfl
    (P.RY_lengths hT) (P.RZ_lengths hT) hndR, add_zero]
  ring

end TestPair

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
