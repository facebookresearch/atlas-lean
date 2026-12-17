/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Coloring

/-!
# Images of matching subtrees

If the leaf metrics of `T⁰` and `T#` agree on a set `S` of leaves, a vertex `v` of `T⁰` with
leaves of `S` in each of its three branches has an image in `T#`: the median of three such
leaves. Its distances to the leaves of `S` are those of `v`, whatever leaves are chosen.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

section Image

variable {T₀ T₁ : UTree X} (hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w)
  (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)

include hT₀ hpos₁ hL₀ hL₁ in
/- **The image of a vertex has the vertex's distances to the matching leaves.** -/
theorem edist_img {S : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {v : List Bool} {tv : RTree X} (hv : usub T₀ v = some tv) {a1 a2 w x : X}
    (h1 : v ++ [false] <+: uaddr T₀ a1) (h2 : v ++ [true] <+: uaddr T₀ a2)
    (hw : ¬v <+: uaddr T₀ w) (ha1 : a1 ∈ S) (ha2 : a2 ∈ S) (hwS : w ∈ S) (hxS : x ∈ S)
    (hx : v ++ [false] <+: uaddr T₀ x ∨ v ++ [true] <+: uaddr T₀ x ∨ ¬v <+: uaddr T₀ x) :
    edist T₁ (med (uaddr T₁ a1) (uaddr T₁ a2) (uaddr T₁ w)) (uaddr T₁ x) =
      edist T₀ v (uaddr T₀ x) := by
  have hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hpos₁ w hw).le
  have v0 := ne_nil_of_usub hv
  -- leaf vertices
  have u0 : ∀ y : X, usub T₀ (uaddr T₀ y) = some (.leaf y) := fun y => usub_uaddr (hL₀ y)
  have u1 : ∀ y : X, usub T₁ (uaddr T₁ y) = some (.leaf y) := fun y => usub_uaddr (hL₁ y)
  have n0 : ∀ y : X, uaddr T₀ y ≠ [] := fun y => ne_nil_of_usub (u0 y)
  have n1 : ∀ y : X, uaddr T₁ y ≠ [] := fun y => ne_nil_of_usub (u1 y)
  have d := fun y hy z hz => hM y hy z hz
  have dsymm : ∀ (T : UTree X) (p q : List Bool), edist T p q = edist T q p := fun T p q => by
    unfold edist pathE; rw [symmDiff_comm]
  -- the median of three leaves in different branches is `v` in `T₀`
  have hmed : ∀ {b1 b2 u : X}, v ++ [false] <+: uaddr T₀ b1 → v ++ [true] <+: uaddr T₀ b2 →
      ¬v <+: uaddr T₀ u → med (uaddr T₀ b1) (uaddr T₀ b2) (uaddr T₀ u) = v :=
    fun hb1 hb2 hu => med_of_branches v0 hb1 hb2 hu (n0 _)
  -- a median in `T₁` has the distance given by the three leaf distances
  have hm1 : ∀ p q r : X, usub T₁ (med (uaddr T₁ p) (uaddr T₁ q) (uaddr T₁ r)) =
      some (Option.get _ (usub_med_isSome (by rw [u1 p]; rfl) (by rw [u1 q]; rfl)
        (c := uaddr T₁ r))) := fun p q r => by simp
  have hm0 : ∀ p q r : X, usub T₀ (med (uaddr T₀ p) (uaddr T₀ q) (uaddr T₀ r)) =
      some (Option.get _ (usub_med_isSome (by rw [u0 p]; rfl) (by rw [u0 q]; rfl)
        (c := uaddr T₀ r))) := fun p q r => by simp
  have dmed1 : ∀ p q r : X, 2 * edist T₁ (med (uaddr T₁ p) (uaddr T₁ q) (uaddr T₁ r)) (uaddr T₁ p) =
      edist T₁ (uaddr T₁ p) (uaddr T₁ q) + edist T₁ (uaddr T₁ p) (uaddr T₁ r) -
        edist T₁ (uaddr T₁ q) (uaddr T₁ r) := fun p q r =>
    edist_med (u1 p) (u1 q) (u1 r) (hm1 p q r)
  have dmed0 : ∀ p q r : X, 2 * edist T₀ (med (uaddr T₀ p) (uaddr T₀ q) (uaddr T₀ r)) (uaddr T₀ p) =
      edist T₀ (uaddr T₀ p) (uaddr T₀ q) + edist T₀ (uaddr T₀ p) (uaddr T₀ r) -
        edist T₀ (uaddr T₀ q) (uaddr T₀ r) := fun p q r =>
    edist_med (u0 p) (u0 q) (u0 r) (hm0 p q r)
  -- vanishing quartet weights pass to `T₁` and give equal medians
  have trans : ∀ {p y q r : X}, p ∈ S → y ∈ S → q ∈ S → r ∈ S →
      qW T₀ (uaddr T₀ p) (uaddr T₀ q) (uaddr T₀ y) (uaddr T₀ r) = 0 →
      qW T₀ (uaddr T₀ p) (uaddr T₀ r) (uaddr T₀ y) (uaddr T₀ q) = 0 →
      (∀ e, qsplit (uaddr T₁ p) (uaddr T₁ q) (uaddr T₁ y) (uaddr T₁ r) e = 0) ∧
        (∀ e, qsplit (uaddr T₁ p) (uaddr T₁ r) (uaddr T₁ y) (uaddr T₁ q) e = 0) := by
    intro p y q r hp hy hq hr z1 z2
    obtain ⟨w1, w2⟩ := qW_transfer hT₀ hT₁ (u0 p) (u0 y) (u0 q) (u0 r) (u1 p) (u1 y) (u1 q)
      (u1 r) (d p hp y hy) (d p hp q hq) (d p hp r hr) (d y hy q hq) (d y hy r hr) (d q hq r hr)
      z1 z2
    exact ⟨qsplit_eq_zero_of_qW hpos₁ (u1 p) (u1 y) w1,
      qsplit_eq_zero_of_qW hpos₁ (u1 p) (u1 y) w2⟩
  have qW0 : ∀ {p q y r : List Bool}, (∀ e, qsplit p q y r e = 0) → qW T₀ p q y r = 0 :=
    fun h => Finset.sum_eq_zero fun e _ => by rw [h e, mul_zero]
  have nf : ¬v ++ [false] <+: uaddr T₀ a2 := fun h' => absurd (prefix_singleton_eq h' h2)
      (by decide)
  have nt : ¬v ++ [true] <+: uaddr T₀ a1 := fun h' => absurd (prefix_singleton_eq h' h1) (by decide)
  have nfw : ¬v ++ [false] <+: uaddr T₀ w := fun h' => hw ((List.prefix_append _ _).trans h')
  have ntw : ¬v ++ [true] <+: uaddr T₀ w := fun h' => hw ((List.prefix_append _ _).trans h')
  rcases hx with hx | hx | hx
  · -- `x` in the branch of `a1`
    have z := fun e => qsplit_eq_zero_of_below h1 hx nf nfw e
    obtain ⟨t1, t2⟩ := trans ha1 hxS ha2 hwS (qW0 fun e => (z e).1) (qW0 fun e => (z e).2)
    rw [med_eq_med (n1 _) (n1 _) (n1 _) (n1 _) t1 t2]
    have e1 := dmed1 x a2 w
    have e0 := dmed0 x a2 w
    rw [hmed hx h2 hw] at e0
    rw [← d x hxS a2 ha2, ← d x hxS w hwS, ← d a2 ha2 w hwS] at e1
    linarith
  · -- `x` in the branch of `a2`
    have z := fun e => qsplit_eq_zero_of_below h2 hx nt ntw e
    obtain ⟨t1, t2⟩ := trans ha2 hxS ha1 hwS (qW0 fun e => (z e).1) (qW0 fun e => (z e).2)
    rw [med_comm12 (n1 _) (n1 _) (n1 _), med_eq_med (n1 _) (n1 _) (n1 _) (n1 _) t1 t2]
    have e1 := dmed1 x a1 w
    have e0 := dmed0 x a1 w
    rw [med_comm12 (n0 _) (n0 _) (n0 _), hmed h1 hx hw] at e0
    rw [← d x hxS a1 ha1, ← d x hxS w hwS, ← d a1 ha1 w hwS] at e1
    linarith
  · -- `x` outside the subtree of `v`
    have hv1 : v <+: uaddr T₀ a1 := (List.prefix_append _ _).trans h1
    have hv2 : v <+: uaddr T₀ a2 := (List.prefix_append _ _).trans h2
    have z := fun e => qsplit_eq_zero_of_below hv1 hv2 hw hx e
    have z1 : ∀ e, qsplit (uaddr T₀ w) (uaddr T₀ a1) (uaddr T₀ x) (uaddr T₀ a2) e = 0 := fun e => by
      rw [← qsplit_swap34, ← qsplit_swap12]; exact (z e).1
    have z2 : ∀ e, qsplit (uaddr T₀ w) (uaddr T₀ a2) (uaddr T₀ x) (uaddr T₀ a1) e = 0 := fun e => by
      rw [← qsplit_swap34, ← qsplit_swap12, ← qsplit_swap]; exact (z e).2
    obtain ⟨t1, t2⟩ := trans hwS hxS ha1 ha2 (qW0 z1) (qW0 z2)
    have perm : ∀ p q r : List Bool, p ≠ [] → q ≠ [] → r ≠ [] → med p q r = med r p q :=
      fun p q r hp hq hr => by rw [med_comm23 hp hq hr, med_comm12 hp hr hq]
    rw [perm _ _ _ (n1 _) (n1 _) (n1 _), med_eq_med (n1 _) (n1 _) (n1 _) (n1 _) t1 t2]
    have e1 := dmed1 x a1 a2
    have e0 := dmed0 x a1 a2
    rw [← perm _ _ _ (n0 _) (n0 _) (n0 _), hmed h1 h2 hx] at e0
    rw [← d x hxS a1 ha1, ← d x hxS a2 ha2, ← d a1 ha1 a2 ha2] at e1
    linarith

end Image

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
