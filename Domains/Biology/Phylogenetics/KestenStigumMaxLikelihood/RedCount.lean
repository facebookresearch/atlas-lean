/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Global

/-!
# Red and yellow vertices as address sets

The red and yellow counts of the colouring, read as the numbers of addresses of `T⁰` (the empty
address standing for the virtual root) at which the vertex is red or yellow; and the bound of the
red vertices with an unclean cluster by the overlap set.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]

/- The addresses of the internal vertices of a rooted tree. -/
def nodeAddrs : RTree X → Finset (List Bool)
  | .leaf _ => ∅
  | .node _ l _ t => insert [] ((nodeAddrs l).map ⟨(false :: ·), List.cons_injective⟩ ∪
      (nodeAddrs t).map ⟨(true :: ·), List.cons_injective⟩)

/- A vertex property holding at the internal vertex at address `q`, with the offset carried
down `q`. -/
def NodeP (P : ℕ → ℝ → RTree X → ℝ → RTree X → Prop) (r : ℕ) (t : RTree X)
    (q : List Bool) : Prop :=
  ∃ a l b t', rsub t q = some (.node a l b t') ∧ P ((nextR ℓ)^[q.length] r) a l b t'

open scoped Classical in
omit [DecidableEq X] in
/- **Recursive vertex counts are address counts.** -/
theorem count_eq (P : ℕ → ℝ → RTree X → ℝ → RTree X → Prop) (n : ℕ → RTree X → ℕ)
    (hleaf : ∀ r x, n r (.leaf x) = 0)
    (hnode : ∀ r a l b t, n r (.node a l b t) =
      (if P r a l b t then 1 else 0) + n (nextR ℓ r) l + n (nextR ℓ r) t) :
    ∀ r t, n r t = ((nodeAddrs t).filter (NodeP ℓ P r t)).card := by
  intro r t
  induction t generalizing r with
  | leaf x => simp [hleaf, nodeAddrs]
  | node a l b t ihl ihr =>
    rw [hnode, ihl, ihr]
    simp only [nodeAddrs]
    rw [Finset.filter_insert, Finset.filter_union]
    have hdisj : Disjoint (((nodeAddrs l).map ⟨(false :: ·), List.cons_injective⟩).filter
        (NodeP ℓ P r (.node a l b t))) (((nodeAddrs t).map ⟨(true :: ·),
        List.cons_injective⟩).filter (NodeP ℓ P r (.node a l b t))) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      obtain ⟨⟨q1, -, rfl⟩, -⟩ := h1
      obtain ⟨⟨q2, -, h⟩, -⟩ := h2
      simp at h
    have hmapl : ((nodeAddrs l).map ⟨(false :: ·), List.cons_injective⟩).filter
        (NodeP ℓ P r (.node a l b t)) = ((nodeAddrs l).filter (NodeP ℓ P (nextR ℓ r) l)).map
        ⟨(false :: ·), List.cons_injective⟩ := by
      rw [Finset.filter_map]; congr 1
    have hmapr : ((nodeAddrs t).map ⟨(true :: ·), List.cons_injective⟩).filter
        (NodeP ℓ P r (.node a l b t)) = ((nodeAddrs t).filter (NodeP ℓ P (nextR ℓ r) t)).map
        ⟨(true :: ·), List.cons_injective⟩ := by
      rw [Finset.filter_map]; congr 1
    have hroot : NodeP ℓ P r (.node a l b t) [] ↔ P r a l b t := by
      simp [NodeP, rsub]
    by_cases hP : P r a l b t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hroot.mpr hP)), ite_eq_left_of_eq_true _ _
        (eq_true hP),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_union_of_disjoint hdisj, hmapl, hmapr, Finset.card_map, Finset.card_map]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hP (hroot.mp h))),
        ite_eq_right_of_eq_false _ _ (eq_false hP), Finset.card_union_of_disjoint hdisj, hmapl,
        hmapr, Finset.card_map, Finset.card_map]
      ring

theorem offs_eq_iterate (hℓ : 1 ≤ ℓ) (d : ℕ) : offs ℓ d = (nextR ℓ)^[d] ℓ := by
  induction d with
  | zero => simp [offs]
  | succ d ih => rw [offs_succ hℓ, ih, Function.iterate_succ_apply']

variable (T₀ : UTree X)

open scoped Classical in
/- The red vertices of `T⁰` (the empty address is the virtual root). -/
noncomputable def RedSet : Finset (List Bool) :=
  (nodeAddrs (root0 T₀)).filter (NodeP ℓ (isRed ℓ M) ℓ (root0 T₀))

open scoped Classical in
/- The yellow vertices of `T⁰`. -/
noncomputable def YellowSet : Finset (List Bool) :=
  (nodeAddrs (root0 T₀)).filter (NodeP ℓ (isYellow ℓ M) ℓ (root0 T₀))

theorem card_redSet : (RedSet ℓ M T₀).card = nR ℓ M ℓ (root0 T₀) := by
  classical
  rw [count_eq ℓ (isRed ℓ M) (nR ℓ M) (fun r x => by simp [nR])
    (fun r a l b t => by simp [nR]) ℓ (root0 T₀)]
  rfl

theorem card_yellowSet : (YellowSet ℓ M T₀).card = nY ℓ M ℓ (root0 T₀) := by
  classical
  rw [count_eq ℓ (isYellow ℓ M) (nY ℓ M) (fun r x => by simp [nY])
    (fun r a l b t => by simp [nY]) ℓ (root0 T₀)]
  rfl

/- **At most as many yellow vertices as red ones.** -/
theorem card_yellow_le (hℓ : 1 ≤ ℓ) : (YellowSet ℓ M T₀).card ≤ (RedSet ℓ M T₀).card := by
  rw [card_redSet, card_yellowSet]
  have := nY_add_ngTop_le (ℓ := ℓ) (M := M) hℓ hℓ le_rfl (root0 T₀)
  omega

variable {T₀}

omit [DecidableEq X] in
theorem rsub_root0_append {u : List Bool} {a b : ℝ} {l t : RTree X}
    (hu : rsub (root0 T₀) u = some (.node a l b t)) (c : Bool) :
    usub T₀ (u ++ [c]) = some (if c then t else l) := by
  rw [← rsub_root0 T₀ (by simp), rsub_append, hu]
  cases c <;> simp [rsub]

/- **The facts about a red vertex.** -/
theorem redSet_props (hℓ : 1 ≤ ℓ) {u : List Bool} (hu : u ∈ RedSet ℓ M T₀) :
    u.length % ℓ = 0 ∧ gpA ℓ M T₀ u = none ∧ ∃ a c W, comb a (gpA ℓ M T₀ (u ++ [false])) c
      (gpA ℓ M T₀ (u ++ [true])) = some W ∧ 2 ^ ℓ - 1 ≤ cnt W ℓ ∧ ¬M W.labels.toFinset := by
  classical
  simp only [RedSet, Finset.mem_filter, NodeP] at hu
  obtain ⟨-, a, l, b, t, hut, hr, W, hW, hcnt, hM⟩ := hu
  rw [hr] at hW
  rw [← offs_eq_iterate ℓ hℓ] at hr
  have hlev : u.length % ℓ = 0 := by
    unfold offs at hr; have := Nat.mod_lt u.length (by omega : 0 < ℓ); omega
  have hch : ∀ c : Bool, gpA ℓ M T₀ (u ++ [c]) = gp ℓ M (nextR ℓ ℓ) (if c then t else l) := by
    intro c
    simp only [gpA, rsub_root0_append hut c, Option.bind_some, List.length_append,
      List.length_singleton, offs_succ hℓ, hr]
  refine ⟨hlev, ?_, a, b, W, ?_, hcnt, hM⟩
  · rcases u with _ | ⟨c, u⟩
    · rfl
    · simp only [gpA]
      rw [← rsub_root0 T₀ (by simp), hut, Option.bind_some, hr]
      simp only [gp, ite_true]
      simp only [wb] at hW
      rw [hW]; simp [hM]
  · rw [hch false, hch true]; simpa [wb] using hW

variable {T₁ : UTree X} (hL₀ : ∀ x : X, x ∈ T₀.labels) (hnd₀ : T₀.labels.Nodup)
  (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₁ : ∀ x : X, x ∈ T₁.labels)

section red

variable (T₀ T₁) in
/- A good red vertex: every cluster met by its would-be cluster is clean. -/
def GoodRed (u : List Bool) : Prop :=
  ∀ a c W, comb a (gpA ℓ M T₀ (u ++ [false])) c (gpA ℓ M T₀ (u ++ [true])) = some W →
    ∀ x ∈ W.labels, Clean ℓ M T₀ T₁ (croot ℓ M T₀ x)

/- The `ℓ`-parent of a cluster root. -/
def lpar (c : List Bool) : List Bool := c.take (((c.length - 1) / ℓ) * ℓ)

include hL₀ hnd₀ in
theorem lpar_croot (hℓ : 1 ≤ ℓ) {u : List Bool} (hul : u.length % ℓ = 0)
    (hu0 : gpA ℓ M T₀ u = none) {a c : ℝ} {W : RTreeU X}
    (hW : comb a (gpA ℓ M T₀ (u ++ [false])) c (gpA ℓ M T₀ (u ++ [true])) = some W) {x : X}
    (hx : x ∈ W.labels) : lpar ℓ (croot ℓ M T₀ x) = u := by
  obtain ⟨b, Wb, hWb, hxb⟩ := mem_comb_labels ℓ M hW hx
  obtain ⟨h1, h2, h3⟩ := croot_under ℓ M hL₀ hnd₀ hℓ hul hu0 hWb hxb
  have hlt : u.length < (croot ℓ M T₀ x).length :=
    lt_of_le_of_ne h1.length_le fun h => h2 (h1.eq_of_length h)
  have hq : ((croot ℓ M T₀ x).length - 1) / ℓ * ℓ = u.length := by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hul
    have : ((croot ℓ M T₀ x).length - 1) / ℓ = q :=
      Nat.div_eq_of_lt_le (by rw [mul_comm, ← hq]; omega)
        (by rw [add_mul, one_mul, mul_comm, ← hq]; omega)
    rw [this, mul_comm, ← hq]
  unfold lpar
  rw [hq]
  obtain ⟨s, hs⟩ := h1
  rw [← hs]; simp

open scoped Classical in
include hpos₀ hpos₁ hL₀ hL₁ hnd₀ in
/- **Bad red vertices are at most the overlap pairs.** -/
theorem card_bad_le (hℓ : 3 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z)) :
    ((RedSet ℓ M T₀).filter fun u => ¬GoodRed ℓ M T₀ T₁ u).card ≤
      (Opairs ℓ M T₀ T₁).card := by
  classical
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := Opairs ℓ M T₀ T₁)
    (f := fun cv => lpar ℓ cv.1))
  intro u hu
  rw [Finset.mem_filter] at hu
  obtain ⟨hu, hbad⟩ := hu
  obtain ⟨hul, hu0, -⟩ := redSet_props ℓ M (by omega) hu
  simp only [GoodRed, not_forall] at hbad
  obtain ⟨a, c, W, hW, x, hx, hcl⟩ := hbad
  obtain ⟨v, hv⟩ := opair_of_unclean ℓ M hL₀ hnd₀ hpos₀ hpos₁ hL₁ hℓ hMM hcl
  exact Finset.mem_image.mpr ⟨_, hv, lpar_croot ℓ M hL₀ hnd₀ (by omega) hul hu0 hW hx⟩

end red

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
