/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/geometry.v` and `theories/proof/coloring.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Coloring

/-!
# Lemmas on the geometric predicates of hypermaps

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`geometry.v`): the lemmas of that file, about the predicates defined in
`MathlibExt.Combinatorics.FourColor.Geometry`.

## Main statements

* `CyclePath.getElem`, `Hypermap.sameCycle_iff_mem_of_cyclePath`: a cycle of a function lists
  the iterates of its first entry, and for a permutation it is exactly an orbit.
* `cyclePath_imp`, `cyclePath_map_iff`, `cyclePath_rotate_iff`: cyclic paths under a weaker
  relation, a map and a rotation.
* `Hypermap.arity_of_cface`, `Hypermap.arity_face`: arity is constant on faces.
* `Hypermap.fband_face`, `Hypermap.kernel_face`: face bands and kernels are face-closed.
* `Hypermap.Simple.nodup`, `Hypermap.Simple.eq_of_cface`: face-simple lists.
* `Hypermap.adj_of_cface_left`, `Hypermap.adj_of_cface_right`, `Hypermap.adj_node`,
  `Hypermap.adj_symm`: adjacency.
* `Hypermap.mem_insertE`: membership in the edge closure of a list of a plain map.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-! ### Cycles of functions -/

/-- A chain of a function graph lists the iterates of its first entry. -/
theorem isChain_getElem {α : Type*} {f : α → α} :
    ∀ (x : α) (l : List α), List.IsChain (fun a b => f a = b) (x :: l) →
      ∀ i (hi : i < (x :: l).length), (x :: l)[i] = f^[i] x
  | x, [], _, 0, _ => rfl
  | x, y :: l, h, i, hi => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨rfl, h⟩ := h
    rcases i with _ | i
    · rfl
    · rw [List.getElem_cons_succ, isChain_getElem (f x) l h i (by simpa using hi),
        Function.iterate_succ_apply]

theorem CyclePath.getElem {α : Type*} {f : α → α} {x : α} {q : List α}
    (h : CyclePath (fun a b => f a = b) (x :: q)) (i : ℕ) (hi : i < q.length + 1) :
    (x :: q)[i]'(by simpa using hi) = f^[i] x := by
  have := isChain_getElem x (q ++ [x]) h i (by simp; omega)
  rw [← this]
  rcases i with _ | i
  · rfl
  · simp only [List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp at hi ⊢; omega)]

/-- A cycle `x :: q` of `f` closes: `f^[q.length + 1] x = x`. -/
theorem CyclePath.iterate_length {α : Type*} {f : α → α} {x : α} {q : List α}
    (h : CyclePath (fun a b => f a = b) (x :: q)) : f^[q.length + 1] x = x := by
  have := isChain_getElem x (q ++ [x]) h (q.length + 1) (by simp)
  rw [← this, List.getElem_cons_succ, List.getElem_append_right (by simp)]
  simp

/-- The entries of a cycle `x :: q` of `f` are the iterates `f^[i] x`, `i < q.length + 1`. -/
theorem CyclePath.mem_iff {α : Type*} {f : α → α} {x : α} {q : List α}
    (h : CyclePath (fun a b => f a = b) (x :: q)) (y : α) :
    y ∈ x :: q ↔ ∃ i < q.length + 1, f^[i] x = y := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using hi, (h.getElem i (by simpa using hi)).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using hi, h.getElem i hi⟩

theorem CyclePath.apply_mem {α : Type*} {f : α → α} {p : List α}
    (h : CyclePath (fun a b => f a = b) p) {y : α} (hy : y ∈ p) : f y ∈ p := by
  rcases p with _ | ⟨x, q⟩
  · simp at hy
  obtain ⟨i, hi, rfl⟩ := (h.mem_iff _).1 hy
  refine (h.mem_iff _).2 ⟨(i + 1) % (q.length + 1), Nat.mod_lt _ (by omega), ?_⟩
  rw [Function.IsPeriodicPt.iterate_mod_apply h.iterate_length, Function.iterate_succ_apply']

/-- A cyclic `R`-path is a cyclic `S`-path when `R` implies `S`. -/
lemma cyclePath_imp {α : Type*} {R S : α → α → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l : List α}, CyclePath R l → CyclePath S l
  | [], _ => trivial
  | _ :: _, hl => List.IsChain.imp (fun a b => h a b) hl

/-- The image of `l` under `f` is a cyclic `R`-path exactly when `l` is a cyclic path for the
pullback of `R` along `f`. -/
lemma cyclePath_map_iff {α β : Type*} (f : β → α) {R : α → α → Prop} :
    ∀ {l : List β}, CyclePath R (l.map f) ↔ CyclePath (fun a b => R (f a) (f b)) l
  | [] => Iff.rfl
  | a :: l => by
    change List.IsChain R ((f a :: l.map f) ++ [f a]) ↔ List.IsChain _ ((a :: l) ++ [a])
    rw [← List.isChain_map f]
    simp

/-- `CyclePath` is invariant under rotation. -/
lemma cyclePath_rotate_iff {α : Type*} (R : α → α → Prop) (l : List α) (n : ℕ) :
    CyclePath R (l.rotate n) ↔ CyclePath R l := by
  rw [cyclePath_iff_cycle_chain, cyclePath_iff_cycle_chain,
    Cycle.coe_eq_coe.mpr (List.IsRotated.forall l n)]

namespace Hypermap

/-- For a permutation, a cycle through `x` is exactly the cycle of `x`
(Gonthier's `fconnect_cycle`). -/
theorem sameCycle_iff_mem_of_cyclePath {α : Type*} {σ : Equiv.Perm α}
    {p : List α} (h : CyclePath (fun a b => σ a = b) p) {x : α} (hx : x ∈ p) (y : α) :
    σ.SameCycle x y ↔ y ∈ p := by
  constructor
  · intro hxy
    have := Equiv.Perm.SameCycle.eq_of_invariant (σ := σ) (fun a => a ∈ p)
      (fun a => propext ⟨fun ha => ?_, fun ha => h.apply_mem ha⟩) hxy
    · exact cast this hx
    · rcases p with _ | ⟨z, q⟩
      · simp at ha
      obtain ⟨i, hi, hia⟩ := (h.mem_iff _).1 ha
      have hp := h.iterate_length
      rcases i with _ | i
      · -- `σ a = z`, so `a = σ^[q.length] z ∈ p`
        have : a = σ^[q.length] z := by
          apply σ.injective
          rw [← Function.iterate_succ_apply' σ, hp]
          exact hia.symm
        exact (h.mem_iff _).2 ⟨q.length, by omega, this.symm⟩
      · have : a = σ^[i] z := σ.injective (by rw [← Function.iterate_succ_apply' σ]; exact hia.symm)
        exact (h.mem_iff _).2 ⟨i, by omega, this.symm⟩
  · intro hy
    rcases p with _ | ⟨z, q⟩
    · simp at hy
    obtain ⟨i, -, rfl⟩ := (h.mem_iff _).1 hx
    obtain ⟨j, -, rfl⟩ := (h.mem_iff _).1 hy
    have hzx : σ.SameCycle z (σ^[i] z) :=
      sameCycle_of_pow_eq i (by rw [Equiv.Perm.iterate_eq_pow])
    have hzy : σ.SameCycle z (σ^[j] z) :=
      sameCycle_of_pow_eq j (by rw [Equiv.Perm.iterate_eq_pow])
    exact hzx.symm.trans hzy

variable (G : Hypermap)

theorem facePerm_pow_apply (n : ℕ) (x : G.Dart) : (G.facePerm ^ n) x = G.face^[n] x := by
  rw [← Equiv.Perm.iterate_eq_pow]; rfl

theorem nodePerm_pow_apply (n : ℕ) (x : G.Dart) : (G.nodePerm ^ n) x = G.node^[n] x := by
  rw [← Equiv.Perm.iterate_eq_pow]; rfl

theorem edgePerm_pow_apply (n : ℕ) (x : G.Dart) : (G.edgePerm ^ n) x = G.edge^[n] x := by
  rw [← Equiv.Perm.iterate_eq_pow]; rfl

/-! ### Orbit relations -/

theorem cface_refl (x : G.Dart) : G.cface x x := Equiv.Perm.SameCycle.refl _ _

theorem cnode_refl (x : G.Dart) : G.cnode x x := Equiv.Perm.SameCycle.refl _ _

theorem cedge_refl (x : G.Dart) : G.cedge x x := Equiv.Perm.SameCycle.refl _ _

variable {G}

theorem cface_symm {x y : G.Dart} (h : G.cface x y) : G.cface y x :=
  Equiv.Perm.SameCycle.symm h

theorem cface_trans {x y z : G.Dart} (h₁ : G.cface x y) (h₂ : G.cface y z) : G.cface x z :=
  Equiv.Perm.SameCycle.trans h₁ h₂

theorem cnode_symm {x y : G.Dart} (h : G.cnode x y) : G.cnode y x :=
  Equiv.Perm.SameCycle.symm h

theorem cnode_trans {x y z : G.Dart} (h₁ : G.cnode x y) (h₂ : G.cnode y z) : G.cnode x z :=
  Equiv.Perm.SameCycle.trans h₁ h₂

theorem cedge_symm {x y : G.Dart} (h : G.cedge x y) : G.cedge y x :=
  Equiv.Perm.SameCycle.symm h

theorem cedge_trans {x y z : G.Dart} (h₁ : G.cedge x y) (h₂ : G.cedge y z) : G.cedge x z :=
  Equiv.Perm.SameCycle.trans h₁ h₂

variable (G) in
theorem cface_face (x : G.Dart) : G.cface x (G.face x) := sameCycle_of_pow_eq 1 rfl

variable (G) in
theorem cnode_node (x : G.Dart) : G.cnode x (G.node x) := sameCycle_of_pow_eq 1 rfl

variable (G) in
theorem cedge_edge (x : G.Dart) : G.cedge x (G.edge x) := sameCycle_of_pow_eq 1 rfl

variable (G) in
theorem cface_face_iterate (x : G.Dart) (n : ℕ) : G.cface x (G.face^[n] x) :=
  sameCycle_of_pow_eq n (G.facePerm_pow_apply n x)

theorem cface_face_left {x y : G.Dart} : G.cface (G.face x) y ↔ G.cface x y :=
  Equiv.Perm.sameCycle_apply_left

theorem cface_face_right {x y : G.Dart} : G.cface x (G.face y) ↔ G.cface x y :=
  Equiv.Perm.sameCycle_apply_right

theorem cnode_node_left {x y : G.Dart} : G.cnode (G.node x) y ↔ G.cnode x y :=
  Equiv.Perm.sameCycle_apply_left

theorem cnode_node_right {x y : G.Dart} : G.cnode x (G.node y) ↔ G.cnode x y :=
  Equiv.Perm.sameCycle_apply_right

theorem cedge_edge_left {x y : G.Dart} : G.cedge (G.edge x) y ↔ G.cedge x y :=
  Equiv.Perm.sameCycle_apply_left

theorem cedge_edge_right {x y : G.Dart} : G.cedge x (G.edge y) ↔ G.cedge x y :=
  Equiv.Perm.sameCycle_apply_right

theorem cface_iff_exists_iterate {x y : G.Dart} :
    G.cface x y ↔ ∃ n : ℕ, G.face^[n] x = y := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := G.facePerm) h
    exact ⟨n, by rw [← hn, facePerm_pow_apply]⟩
  · rintro ⟨n, rfl⟩
    exact cface_face_iterate G x n

/-! ### Face arity -/

theorem mem_periodicPts_face (x : G.Dart) : x ∈ Function.periodicPts G.face :=
  ⟨orderOf G.facePerm, orderOf_pos _, by
    change G.face^[_] x = x
    rw [← facePerm_pow_apply, pow_orderOf_eq_one]; rfl⟩

theorem arity_face_iterate (x : G.Dart) (n : ℕ) : G.arity (G.face^[n] x) = G.arity x :=
  Function.minimalPeriod_apply_iterate (G.mem_periodicPts_face x) n

theorem arity_face (x : G.Dart) : G.arity (G.face x) = G.arity x :=
  G.arity_face_iterate x 1

theorem arity_of_cface {x y : G.Dart} (h : G.cface x y) : G.arity x = G.arity y := by
  obtain ⟨n, rfl⟩ := cface_iff_exists_iterate.1 h
  exact (G.arity_face_iterate x n).symm

theorem face_iterate_arity (x : G.Dart) : G.face^[G.arity x] x = x :=
  Function.iterate_minimalPeriod

theorem arity_pos (x : G.Dart) : 0 < G.arity x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (G.mem_periodicPts_face x)

/-! ### Face bands and kernels -/

theorem fband_of_mem {p : List G.Dart} {x : G.Dart} (hx : x ∈ p) : G.fband p x :=
  ⟨x, hx, G.cface_refl x⟩

theorem fband_of_cface {p : List G.Dart} {x y : G.Dart} (h : G.cface x y) :
    G.fband p x ↔ G.fband p y :=
  ⟨fun ⟨z, hz, hxz⟩ => ⟨z, hz, cface_trans (cface_symm h) hxz⟩,
    fun ⟨z, hz, hyz⟩ => ⟨z, hz, cface_trans h hyz⟩⟩

theorem fband_face (p : List G.Dart) (x : G.Dart) : G.fband p (G.face x) ↔ G.fband p x :=
  (fband_of_cface (G.cface_face x)).symm

theorem kernel_face (p : List G.Dart) (x : G.Dart) : G.kernel p (G.face x) ↔ G.kernel p x :=
  not_congr (G.fband_face p x)

theorem not_mem_of_kernel {p : List G.Dart} {x : G.Dart} (h : G.kernel p x) : x ∉ p :=
  fun hx => h (fband_of_mem hx)

theorem fband_cons (x : G.Dart) (p : List G.Dart) (y : G.Dart) :
    G.fband (x :: p) y ↔ G.cface y x ∨ G.fband p y := by
  simp [fband]

theorem fband_append (p₁ p₂ : List G.Dart) (y : G.Dart) :
    G.fband (p₁ ++ p₂) y ↔ G.fband p₁ y ∨ G.fband p₂ y := by
  simp only [fband, List.mem_append]
  constructor
  · rintro ⟨z, hz | hz, h⟩
    exacts [Or.inl ⟨z, hz, h⟩, Or.inr ⟨z, hz, h⟩]
  · rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩)
    exacts [⟨z, Or.inl hz, h⟩, ⟨z, Or.inr hz, h⟩]

theorem fband_of_perm {p q : List G.Dart} (h : p.Perm q) (y : G.Dart) :
    G.fband p y ↔ G.fband q y := by
  simp only [fband, h.mem_iff]

theorem fband_reverse (p : List G.Dart) (y : G.Dart) : G.fband p.reverse y ↔ G.fband p y :=
  fband_of_perm (List.reverse_perm p) y

theorem fband_rotate (p : List G.Dart) (n : ℕ) (y : G.Dart) :
    G.fband (p.rotate n) y ↔ G.fband p y :=
  fband_of_perm (List.rotate_perm p n) y

/-! ### Face-simple lists -/

theorem Simple.nodup {p : List G.Dart} (h : G.Simple p) : p.Nodup :=
  h.imp fun {a b} hab e => hab (by rw [e]; exact G.cface_refl b)

theorem simple_cons (x : G.Dart) (p : List G.Dart) :
    G.Simple (x :: p) ↔ ¬ G.fband p x ∧ G.Simple p := by
  simp only [Simple, List.pairwise_cons, fband, not_exists, not_and]

theorem Simple.eq_of_cface {p : List G.Dart} (h : G.Simple p) {x y : G.Dart} (hx : x ∈ p)
    (hy : y ∈ p) (hxy : G.cface x y) : x = y := by
  induction p with
  | nil => simp at hx
  | cons a p ih =>
    rw [simple_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd ⟨y, hy', hxy⟩ h.1
    · exact absurd ⟨x, hx', cface_symm hxy⟩ h.1
    · exact ih h.2 hx' hy'

theorem Simple.reverse {p : List G.Dart} (h : G.Simple p) : G.Simple p.reverse :=
  List.pairwise_reverse.2 (h.imp fun h h' => h (cface_symm h'))

theorem simple_rotate (p : List G.Dart) (n : ℕ) : G.Simple (p.rotate n) ↔ G.Simple p :=
  (List.rotate_perm p n).pairwise_iff fun h h' => h (cface_symm h')

/-! ### Adjacency -/

theorem rlink_of_cface_right {x y₁ y₂ : G.Dart} (h : G.cface y₁ y₂) :
    G.rlink x y₁ ↔ G.rlink x y₂ :=
  ⟨fun h' => cface_trans h' h, fun h' => cface_trans h' (cface_symm h)⟩

theorem adj_of_cface_left {x₁ x₂ : G.Dart} (h : G.cface x₁ x₂) (y : G.Dart) :
    G.adj x₁ y ↔ G.adj x₂ y :=
  ⟨fun ⟨z, hz, hzy⟩ => ⟨z, cface_trans (cface_symm h) hz, hzy⟩,
    fun ⟨z, hz, hzy⟩ => ⟨z, cface_trans h hz, hzy⟩⟩

theorem adj_of_cface_right {y₁ y₂ : G.Dart} (h : G.cface y₁ y₂) (x : G.Dart) :
    G.adj x y₁ ↔ G.adj x y₂ :=
  ⟨fun ⟨z, hz, hzy⟩ => ⟨z, hz, (rlink_of_cface_right h).1 hzy⟩,
    fun ⟨z, hz, hzy⟩ => ⟨z, hz, (rlink_of_cface_right h).2 hzy⟩⟩

theorem adj_face_left (x y : G.Dart) : G.adj (G.face x) y ↔ G.adj x y :=
  (adj_of_cface_left (G.cface_face x) y).symm

theorem adj_face_right (x y : G.Dart) : G.adj x (G.face y) ↔ G.adj x y :=
  (adj_of_cface_right (G.cface_face y) x).symm

theorem adj_node (x : G.Dart) : G.adj (G.node x) x := by
  have := G.adj_edge (G.node x)
  rwa [← adj_face_right, face_edge_node] at this

theorem adj_symm (hG : G.Plain) {x y : G.Dart} (h : G.adj x y) : G.adj y x := by
  obtain ⟨z, hxz, hzy⟩ := h
  refine ⟨G.edge z, cface_symm hzy, ?_⟩
  change G.cface (G.edge (G.edge z)) x
  rw [(hG z).1]
  exact cface_symm hxz

theorem not_cface_of_not_adj_of_adj {x y₁ y₂ : G.Dart} (h₁ : ¬ G.adj x y₁) (h₂ : G.adj x y₂) :
    ¬ G.cface y₁ y₂ := fun h => h₁ ((adj_of_cface_right h x).2 h₂)

theorem not_cface_of_adj (hG : G.Bridgeless) {x y : G.Dart} (h : G.adj x y) : ¬ G.cface x y := by
  obtain ⟨z, hxz, hzy⟩ := h
  intro hxy
  exact hG z (cface_trans (cface_trans (cface_symm hxz) hxy) (cface_symm hzy))

theorem card_sameCycle_eq {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α)
    (S : Finset α) (hx : x ∈ S) (hS : ∀ a, σ a ∈ S ↔ a ∈ S)
    (hc : ∀ a ∈ S, σ.SameCycle x a) : Nat.card {y // σ.SameCycle x y} = S.card := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ?_, hc a⟩
  have := h.eq_of_invariant (fun b => b ∈ S) (fun b => propext (hS b))
  exact cast this hx

theorem card_eq_mul_numOrbits {α : Type*} [Finite α] (σ : Equiv.Perm α) (k : ℕ)
    (h : ∀ x, Nat.card {y // σ.SameCycle x y} = k) : Nat.card α = k * numOrbits σ := by
  classical
  have := Fintype.ofFinite α
  let s := Equiv.Perm.SameCycle.setoid σ
  rw [numOrbits, ← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk s)), Nat.card_sigma,
    Nat.card_eq_fintype_card (α := Quotient s), mul_comm, ← smul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h x =>
    rw [← h x]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y =>
      ⟨fun hy => (Quotient.exact hy).symm, fun hy => Quotient.sound hy.symm⟩)

theorem card_eq_two_mul_numOrbits {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (h : ∀ x, σ (σ x) = x ∧ σ x ≠ x) : Nat.card α = 2 * numOrbits σ := by
  classical
  refine card_eq_mul_numOrbits σ 2 fun x => ?_
  rw [card_sameCycle_eq σ x {x, σ x} (by simp) ?_ ?_]
  · rw [Finset.card_pair (h x).2.symm]
  · intro a
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (ha | ha)
      · right; rw [← ha, (h a).1]
      · left; exact σ.injective ha
    · rintro (rfl | rfl)
      · right; rfl
      · left; exact (h x).1
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact sameCycle_of_pow_eq 1 rfl

theorem card_eq_three_mul_numOrbits {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (h : ∀ x, σ (σ (σ x)) = x ∧ σ x ≠ x) :
    Nat.card α = 3 * numOrbits σ := by
  classical
  refine card_eq_mul_numOrbits σ 3 fun x => ?_
  have h1 : σ x ≠ x := (h x).2
  have h2 : σ (σ x) ≠ x := fun e => h1 (by have := (h x).1; rwa [e] at this)
  have h3 : σ (σ x) ≠ σ x := fun e => h1 (σ.injective e)
  rw [card_sameCycle_eq σ x {x, σ x, σ (σ x)} (by simp) ?_ ?_]
  · rw [Finset.card_insert_of_notMem (by simp [h1.symm, h2.symm]),
      Finset.card_pair h3.symm]
  · intro a
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (ha | ha | ha)
      · right; right; rw [← ha, (h a).1]
      · left; exact σ.injective ha
      · right; left; exact σ.injective ha
    · rintro (rfl | rfl | rfl)
      · right; left; rfl
      · right; right; rfl
      · left; exact (h x).1
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact sameCycle_of_pow_eq 1 rfl
    · exact sameCycle_of_pow_eq 2 rfl

/-- Orbit count of a permutation whose orbits are a duplicate-free cycle `r` and orbits of size
three: `card = r.length + 3 * (numOrbits σ - [r ≠ []])`. -/
theorem card_eq_of_quasicubic {α : Type*} [Finite α] (σ : Equiv.Perm α) (r : List α)
    (hr : UCycle (fun a b => σ a = b) r) (h3 : ∀ x, x ∉ r → σ (σ (σ x)) = x ∧ σ x ≠ x) :
    Nat.card α + 3 * (if r = [] then 0 else 1) = r.length + 3 * numOrbits σ := by
  classical
  have := Fintype.ofFinite α
  let s := Equiv.Perm.SameCycle.setoid σ
  have hfib : ∀ x, x ∉ r → Nat.card {y // σ.SameCycle x y} = 3 := by
    intro x hx
    have h1 : σ x ≠ x := (h3 x hx).2
    have hnr : ∀ y, σ y ∈ r → y ∈ r := fun y hy =>
      (sameCycle_iff_mem_of_cyclePath hr.1 hy y).1 (sameCycle_of_pow_eq 1 rfl |>.symm)
    have hx1 : σ x ∉ r := fun h => hx (hnr x h)
    have h2 : σ (σ x) ≠ x := fun e => h1 (by have := (h3 x hx).1; rwa [e] at this)
    have h3' : σ (σ x) ≠ σ x := fun e => h1 (σ.injective e)
    rw [card_sameCycle_eq σ x {x, σ x, σ (σ x)} (by simp) ?_ ?_]
    · rw [Finset.card_insert_of_notMem (by simp [h1.symm, h2.symm]), Finset.card_pair h3'.symm]
    · intro a
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (ha | ha | ha)
        · right; right; rw [← ha, (h3 a (fun h => hx (by rw [← ha]; exact hr.1.apply_mem h))).1]
        · left; exact σ.injective ha
        · right; left; exact σ.injective ha
      · rintro (rfl | rfl | rfl)
        · right; left; rfl
        · right; right; rfl
        · left; exact (h3 x hx).1
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact sameCycle_of_pow_eq 1 rfl
      · exact sameCycle_of_pow_eq 2 rfl
  rcases r with _ | ⟨z, q⟩
  · simpa using card_eq_mul_numOrbits σ 3 fun x => hfib x (by simp)
  rw [numOrbits, ← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk s)), Nat.card_sigma,
    Nat.card_eq_fintype_card (α := Quotient s), ← Finset.card_univ]
  have hz : z ∈ z :: q := List.mem_cons_self
  have hfq : ∀ c : Quotient s, Nat.card {y // Quotient.mk s y = c} =
      if c = Quotient.mk s z then (z :: q).length else 3 := by
    intro c
    induction c using Quotient.inductionOn with
    | h x =>
      have hc : Nat.card {y // Quotient.mk s y = Quotient.mk s x} =
          Nat.card {y // σ.SameCycle x y} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun y =>
          ⟨fun hy => (Quotient.exact hy).symm, fun hy => Quotient.sound hy.symm⟩)
      rw [hc]
      by_cases hxr : x ∈ z :: q
      · have hq : Quotient.mk s x = Quotient.mk s z := Quotient.sound
          (show x ≈ z from ((sameCycle_iff_mem_of_cyclePath hr.1 hz x).2 hxr).symm)
        simp only [hq, ↓reduceIte]
        rw [card_sameCycle_eq σ x (z :: q).toFinset (by simpa using hxr)
          (fun a => by
            simp only [List.mem_toFinset]
            exact ⟨fun h => (sameCycle_iff_mem_of_cyclePath hr.1 h a).1
              (sameCycle_of_pow_eq 1 rfl |>.symm), fun h => hr.1.apply_mem h⟩)
          (fun a ha => (sameCycle_iff_mem_of_cyclePath hr.1 hxr a).2 (by simpa using ha))]
        exact List.toFinset_card_of_nodup hr.2
      · have hq : Quotient.mk s x ≠ Quotient.mk s z := fun e =>
          hxr ((sameCycle_iff_mem_of_cyclePath hr.1 hz x).1
            (show σ.SameCycle x z from Quotient.exact e).symm)
        simp only [hq, ↓reduceIte]
        exact hfib x hxr
  simp only [hfq]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hcard : (Finset.univ.filter fun c : Quotient s => c = Quotient.mk s z).card = 1 := by
    rw [Finset.card_eq_one]
    exact ⟨Quotient.mk s z, by ext c; simp⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Quotient s)))
    (fun c => c = Quotient.mk s z)
  rw [hcard] at hsplit ⊢
  simp only [reduceCtorEq, ite_false]
  omega

/-! ### The Euler formula for plain (quasi)cubic maps -/

/-- The Euler formula for plain quasicubic connected maps (Gonthier's `quasicubic_Euler`): if `G`
is plain and connected, `r` is a duplicate-free node cycle, and every node off `r` has exactly
three darts, then `G` is planar if and only if
`6 * ((if r = [] then 0 else 1) + #faces) = #darts + 2 * r.length + 12`. -/
theorem quasicubic_Euler {r : List G.Dart} (hG : G.UcyclePlainQuasicubicConnected r) :
    G.Planar ↔ 6 * ((if r = [] then 0 else 1) + numOrbits G.facePerm) =
      Fintype.card G.Dart + (2 * r.length + 12) := by
  have hE := card_eq_two_mul_numOrbits G.edgePerm (fun x => hG.plain x)
  have hN := card_eq_of_quasicubic G.nodePerm r hG.ucycle (fun x hx => hG.quasicubic x hx)
  have hc : G.numComponents = 1 := hG.connected
  rw [Nat.card_eq_fintype_card] at hE hN
  rw [planar_iff_eulerLhs_eq, eulerLhs, eulerRhs, hc]
  split_ifs at hN ⊢ <;> omega

/-- The Euler formula for plain cubic connected maps (Gonthier's `cubic_Euler`): a plain, cubic,
connected map is planar if and only if `6 * #faces = #darts + 12`. -/
theorem cubic_Euler (hG : G.PlainCubicConnected) :
    G.Planar ↔ 6 * numOrbits G.facePerm = Fintype.card G.Dart + 12 := by
  have := quasicubic_Euler (G := G) (r := [])
    { plain := hG.plain
      quasicubic := quasicubic_of_cubic G hG.cubic []
      ucycle := ⟨trivial, List.nodup_nil⟩
      connected := hG.connected }
  simpa using this

/-- Any `rlink` path `x :: p` can be shortened to an `rlink` path `x :: p'` with `p'` face-simple,
the same last dart, `p' = []` exactly when `p = []`, and only darts of `p` (Gonthier's
`simplify_rlink`). -/
theorem simplify_rlink (x : G.Dart) (p : List G.Dart) (hp : List.IsChain G.rlink (x :: p)) :
    ∃ p' : List G.Dart, List.IsChain G.rlink (x :: p') ∧ G.Simple p' ∧
      (x :: p).getLast (List.cons_ne_nil _ _) = (x :: p').getLast (List.cons_ne_nil _ _) ∧
      (p = [] ↔ p' = []) ∧ ∀ y ∈ p', y ∈ p := by
  induction hn : p.length using Nat.strong_induction_on generalizing x p with
  | _ n ih =>
    rcases p with _ | ⟨y, q⟩
    · exact ⟨[], hp, List.Pairwise.nil, rfl, Iff.rfl, fun _ h => h⟩
    rw [List.isChain_cons_cons] at hp
    obtain ⟨hxy, hq⟩ := hp
    by_cases hb : G.fband q y
    · obtain ⟨z, hz, hyz⟩ := hb
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hz
      have hzt : List.IsChain G.rlink (x :: z :: t) := by
        rw [List.isChain_cons_cons]
        refine ⟨(rlink_of_cface_right hyz).1 hxy, ?_⟩
        exact hq.suffix ⟨y :: s, by simp⟩
      obtain ⟨p', h1, h2, h3, h4, h5⟩ :=
        ih (z :: t).length (by simp at hn ⊢; omega) x (z :: t) hzt rfl
      refine ⟨p', h1, h2, ?_, ?_, fun w hw => ?_⟩
      · rw [← h3]
        simp [List.getLast_cons, List.getLast_append_of_ne_nil]
      · simp only [reduceCtorEq, false_iff]
        exact fun h => by simp [h] at h4
      · have := h5 w hw
        simp only [List.mem_cons, List.mem_append] at this ⊢
        tauto
    · obtain ⟨q', h1, h2, h3, h4, h5⟩ := ih q.length (by simp at hn; omega) y q hq rfl
      refine ⟨y :: q', ?_, ?_, ?_, by simp, fun w hw => ?_⟩
      · rw [List.isChain_cons_cons]; exact ⟨hxy, h1⟩
      · rw [simple_cons]
        exact ⟨fun ⟨z, hz, hyz⟩ => hb ⟨z, h5 z hz, hyz⟩, h2⟩
      · simpa [List.getLast_cons] using h3
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h5 w hw)

theorem mem_of_cface_of_face_closed {A : Set G.Dart} (hA : ∀ x, G.face x ∈ A ↔ x ∈ A)
    {x y : G.Dart} (h : G.cface x y) (hx : x ∈ A) : y ∈ A :=
  cast (Equiv.Perm.SameCycle.eq_of_invariant (σ := G.facePerm) (fun z => z ∈ A)
    (fun z => propext (hA z)) h) hx

/-- A preembedding of a face-closed set `A` provides, between a dart `x` with `edge x ∈ A` and
a dart `y ∈ A`, a nonempty face-simple `rlink` path of edge-central darts of `A` (Gonthier's
`preembedding_simple_path`). -/
theorem Preembedding.simple_path {G' : Hypermap} {A : Set G.Dart} {h : G.Dart → G'.Dart}
    (hpre : Preembedding A h) (hA : ∀ x, G.face x ∈ A ↔ x ∈ A) (x y : G.Dart)
    (hx : G.edge x ∈ A) (hy : y ∈ A) :
    ∃ p : List G.Dart, (List.IsChain G.rlink (x :: p) ∧
        G.cface ((x :: p).getLast (List.cons_ne_nil _ _)) y ∧ p ≠ []) ∧
      G.Simple p ∧ ∀ z ∈ p, z ∈ A ∧ z ∈ edgeCentral h := by
  obtain ⟨z, hxz, hz⟩ := hpre.cover _ hx
  obtain ⟨t, hyt, ht⟩ := hpre.cover _ hy
  have hzA : z ∈ A := mem_of_cface_of_face_closed hA hxz hx
  have htA : t ∈ A := mem_of_cface_of_face_closed hA hyt hy
  obtain ⟨p, hp, hpB⟩ := hpre.rlinked z ⟨hzA, hz⟩ t ⟨htA, ht⟩
  obtain ⟨b, rest, hbr⟩ : ∃ b rest, p ++ [t] = b :: rest := by
    rcases p with _ | ⟨b, p⟩
    · exact ⟨t, [], rfl⟩
    · exact ⟨b, p ++ [t], rfl⟩
  have hc : List.IsChain G.rlink (x :: (p ++ [t])) := by
    rw [hbr] at hp ⊢
    rw [List.isChain_cons_cons] at hp ⊢
    refine ⟨?_, hp.2⟩
    have h1 := hp.1
    change G.cface (G.edge (G.node (G.face z))) b at h1
    rw [edge_node_face] at h1
    exact cface_trans hxz h1
  obtain ⟨q, hq1, hq2, hq3, hq4, hq5⟩ := simplify_rlink x (p ++ [t]) hc
  refine ⟨q, ⟨hq1, ?_, fun e => by simp [e] at hq4⟩, hq2, fun w hw => ?_⟩
  · rw [← hq3]
    simpa [List.getLast_cons, List.getLast_append] using cface_symm hyt
  · rcases List.mem_append.1 (hq5 w hw) with hw' | hw'
    · exact hpB w hw'
    · rw [List.mem_singleton.1 hw']; exact ⟨htA, ht⟩

theorem simple_map {G' : Hypermap} (h : G.Dart → G'.Dart)
    (hF : ∀ x y, G'.cface (h x) (h y) ↔ G.cface x y) (p : List G.Dart) :
    G'.Simple (p.map h) ↔ G.Simple p := by
  simp only [Simple, List.pairwise_map, hF]

private theorem srpath_iff (hb : G.Bridgeless) (x₀ : G.Dart) :
    ∀ (p : List G.Dart) (x : G.Dart),
      (List.IsChain G.rlink (x :: (p ++ [x₀])) ∧ G.Simple (x :: p)) ↔ G.srpath x₀ x p
  | [], x => by
    simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true,
      srpath]
    exact ⟨fun h => h.1, fun h => ⟨h, List.pairwise_singleton _ _⟩⟩
  | y :: p, x => by
    simp only [srpath]
    rw [← srpath_iff hb x₀ p y]
    simp only [List.cons_append, List.isChain_cons_cons, simple_cons, fband_cons, not_or]
    constructor
    · rintro ⟨⟨hxy, hc⟩, ⟨-, hnf⟩, hs⟩
      exact ⟨hxy, fun z hz hxz => hnf ⟨z, hz, hxz⟩, hc, hs⟩
    · rintro ⟨hxy, hnf, hc, hs⟩
      refine ⟨⟨hxy, hc⟩, ⟨fun hxy' => hb x ?_, fun ⟨z, hz, hxz⟩ => hnf z hz hxz⟩, hs⟩
      exact cface_trans hxy' (cface_symm hxy)

/-- In a bridgeless map, face-simple `rlink` cycles are the `srcycle`s (Gonthier's
`srcycleI`). -/
theorem srcycle_iff (hb : G.Bridgeless) (r : List G.Dart) :
    G.SCycle G.rlink r ↔ G.srcycle r := by
  rcases r with _ | ⟨x₀, p⟩
  · exact ⟨fun _ => trivial, fun _ => ⟨trivial, List.Pairwise.nil⟩⟩
  · exact srpath_iff hb x₀ p x₀


/-! ### Plain and cubic maps -/

theorem Plain.edge_edge (hG : G.Plain) (x : G.Dart) : G.edge (G.edge x) = x := (hG x).1

theorem Plain.node_face (hG : G.Plain) (x : G.Dart) : G.node (G.face x) = G.edge x := by
  conv_lhs => rw [← hG.edge_edge x]
  exact G.node_face_edge _

theorem Plain.cedge_iff (hG : G.Plain) (x y : G.Dart) : G.cedge x y ↔ y = x ∨ y = G.edge x := by
  have hc : CyclePath (fun a b => G.edgePerm a = b) [x, G.edge x] := by
    simp [CyclePath, hG.edge_edge]
  change G.edgePerm.SameCycle x y ↔ _
  rw [sameCycle_iff_mem_of_cyclePath hc (by simp)]
  simp

theorem Cubic.node_node_node (hG : G.Cubic) (x : G.Dart) : G.node (G.node (G.node x)) = x :=
  (hG x).1

theorem Cubic.node_node (hG : G.Cubic) (x : G.Dart) : G.node (G.node x) = G.face (G.edge x) := by
  conv_lhs => rw [← G.face_edge_node (G.node (G.node x)), hG.node_node_node]

/-! ### Edge closures of lists -/

theorem mem_insertE (hG : G.Plain) (p : List G.Dart) (x : G.Dart) :
    x ∈ G.insertE p ↔ ∃ y ∈ p, G.cedge x y := by
  induction p with
  | nil => simp [insertE]
  | cons y p ih =>
    simp only [insertE, List.mem_cons, ih, or_and_right, exists_or, exists_eq_left]
    have := hG.cedge_iff y x
    constructor
    · rintro (rfl | rfl | h)
      · exact Or.inl (G.cedge_refl _)
      · exact Or.inl (cedge_symm (G.cedge_edge y))
      · exact Or.inr h
    · rintro (h | h)
      · rcases this.1 (cedge_symm h) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)

theorem insertE_append (p₁ p₂ : List G.Dart) :
    G.insertE (p₁ ++ p₂) = G.insertE p₁ ++ G.insertE p₂ := by
  induction p₁ with
  | nil => rfl
  | cons x p ih => simp [insertE, ih]

theorem insertE_drop (p : List G.Dart) (k : ℕ) :
    G.insertE (p.drop k) = (G.insertE p).drop (2 * k) := by
  induction p generalizing k with
  | nil => simp [insertE]
  | cons x p ih =>
    rcases k with _ | k
    · rfl
    · rw [List.drop_succ_cons, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      rfl

theorem insertE_take (p : List G.Dart) (k : ℕ) :
    G.insertE (p.take k) = (G.insertE p).take (2 * k) := by
  induction p generalizing k with
  | nil => simp [insertE]
  | cons x p ih =>
    rcases k with _ | k
    · rfl
    · rw [List.take_succ_cons, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      simp [insertE, ih]

theorem insertE_rotate (p : List G.Dart) (n : ℕ) :
    G.insertE (p.rotate n) = (G.insertE p).rotate (2 * n) := by
  rcases eq_or_ne p [] with rfl | hp
  · simp [insertE]
  have hlen : (G.insertE p).length = 2 * p.length := G.length_insertE p
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod, insertE_append,
    insertE_drop, insertE_take, hlen, Nat.mul_mod_mul_left]

end Hypermap

end MetaMathlibExt.FourColor
