/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWL
public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWLStabilization

/-!
# Equitable-coloring and isomorphism characterization of 1-WL

This file characterizes exact 1-dimensional Weisfeiler–Leman (1-WL) color refinement in terms of
equitable colorings (stable partitions) and graph isomorphisms, building directly on
`GraphMessagePassing.lean`, `GraphMessagePassingWL.lean`, and
`GraphMessagePassingWLStabilization.lean`.

A coloring `c : V → α` of a finite simple graph `G` is *equitable* (`IsEquitableColoring G c`) if
vertices of equal color have equal neighbor color multisets (`neighborFeatures G c`); equivalently,
for every color `a`, they have the same number of neighbors of color `a`. Across two finite colored
graphs `(G, initialG)` and `(H, initialH)`, a *common equitable coloring*
(`IsCommonEquitableColoring`) is a pair `(cG, cH)` into a shared color type with equal vertex color
multisets such that cross-graph color agreement implies both initial-color agreement and
neighbor-multiset agreement.

## Main results

- `isEquitableColoring_iff_card_filter_eq`: equivalence between multiset equitability and equal
  per-color-class neighbor counts.
- `isEquitableColoring_wlColor_iff_stabilizes`: `wlColor G initial k` is equitable if and only if
  1-WL stabilizes at round `k`.
- `isEquitableColoring_wlColor_of_le`: every round `K ≥ Fintype.card V - 1` produces an equitable
  coloring.
- `wlColor_eq_of_isEquitableColoring`: every equitable coloring refining `initial` refines
  `wlColor G initial k` at every round `k`.
- `wlStableSetoid_iff_of_le`: eventual 1-WL vertex color equality coincides with equality at every
  round `K ≥ Fintype.card V - 1`.
- `wlStableSetoid_isGreatest`: `wlStableSetoid G initial` is the unique coarsest (`IsGreatest`)
  equitable equivalence relation on `V` refining `Setoid.ker initial`.
- `wlColor_iso`, `wlColors_iso`, `graphEmbedding_iso`: color-preserving graph isomorphisms preserve
  exact 1-WL colors, 1-WL color multisets, and all message-passing GNN embeddings.
- `wlColors_eq_of_isCommonEquitableColoring`: any common equitable coloring witnesses 1-WL
  indistinguishability at every round.
- `wlColors_forall_eq_iff_exists_isCommonEquitableColoring`: two finite colored graphs have equal
  1-WL color multisets at every round if and only if they admit a common equitable coloring.
- `wlColors_eq_of_le_iff_exists_isCommonEquitableColoring`: finite-round characterization at any
  round `K ≥ min (Fintype.card V) (Fintype.card W) - 1`.
- `graphEmbedding_eq_of_isCommonEquitableColoring`: any two graphs admitting a common equitable
  coloring receive equal embeddings from every message-passing GNN at every depth.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

universe u

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- A coloring `c : V → α` of `G` is equitable (stable) if any two vertices with the same color
have the same multiset of neighbor colors. -/
def IsEquitableColoring {α : Type*} (c : V → α) : Prop :=
  ∀ u v : V, c u = c v → neighborFeatures G c u = neighborFeatures G c v

/-- A common equitable coloring of two colored graphs `(G, initialG)` and `(H, initialH)` is a pair
of colorings `(cG, cH)` into a shared color type with equal vertex color multisets such that
vertices of matching color across `G` and `H` share both their initial color and their neighbor
color multiset. -/
def IsCommonEquitableColoring {C : Type u} (initialG : V → C) (initialH : W → C)
    {α : Type*} (cG : V → α) (cH : W → α) : Prop :=
  Finset.univ.val.map cG = Finset.univ.val.map cH ∧
    (∀ (v : V) (w : W), cG v = cH w → initialG v = initialH w) ∧
    (∀ (v : V) (w : W), cG v = cH w → neighborFeatures G cG v = neighborFeatures H cH w)

/-- The stable 1-WL equivalence relation on `V`: two vertices are equivalent if they receive the
same exact 1-WL color at every round. -/
def wlStableSetoid {C : Type u} (initial : V → C) : Setoid V where
  r u v := ∀ k : ℕ, wlColor G initial k u = wlColor G initial k v
  iseqv :=
    ⟨fun _ _ => rfl, fun h k => (h k).symm, fun h1 h2 k => (h1 k).trans (h2 k)⟩

private theorem count_map_neighborFinset {α : Type*} [DecidableEq α]
    (c : V → α) (u : V) (a : α) :
    Multiset.count a ((G.neighborFinset u).val.map c) =
      ((G.neighborFinset u).filter (fun x => c x = a)).card := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro x _
  exact eq_comm

/-- Multiset equitability is equivalent to the classical degree-per-color-class condition: any two
vertices of the same color have the same number of neighbors of every color `a`. -/
theorem isEquitableColoring_iff_card_filter_eq {α : Type*} [DecidableEq α] (c : V → α) :
    IsEquitableColoring G c ↔
      ∀ u v : V, c u = c v →
        ∀ a : α, ((G.neighborFinset u).filter (fun x => c x = a)).card =
          ((G.neighborFinset v).filter (fun x => c x = a)).card := by
  constructor
  · intro h u v huv a
    have hnb := h u v huv
    simp only [neighborFeatures] at hnb
    rw [← count_map_neighborFinset G c u a,
      ← count_map_neighborFinset G c v a, hnb]
  · intro h u v huv
    simp only [neighborFeatures]
    rw [Multiset.ext]
    intro a
    rw [count_map_neighborFinset G c u a, count_map_neighborFinset G c v a,
      h u v huv a]

/-- Exact 1-WL coloring at round `k` is equitable if and only if round `k` stabilizes on `G`. -/
theorem isEquitableColoring_wlColor_iff_stabilizes {C : Type u} (initial : V → C) (k : ℕ) :
    IsEquitableColoring G (wlColor G initial k) ↔
      ∀ u v : V, wlColor G initial k u = wlColor G initial k v →
        wlColor G initial (k + 1) u = wlColor G initial (k + 1) v := by
  constructor
  · intro h u v huv
    change (wlColor G initial k u, neighborFeatures G (wlColor G initial k) u) =
      (wlColor G initial k v, neighborFeatures G (wlColor G initial k) v)
    rw [huv, h u v huv]
  · intro h u v huv
    exact congrArg Prod.snd (h u v huv)

/-- At every round `K ≥ Fintype.card V - 1`, the exact 1-WL coloring `wlColor G initial K` is an
equitable coloring of `G`. -/
theorem isEquitableColoring_wlColor_of_le {C : Type u} (initial : V → C) {K : ℕ}
    (hK : Fintype.card V - 1 ≤ K) :
    IsEquitableColoring G (wlColor G initial K) := by
  rw [isEquitableColoring_wlColor_iff_stabilizes]
  intro u v huv
  have hK1 : Fintype.card V - 1 ≤ K + 1 := le_trans hK (Nat.le_succ K)
  have hbase := (wlColor_eq_iff_at_card_sub_one G initial hK u v).mp huv
  exact (wlColor_eq_iff_at_card_sub_one G initial hK1 u v).mpr hbase

private theorem map_eq_of_map_eq_fiberwise {X : Type*} {α β : Type*}
    (c : X → α) (g : X → β) (H : ∀ x y : X, c x = c y → g x = g y)
    (s t : Multiset X) (h : Multiset.map c s = Multiset.map c t) :
    Multiset.map g s = Multiset.map g t := by
  let q : X → Quotient (Setoid.ker c) := Quotient.mk _
  let c' : Quotient (Setoid.ker c) → α :=
    Quotient.lift c (fun x y hxy => hxy)
  let g' : Quotient (Setoid.ker c) → β :=
    Quotient.lift g (fun x y hxy => H x y hxy)
  have hc : c = c' ∘ q := rfl
  have hg : g = g' ∘ q := rfl
  have hc'inj : Function.Injective c' := by
    intro a b hab
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        apply Quotient.sound
        exact hab
  have h1 : Multiset.map c' (Multiset.map q s) =
      Multiset.map c' (Multiset.map q t) := by
    rw [Multiset.map_map, Multiset.map_map, ← hc]
    exact h
  have h2 : Multiset.map q s = Multiset.map q t :=
    Multiset.map_injective hc'inj h1
  calc Multiset.map g s = Multiset.map g' (Multiset.map q s) := by
        rw [Multiset.map_map, ← hg]
    _ = Multiset.map g' (Multiset.map q t) := by rw [h2]
    _ = Multiset.map g t := by rw [Multiset.map_map, ← hg]

/-- Coarsest equitable partition property (universal refinement): every equitable coloring `c` of
`G` that refines `initial` refines `wlColor G initial k` at every round `k`. -/
theorem wlColor_eq_of_isEquitableColoring {C : Type u} {α : Type*}
    (initial : V → C) (c : V → α)
    (heq : IsEquitableColoring G c)
    (hinit : ∀ x y : V, c x = c y → initial x = initial y) :
    ∀ (k : ℕ) (u v : V), c u = c v → wlColor G initial k u = wlColor G initial k v := by
  intro k
  induction k with
  | zero =>
    intro u v huv
    exact hinit u v huv
  | succ k ih =>
    intro u v huv
    have hnb := heq u v huv
    simp only [neighborFeatures] at hnb
    have hnbk := map_eq_of_map_eq_fiberwise c (wlColor G initial k)
      (fun x y hxy => ih x y hxy) _ _ hnb
    have hnbk' : neighborFeatures G (wlColor G initial k) u =
        neighborFeatures G (wlColor G initial k) v := hnbk
    change (wlColor G initial k u, neighborFeatures G (wlColor G initial k) u) =
      (wlColor G initial k v, neighborFeatures G (wlColor G initial k) v)
    rw [ih u v huv, hnbk']

/-- The eventual 1-WL equivalence relation `wlStableSetoid G initial` coincides with exact color
equality at any round `K ≥ Fintype.card V - 1`. -/
theorem wlStableSetoid_iff_of_le {C : Type u} (initial : V → C) {K : ℕ}
    (hK : Fintype.card V - 1 ≤ K) (u v : V) :
    (wlStableSetoid G initial).r u v ↔ wlColor G initial K u = wlColor G initial K v := by
  constructor
  · intro h
    exact h K
  · intro hKeq m
    have hM1 : Fintype.card V - 1 ≤ max m K :=
      le_trans hK (Nat.le_max_right m K)
    have hKK := (wlColor_eq_iff_at_card_sub_one G initial hK u v).mp hKeq
    have hM := (wlColor_eq_iff_at_card_sub_one G initial hM1 u v).mpr hKK
    exact wlColor_eq_of_le G G initial initial (Nat.le_max_left m K) hM

/-- Fundamental theorem of 1-WL color refinement: `wlStableSetoid G initial` is the unique coarsest
(`IsGreatest`) equitable equivalence relation on `V` refining `Setoid.ker initial`. -/
theorem wlStableSetoid_isGreatest {C : Type u} (initial : V → C) :
    IsGreatest
      {s : Setoid V | s ≤ Setoid.ker initial ∧ IsEquitableColoring G (Quotient.mk s)}
      (wlStableSetoid G initial) := by
  constructor
  · refine ⟨?_, ?_⟩
    · rw [Setoid.le_def]
      intro x y hxy
      exact hxy 0
    · intro u v huv
      have hruv : (wlStableSetoid G initial).r u v := Quotient.eq.mp huv
      have hK : wlColor G initial (Fintype.card V - 1) u =
          wlColor G initial (Fintype.card V - 1) v :=
        (wlStableSetoid_iff_of_le G initial le_rfl u v).mp hruv
      have heq := isEquitableColoring_wlColor_of_le G initial
        (le_rfl : Fintype.card V - 1 ≤ Fintype.card V - 1)
      have hnb := heq u v hK
      simp only [neighborFeatures] at hnb
      have hfib : ∀ x y : V, wlColor G initial (Fintype.card V - 1) x =
          wlColor G initial (Fintype.card V - 1) y →
          Quotient.mk (wlStableSetoid G initial) x =
            Quotient.mk (wlStableSetoid G initial) y := by
        intro x y hxy
        apply Quotient.sound
        exact (wlStableSetoid_iff_of_le G initial le_rfl x y).mpr hxy
      exact map_eq_of_map_eq_fiberwise _ _ hfib _ _ hnb
  · intro s hs
    obtain ⟨hsle, hseq⟩ := hs
    rw [Setoid.le_def]
    intro x y hxy
    change ∀ k : ℕ, wlColor G initial k x = wlColor G initial k y
    intro k
    have hinit : ∀ a b : V, Quotient.mk s a = Quotient.mk s b →
        initial a = initial b := by
      intro a b hab
      have hr : s.r a b := Quotient.eq.mp hab
      exact Setoid.le_def.mp hsle hr
    have hsound : Quotient.mk s x = Quotient.mk s y := Quotient.sound hxy
    exact wlColor_eq_of_isEquitableColoring G initial (Quotient.mk s) hseq
      hinit k x y hsound

private theorem exists_right_match {α : Type*} {cG : V → α} {cH : W → α}
    (hmulti : Finset.univ.val.map cG = Finset.univ.val.map cH) (v : V) :
    ∃ w : W, cH w = cG v := by
  have hmem : cG v ∈ Finset.univ.val.map cH := by
    rw [← hmulti, Multiset.mem_map]
    exact ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v), rfl⟩
  obtain ⟨w, -, hcw⟩ := Multiset.mem_map.mp hmem
  exact ⟨w, hcw⟩

private theorem exists_left_match {α : Type*} {cG : V → α} {cH : W → α}
    (hmulti : Finset.univ.val.map cG = Finset.univ.val.map cH) (w : W) :
    ∃ v : V, cG v = cH w := by
  have hmem : cH w ∈ Finset.univ.val.map cG := by
    rw [hmulti, Multiset.mem_map]
    exact ⟨w, Finset.mem_coe.mpr (Finset.mem_univ w), rfl⟩
  obtain ⟨v, -, hcv⟩ := Multiset.mem_map.mp hmem
  exact ⟨v, hcv⟩

/-- A common equitable coloring restricts to an equitable coloring on the left graph `G`. -/
theorem IsCommonEquitableColoring.isEquitableColoring_left {C : Type u}
    {initialG : V → C} {initialH : W → C} {α : Type*} {cG : V → α} {cH : W → α}
    (h : IsCommonEquitableColoring G H initialG initialH cG cH) :
    IsEquitableColoring G cG := by
  obtain ⟨hmulti, -, hnb⟩ := h
  intro u v huv
  obtain ⟨w, hcw⟩ := exists_right_match hmulti u
  have e1 := hnb u w hcw.symm
  have e2 := hnb v w (huv.symm.trans hcw.symm)
  rw [e1, e2]

/-- A common equitable coloring restricts to an equitable coloring on the right graph `H`. -/
theorem IsCommonEquitableColoring.isEquitableColoring_right {C : Type u}
    {initialG : V → C} {initialH : W → C} {α : Type*} {cG : V → α} {cH : W → α}
    (h : IsCommonEquitableColoring G H initialG initialH cG cH) :
    IsEquitableColoring H cH := by
  obtain ⟨hmulti, -, hnb⟩ := h
  intro u v huv
  obtain ⟨v', hcv⟩ := exists_left_match hmulti v
  have e1 := hnb v' u (hcv.trans huv.symm)
  have e2 := hnb v' v hcv
  rw [← e1, ← e2]

/-- A color-preserving graph isomorphism `φ : G ≃g H` preserves exact 1-WL colors at every round. -/
theorem wlColor_iso {C : Type u} (initialG : V → C) (initialH : W → C)
    (φ : G ≃g H) (hinit : ∀ v : V, initialH (φ v) = initialG v) :
    ∀ (k : ℕ) (v : V), wlColor H initialH k (φ v) = wlColor G initialG k v := by
  intro k
  induction k with
  | zero =>
    intro v
    exact hinit v
  | succ k ih =>
    intro v
    have hmap : H.neighborFinset (φ v) =
        (G.neighborFinset v).map φ.toEquiv.toEmbedding := by
      ext w'
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
      constructor
      · intro h
        refine ⟨φ.toEquiv.symm w', ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborFinset]
          have h2 : H.Adj (φ v) (φ (φ.toEquiv.symm w')) := by
            change H.Adj (φ.toEquiv v) (φ.toEquiv (φ.toEquiv.symm w'))
            rw [φ.toEquiv.apply_symm_apply]
            exact h
          exact φ.map_adj_iff.mp h2
        · exact φ.toEquiv.apply_symm_apply w'
      · rintro ⟨x, hx, hfx⟩
        rw [SimpleGraph.mem_neighborFinset] at hx
        rw [← hfx]
        exact φ.map_adj_iff.mpr hx
    change (wlColor H initialH k (φ v),
        neighborFeatures H (wlColor H initialH k) (φ v)) =
      (wlColor G initialG k v, neighborFeatures G (wlColor G initialG k) v)
    rw [ih v]
    congr 1
    simp only [neighborFeatures, hmap, Finset.map_val, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro x _
    exact ih x

/-- A color-preserving graph isomorphism preserves 1-WL color multisets at every round. -/
theorem wlColors_iso {C : Type u} (initialG : V → C) (initialH : W → C)
    (φ : G ≃g H) (hinit : ∀ v : V, initialH (φ v) = initialG v) (k : ℕ) :
    wlColors G initialG k = wlColors H initialH k := by
  have h1 := wlColor_iso G H initialG initialH φ hinit
  simp only [wlColors]
  have huniv : Finset.univ.map φ.toEquiv.toEmbedding =
      (Finset.univ : Finset W) :=
    Finset.map_univ_equiv φ.toEquiv
  conv_rhs => rw [← huniv, Finset.map_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x _
  exact (h1 _ x).symm

/-- Graph-isomorphism invariance of message-passing GNNs: any color-preserving graph isomorphism
produces equal graph embeddings for every GNN architecture, encoder, depth, and readout. -/
theorem graphEmbedding_iso {C : Type u} {F : ℕ → Type u} {O : Type*}
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    (initialG : V → C) (initialH : W → C)
    (φ : G ≃g H) (hinit : ∀ v : V, initialH (φ v) = initialG v)
    (depth : ℕ) (readout : Multiset (F depth) → O) :
    graphEmbedding G layers (φ0 ∘ initialG) depth readout =
      graphEmbedding H layers (φ0 ∘ initialH) depth readout := by
  apply graphEmbedding_eq_of_wlColors_eq G H layers φ0 initialG initialH depth readout
  exact wlColors_iso G H initialG initialH φ hinit depth

private theorem map_eq_of_map_eq_cross {X Y : Type*} {α β : Type*}
    {cG : X → α} {cH : Y → α} {gG : X → β} {gH : Y → β}
    {s : Multiset X} {t : Multiset Y}
    (hmulti : Multiset.map cG s = Multiset.map cH t)
    (hcross : ∀ x y, cG x = cH y → gG x = gH y)
    (hleft : ∀ x x', cG x = cG x' → gG x = gG x')
    (hright : ∀ y y', cH y = cH y' → gH y = gH y') :
    Multiset.map gG s = Multiset.map gH t := by
  have hci : (Sum.elim cG cH) ∘ Sum.inl = cG := rfl
  have hco : (Sum.elim cG cH) ∘ Sum.inr = cH := rfl
  have hgi : (Sum.elim gG gH) ∘ Sum.inl = gG := rfl
  have hgo : (Sum.elim gG gH) ∘ Sum.inr = gH := rfl
  have hST : Multiset.map (Sum.elim cG cH) (Multiset.map Sum.inl s) =
      Multiset.map (Sum.elim cG cH) (Multiset.map Sum.inr t) := by
    rw [Multiset.map_map, Multiset.map_map, hci, hco]
    exact hmulti
  have hfib : ∀ x y : X ⊕ Y, Sum.elim cG cH x = Sum.elim cG cH y →
      Sum.elim gG gH x = Sum.elim gG gH y := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hleft x y h
      | inr y => exact hcross x y h
    | inr x =>
      cases y with
      | inl y => exact (hcross y x h.symm).symm
      | inr y => exact hright x y h
  have hcon := map_eq_of_map_eq_fiberwise (Sum.elim cG cH) (Sum.elim gG gH)
    hfib _ _ hST
  rw [Multiset.map_map, Multiset.map_map, hgi, hgo] at hcon
  exact hcon

/-- Soundness of common equitable colorings: if `(G, initialG)` and `(H, initialH)` admit a common
equitable coloring, then they have equal 1-WL color multisets at every round. -/
theorem wlColors_eq_of_isCommonEquitableColoring {C : Type u} {α : Type*}
    (initialG : V → C) (initialH : W → C) (cG : V → α) (cH : W → α)
    (h : IsCommonEquitableColoring G H initialG initialH cG cH) (k : ℕ) :
    wlColors G initialG k = wlColors H initialH k := by
  have hGeq : IsEquitableColoring G cG :=
    IsCommonEquitableColoring.isEquitableColoring_left G H h
  have hHeq : IsEquitableColoring H cH :=
    IsCommonEquitableColoring.isEquitableColoring_right G H h
  obtain ⟨hmulti, hinit, hnb⟩ := h
  have hGinit : ∀ x y : V, cG x = cG y → initialG x = initialG y := by
    intro x y hxy
    obtain ⟨w, hcw⟩ := exists_right_match hmulti x
    have e1 := hinit x w hcw.symm
    have e2 := hinit y w (hxy.symm.trans hcw.symm)
    rw [e1, e2]
  have hHinit : ∀ x y : W, cH x = cH y → initialH x = initialH y := by
    intro x y hxy
    obtain ⟨v, hcv⟩ := exists_left_match hmulti x
    have e1 := hinit v x hcv
    have e2 := hinit v y (hcv.trans hxy)
    rw [← e1, ← e2]
  have hGfib : ∀ (j : ℕ) (x y : V), cG x = cG y →
      wlColor G initialG j x = wlColor G initialG j y :=
    fun j x y hxy =>
      wlColor_eq_of_isEquitableColoring G initialG cG hGeq hGinit j x y hxy
  have hHfib : ∀ (j : ℕ) (x y : W), cH x = cH y →
      wlColor H initialH j x = wlColor H initialH j y :=
    fun j x y hxy =>
      wlColor_eq_of_isEquitableColoring H initialH cH hHeq hHinit j x y hxy
  suffices hall : ∀ j : ℕ, (∀ v w, cG v = cH w →
      wlColor G initialG j v = wlColor H initialH j w) ∧
      wlColors G initialG j = wlColors H initialH j from (hall k).2
  intro j
  induction j with
  | zero =>
    constructor
    · intro v w hvw
      exact hinit v w hvw
    · simp only [wlColors]
      exact map_eq_of_map_eq_cross hmulti (fun x y hxy => hinit x y hxy)
        (fun x y hxy => hGinit x y hxy) (fun x y hxy => hHinit x y hxy)
  | succ j ih =>
    obtain ⟨ihcross, -⟩ := ih
    have hcrossS : ∀ v w, cG v = cH w →
        wlColor G initialG (j + 1) v = wlColor H initialH (j + 1) w := by
      intro v w hvw
      change (wlColor G initialG j v,
          neighborFeatures G (wlColor G initialG j) v) =
        (wlColor H initialH j w,
          neighborFeatures H (wlColor H initialH j) w)
      rw [ihcross v w hvw]
      congr 1
      have hnbvw := hnb v w hvw
      simp only [neighborFeatures] at hnbvw ⊢
      exact map_eq_of_map_eq_cross hnbvw ihcross (hGfib j) (hHfib j)
    constructor
    · exact hcrossS
    · simp only [wlColors]
      exact map_eq_of_map_eq_cross hmulti hcrossS (hGfib (j + 1))
        (hHfib (j + 1))

/-- Cross-graph common equitable coloring characterization of 1-WL: two finite colored graphs have
equal 1-WL color multisets at every round if and only if they admit a common equitable coloring. -/
theorem wlColors_forall_eq_iff_exists_isCommonEquitableColoring {C : Type u}
    (initialG : V → C) (initialH : W → C) :
    (∀ k : ℕ, wlColors G initialG k = wlColors H initialH k) ↔
      ∃ (α : Type u) (cG : V → α) (cH : W → α),
        IsCommonEquitableColoring G H initialG initialH cG cH := by
  constructor
  · intro hall
    classical
    let adj : (V ⊕ W) → (V ⊕ W) → Prop := fun x y =>
      match x, y with
      | Sum.inl v, Sum.inl v' => G.Adj v v'
      | Sum.inr w, Sum.inr w' => H.Adj w w'
      | _, _ => False
    have hsymm : Std.Symm adj := ⟨by
      intro a b h
      cases a with
      | inl v =>
        cases b with
        | inl v' => exact G.symm.symm v v' h
        | inr w => exact False.elim h
      | inr w =>
        cases b with
        | inl v => exact False.elim h
        | inr w' => exact H.symm.symm w w' h⟩
    have hloopless : Std.Irrefl adj := ⟨by
      intro a
      cases a with
      | inl v => exact G.loopless.irrefl v
      | inr w => exact H.loopless.irrefl w⟩
    let U : SimpleGraph (V ⊕ W) :=
      { Adj := adj, symm := hsymm, loopless := hloopless }
    let initU : V ⊕ W → C := Sum.elim initialG initialH
    have hleft : ∀ v : V, U.neighborFinset (Sum.inl v) =
        (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro v
      ext x
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
      cases x with
      | inl v' =>
        constructor
        · intro h
          refine ⟨v', ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact h
        · rintro ⟨a, ha, hcon⟩
          have hcon' : Sum.inl a = Sum.inl v' := hcon
          have hav : a = v' := Sum.inl_injective hcon'
          rw [SimpleGraph.mem_neighborFinset] at ha
          rw [← hav]
          exact ha
      | inr w' =>
        constructor
        · intro h
          have hF : False := h
          exact hF.elim
        · rintro ⟨a, _, hcon⟩
          have hcon' : Sum.inl a = Sum.inr w' := hcon
          simp at hcon'
    have hright : ∀ w : W, U.neighborFinset (Sum.inr w) =
        (H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro w
      ext x
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
      cases x with
      | inl v' =>
        constructor
        · intro h
          have hF : False := h
          exact hF.elim
        · rintro ⟨a, _, hcon⟩
          have hcon' : Sum.inr a = Sum.inl v' := hcon
          simp at hcon'
      | inr w' =>
        constructor
        · intro h
          refine ⟨w', ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact h
        · rintro ⟨a, ha, hcon⟩
          have hcon' : Sum.inr a = Sum.inr w' := hcon
          have haw : a = w' := Sum.inr_injective hcon'
          rw [SimpleGraph.mem_neighborFinset] at ha
          rw [← haw]
          exact ha
    have hresG : ∀ (j : ℕ) (v : V),
        wlColor U initU j (Sum.inl v) = wlColor G initialG j v := by
      intro j
      induction j with
      | zero => intro v; rfl
      | succ j ih =>
        intro v
        change (wlColor U initU j (Sum.inl v),
            neighborFeatures U (wlColor U initU j) (Sum.inl v)) =
          (wlColor G initialG j v,
            neighborFeatures G (wlColor G initialG j) v)
        rw [ih v]
        congr 1
        simp only [neighborFeatures, hleft, Finset.map_val,
          Multiset.map_map]
        apply Multiset.map_congr rfl
        intro x _
        exact ih x
    have hresH : ∀ (j : ℕ) (w : W),
        wlColor U initU j (Sum.inr w) = wlColor H initialH j w := by
      intro j
      induction j with
      | zero => intro w; rfl
      | succ j ih =>
        intro w
        change (wlColor U initU j (Sum.inr w),
            neighborFeatures U (wlColor U initU j) (Sum.inr w)) =
          (wlColor H initialH j w,
            neighborFeatures H (wlColor H initialH j) w)
        rw [ih w]
        congr 1
        simp only [neighborFeatures, hright, Finset.map_val,
          Multiset.map_map]
        apply Multiset.map_congr rfl
        intro x _
        exact ih x
    refine ⟨WLColor C (Fintype.card (V ⊕ W) - 1),
      fun v => wlColor U initU (Fintype.card (V ⊕ W) - 1) (Sum.inl v),
      fun w => wlColor U initU (Fintype.card (V ⊕ W) - 1) (Sum.inr w),
      ?_, ?_, ?_⟩
    · have eG : Finset.univ.val.map
          (fun v => wlColor U initU (Fintype.card (V ⊕ W) - 1) (Sum.inl v)) =
          wlColors G initialG (Fintype.card (V ⊕ W) - 1) := by
        simp only [wlColors]
        apply Multiset.map_congr rfl
        intro x _
        exact hresG _ x
      have eH : Finset.univ.val.map
          (fun w => wlColor U initU (Fintype.card (V ⊕ W) - 1) (Sum.inr w)) =
          wlColors H initialH (Fintype.card (V ⊕ W) - 1) := by
        simp only [wlColors]
        apply Multiset.map_congr rfl
        intro x _
        exact hresH _ x
      rw [eG, eH]
      exact hall _
    · intro v w hvw
      have hvw' : wlColor U initU (Fintype.card (V ⊕ W) - 1) (Sum.inl v) =
          wlColor U initU (Fintype.card (V ⊕ W) - 1) (Sum.inr w) := hvw
      have h0 := wlColor_eq_of_le U U initU initU (Nat.zero_le _)
        (v := Sum.inl v) (w := Sum.inr w) hvw'
      exact h0
    · intro v w hvw
      have hvw' : wlColor U initU (Fintype.card (V ⊕ W) - 1) (Sum.inl v) =
          wlColor U initU (Fintype.card (V ⊕ W) - 1) (Sum.inr w) := hvw
      have heqU := isEquitableColoring_wlColor_of_le U initU
        (le_rfl : Fintype.card (V ⊕ W) - 1 ≤ Fintype.card (V ⊕ W) - 1)
      have hunb := heqU _ _ hvw'
      simp only [neighborFeatures, hleft, hright, Finset.map_val,
        Multiset.map_map] at hunb ⊢
      exact hunb
  · rintro ⟨α, cG, cH, h⟩ k
    exact wlColors_eq_of_isCommonEquitableColoring G H initialG initialH cG cH
      h k

/-- Finite-round common equitable coloring characterization: for any round
`K ≥ min (Fintype.card V) (Fintype.card W) - 1`, two finite colored graphs have equal 1-WL color
multisets at round `K` if and only if they admit a common equitable coloring. -/
theorem wlColors_eq_of_le_iff_exists_isCommonEquitableColoring {C : Type u}
    (initialG : V → C) (initialH : W → C) {K : ℕ}
    (hK : min (Fintype.card V) (Fintype.card W) - 1 ≤ K) :
    wlColors G initialG K = wlColors H initialH K ↔
      ∃ (α : Type u) (cG : V → α) (cH : W → α),
        IsCommonEquitableColoring G H initialG initialH cG cH := by
  constructor
  · intro heq
    have hmin := wlColors_eq_of_le G H initialG initialH hK heq
    have hall : ∀ k : ℕ, wlColors G initialG k = wlColors H initialH k :=
      fun k => wlColors_eq_of_eq_at_min_card_sub_one G H initialG initialH
        hmin k
    exact (wlColors_forall_eq_iff_exists_isCommonEquitableColoring G H
      initialG initialH).mp hall
  · intro hex
    exact (wlColors_forall_eq_iff_exists_isCommonEquitableColoring G H
      initialG initialH).mpr hex K

/-- GNN invariance under common equitable colorings: any two finite colored graphs admitting a
common equitable coloring receive identical embeddings from every message-passing GNN at every
depth. -/
theorem graphEmbedding_eq_of_isCommonEquitableColoring {C : Type u} {F : ℕ → Type u}
    {O : Type*} {α : Type*}
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    (initialG : V → C) (initialH : W → C) (cG : V → α) (cH : W → α)
    (h : IsCommonEquitableColoring G H initialG initialH cG cH)
    (depth : ℕ) (readout : Multiset (F depth) → O) :
    graphEmbedding G layers (φ0 ∘ initialG) depth readout =
      graphEmbedding H layers (φ0 ∘ initialH) depth readout := by
  apply graphEmbedding_eq_of_wlColors_eq G H layers φ0 initialG initialH depth readout
  exact wlColors_eq_of_isCommonEquitableColoring G H initialG initialH cG cH h depth

end CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
