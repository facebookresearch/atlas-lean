/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The crossing ladder for the ordered framed breakpoint distance

Rows are Hamiltonian paths through `L + 1` layers of two nodes. A row `r` of `L` bits crosses or
keeps the two strands at each of the `L` transitions; two closing edges depend on the parity of
the number of crossings. Every transition contributes its two edges, and any center path can
meet at most one of the straight pair or the crossed pair of a transition.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Ladder

/-- Consecutive ordered pairs of a list. -/
def edges (l : List ℕ) : List (ℕ × ℕ) := l.zip l.tail

lemma breakpoints_eq (x y : List ℕ) :
    breakpoints x y = ((edges (frame x)).filter fun e => !(edges (frame y)).contains e).length :=
  rfl

lemma edges_append_singleton (a : List ℕ) (x : ℕ) (ha : a ≠ []) :
    edges (a ++ [x]) = edges a ++ [(a.getLast ha, x)] := by
  induction a with
  | nil => exact absurd rfl ha
  | cons y a ih =>
    cases a with
    | nil => simp [edges]
    | cons z a =>
      have := ih (by simp)
      simp only [edges, List.cons_append, List.tail_cons, List.zip_cons_cons] at this ⊢
      rw [this]
      simp

lemma edges_append (a b : List ℕ) (ha : a ≠ []) (hb : b ≠ []) :
    edges (a ++ b) = edges a ++ (a.getLast ha, b.head hb) :: edges b := by
  induction a with
  | nil => exact absurd rfl ha
  | cons x a ih =>
    cases a with
    | nil =>
      cases b with
      | nil => exact absurd rfl hb
      | cons y b => simp [edges]
    | cons y a =>
      have := ih (by simp)
      simp only [edges, List.cons_append, List.tail_cons, List.zip_cons_cons] at this ⊢
      rw [this]
      simp

lemma edges_cons (x : ℕ) (l : List ℕ) (hl : l ≠ []) :
    edges (x :: l) = (x, l.head hl) :: edges l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y l => simp [edges]

lemma edges_map_range (f : ℕ → ℕ) (m : ℕ) :
    edges ((List.range (m + 1)).map f) = (List.range m).map fun i => (f i, f (i + 1)) := by
  induction m with
  | zero => simp [edges]
  | succ m ih =>
    have e : (List.range (m + 1 + 1)).map f = (List.range (m + 1)).map f ++ [f (m + 1)] := by
      rw [List.range_succ (n := m + 1), List.map_append]; rfl
    rw [e, edges_append_singleton _ _ (by simp), ih]
    have hl : ∀ h, (List.map f (List.range (m + 1))).getLast h = f m := by
      intro h; simp [List.range_succ]
    simp only [hl]
    rw [List.range_succ (n := m)]
    simp

/-- The node of layer `i` on the strand `c`. -/
def node (i : ℕ) (c : Bool) : ℕ := if c then 2 * i + 2 else 2 * i + 1

/-- The strand of the first path after `i` transitions: the parity of the crossings so far. -/
def side (r : List Bool) (i : ℕ) : Bool := (r.take i).foldl xor false

/-- A strand of the ladder row of `r`, starting on the strand `f`. -/
def chain (r : List Bool) (f : Bool) : List ℕ :=
  (List.range (r.length + 1)).map fun i => node i (xor f (side r i))

/-- The permutation word of the ladder row of the bits `r`. -/
def ladderWord (r : List Bool) : List ℕ := chain r false ++ chain r true

/-- The edges of one strand. -/
def layerEdges (r : List Bool) (f : Bool) : List (ℕ × ℕ) :=
  (List.range r.length).map fun i =>
    (node i (xor f (side r i)), node (i + 1) (xor f (side r (i + 1))))

lemma edges_chain (r : List Bool) (f : Bool) : edges (chain r f) = layerEdges r f :=
  edges_map_range _ _

lemma length_chain (r : List Bool) (f : Bool) : (chain r f).length = r.length + 1 := by
  simp [chain]

lemma length_ladderWord (r : List Bool) : (ladderWord r).length = 2 * (r.length + 1) := by
  simp [ladderWord, length_chain]; ring

lemma side_zero (r : List Bool) : side r 0 = false := by simp [side]

lemma chain_ne_nil (r : List Bool) (f : Bool) : chain r f ≠ [] := by
  intro h; have := length_chain r f; rw [h] at this; simp at this

lemma chain_head (r : List Bool) (f : Bool) (h : chain r f ≠ []) :
    (chain r f).head h = node 0 f := by
  simp [chain, side_zero, List.range_succ_eq_map]

lemma chain_getLast (r : List Bool) (f : Bool) (h : chain r f ≠ []) :
    (chain r f).getLast h = node r.length (xor f (side r r.length)) := by
  simp [chain, List.range_succ]

/-- The edges of the frame of a ladder row. -/
lemma edges_frame_ladderWord (r : List Bool) :
    edges (frame (ladderWord r)) =
      (0, 1) :: (layerEdges r false ++
        (node r.length (side r r.length), 2) :: (layerEdges r true ++
          [(node r.length (!side r r.length), 2 * r.length + 3)])) := by
  have hne1 := chain_ne_nil r false
  have hne2 := chain_ne_nil r true
  have hlen : (ladderWord r).length + 1 = 2 * r.length + 3 := by
    rw [length_ladderWord]; ring
  have hfr : frame (ladderWord r) = 0 :: ((chain r false ++ chain r true)
      ++ [2 * r.length + 3]) := by
    rw [frame, hlen]; rfl
  have hne : (chain r false ++ chain r true) ≠ [] := by simp [hne1]
  rw [hfr, edges_cons _ _ (by simp [hne1]), edges_append_singleton _ _ hne,
    edges_append _ _ hne1 hne2, edges_chain, edges_chain]
  have hhead : ((chain r false ++ chain r true) ++ [2 * r.length + 3]).head (by simp [hne1])
      = 1 := by
    rw [List.head_append_of_ne_nil hne, List.head_append_of_ne_nil hne1, chain_head]
    simp [node]
  have hlast1 : (chain r false).getLast hne1 = node r.length (side r r.length) := by
    rw [chain_getLast]; simp
  have hhead2 : (chain r true).head hne2 = 2 := by
    rw [chain_head]; simp [node]
  have hlast2 : (chain r false ++ chain r true).getLast hne = node r.length (!side r r.length) := by
    have h2 : (chain r false ++ chain r true).getLast hne = (chain r true).getLast hne2 :=
      List.getLast_append_of_ne_nil hne hne2
    rw [h2, chain_getLast]; simp
  rw [hhead, hlast1, hhead2, hlast2]
  simp


lemma side_succ (r : List Bool) (i : ℕ) (hi : i < r.length) :
    side r (i + 1) = xor (side r i) (r.getD i false) := by
  simp only [side]
  rw [List.take_add_one, List.foldl_append]
  simp [hi]

/-- Straight edges of the transition `i`. -/
def eA (i : ℕ) : ℕ × ℕ := (node i false, node (i + 1) false)
/-- Straight edges of the transition `i`. -/
def eB (i : ℕ) : ℕ × ℕ := (node i true, node (i + 1) true)
/-- Crossed edges of the transition `i`. -/
def eC (i : ℕ) : ℕ × ℕ := (node i false, node (i + 1) true)
/-- Crossed edges of the transition `i`. -/
def eD (i : ℕ) : ℕ × ℕ := (node i true, node (i + 1) false)

/-- The edge of the strand started on `f` at transition `i`. -/
def gE (r : List Bool) (f : Bool) (i : ℕ) : ℕ × ℕ :=
  (node i (xor f (side r i)), node (i + 1) (xor f (side r (i + 1))))

lemma layerEdges_eq (r : List Bool) (f : Bool) : layerEdges r f
    = (List.range r.length).map (gE r f) :=
  rfl

/-- The two strands together use the straight pair if the transition does not cross, and the
crossed pair otherwise. -/
lemma gE_pair (r : List Bool) (i : ℕ) (hi : i < r.length) :
    (r.getD i false = false →
      (gE r false i = eA i ∧ gE r true i = eB i) ∨ (gE r false i = eB i ∧ gE r true i = eA i)) ∧
    (r.getD i false = true →
      (gE r false i = eC i ∧ gE r true i = eD i) ∨ (gE r false i = eD i ∧ gE r true i = eC i)) := by
  have h := side_succ r i hi
  unfold gE eA eB eC eD
  rw [h]
  cases hs : side r i <;> cases hr : r.getD i false <;> simp

lemma node_eq_iff (i j : ℕ) (c d : Bool) : node i c = node j d ↔ i = j ∧ c = d := by
  unfold node
  cases c <;> cases d <;> simp <;> omega

lemma mem_chain (r : List Bool) (f : Bool) (a : ℕ) :
    a ∈ chain r f ↔ ∃ i, i < r.length + 1 ∧ a = node i (xor f (side r i)) := by
  simp only [chain, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

lemma nodup_chain (r : List Bool) (f : Bool) : (chain r f).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro i j h
  exact ((node_eq_iff _ _ _ _).mp h).1

lemma nodup_ladderWord (r : List Bool) : (ladderWord r).Nodup := by
  rw [ladderWord, List.nodup_append]
  refine ⟨nodup_chain r false, nodup_chain r true, ?_⟩
  intro a ha b hb hab
  subst hab
  obtain ⟨i, _, hi⟩ := (mem_chain _ _ _).mp ha
  obtain ⟨j, _, hj⟩ := (mem_chain _ _ _).mp hb
  rw [hi, node_eq_iff] at hj
  obtain ⟨rfl, hc⟩ := hj
  cases side r i <;> simp at hc

lemma mem_ladderWord (r : List Bool) (a : ℕ) :
    a ∈ ladderWord r ↔ 1 ≤ a ∧ a ≤ 2 * (r.length + 1) := by
  rw [ladderWord, List.mem_append, mem_chain, mem_chain]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> unfold node <;> split_ifs <;> omega
  · rintro ⟨h1, h2⟩
    have hi : (a - 1) / 2 < r.length + 1 := by omega
    by_cases hc : (a % 2 = 1) = (side r ((a - 1) / 2) = false)
    · left
      refine ⟨(a - 1) / 2, hi, ?_⟩
      unfold node
      cases hs : side r ((a - 1) / 2) <;> simp [hs] at hc ⊢ <;> omega
    · right
      refine ⟨(a - 1) / 2, hi, ?_⟩
      unfold node
      cases hs : side r ((a - 1) / 2) <;> simp [hs] at hc ⊢ <;> omega

lemma ladderWord_perm (r : List Bool) :
    (ladderWord r).Perm (List.range' 1 (2 * (r.length + 1))) := by
  rw [List.perm_ext_iff_of_nodup (nodup_ladderWord r) List.nodup_range']
  intro a
  rw [mem_ladderWord, List.mem_range'_1]
  omega

lemma fst_mem_of_mem_edges {l : List ℕ} {a b : ℕ} (h : (a, b) ∈ edges l) : a ∈ l := by
  exact (List.of_mem_zip h).1

lemma snd_mem_of_mem_edges {l : List ℕ} {a b : ℕ} (h : (a, b) ∈ edges l) : b ∈ l.tail := by
  exact (List.of_mem_zip h).2

lemma edges_out_functional {l : List ℕ} (hl : l.Nodup) {a b b' : ℕ} (h1 : (a, b) ∈ edges l)
    (h2 : (a, b') ∈ edges l) : b = b' := by
  induction l with
  | nil => simp [edges] at h1
  | cons x t ih =>
    cases t with
    | nil => simp [edges] at h1
    | cons y t =>
      have hnd := List.nodup_cons.mp hl
      simp only [edges, List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h1 h2
      change (a = x ∧ b = y) ∨ (a, b) ∈ edges (y :: t) at h1
      change (a = x ∧ b' = y) ∨ (a, b') ∈ edges (y :: t) at h2
      rcases h1 with ⟨rfl, rfl⟩ | h1 <;> rcases h2 with ⟨h2a, rfl⟩ | h2
      · rfl
      · exact absurd (fst_mem_of_mem_edges h2) hnd.1
      · exact absurd (fst_mem_of_mem_edges h1) (by rw [h2a]; exact hnd.1)
      · exact ih hnd.2 h1 h2

lemma edges_in_functional {l : List ℕ} (hl : l.Nodup) {a a' b : ℕ} (h1 : (a, b) ∈ edges l)
    (h2 : (a', b) ∈ edges l) : a = a' := by
  induction l with
  | nil => simp [edges] at h1
  | cons x t ih =>
    cases t with
    | nil => simp [edges] at h1
    | cons y t =>
      have hnd := List.nodup_cons.mp hl
      simp only [edges, List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h1 h2
      change (a = x ∧ b = y) ∨ (a, b) ∈ edges (y :: t) at h1
      change (a' = x ∧ b = y) ∨ (a', b) ∈ edges (y :: t) at h2
      rcases h1 with ⟨h1a, h1b⟩ | h1 <;> rcases h2 with ⟨h2a, h2b⟩ | h2
      · exact h1a.trans h2a.symm
      · have := snd_mem_of_mem_edges h2
        simp only [List.tail_cons] at this
        rw [h1b] at this
        exact absurd this (List.nodup_cons.mp hnd.2).1
      · have := snd_mem_of_mem_edges h1
        simp only [List.tail_cons] at this
        rw [h2b] at this
        exact absurd this (List.nodup_cons.mp hnd.2).1
      · exact ih hnd.2 h1 h2

lemma len_filter_not_contains {α : Type*} [DecidableEq α] {a : List α} (ha : a.Nodup) (b : List α) :
    (a.filter fun e => !b.contains e).length = (a.toFinset \ b.toFinset).card := by
  rw [← List.toFinset_card_of_nodup (ha.filter _)]
  congr 1
  ext e
  simp

lemma len_filter_symm {α : Type*} [DecidableEq α] {a b : List α} (ha : a.Nodup) (hb : b.Nodup)
    (hlen : a.length = b.length) :
    (a.filter fun e => !b.contains e).length = (b.filter fun e => !a.contains e).length := by
  rw [len_filter_not_contains ha, len_filter_not_contains hb]
  have h1 := Finset.card_sdiff_add_card_inter a.toFinset b.toFinset
  have h2 := Finset.card_sdiff_add_card_inter b.toFinset a.toFinset
  rw [List.toFinset_card_of_nodup ha] at h1
  rw [List.toFinset_card_of_nodup hb] at h2
  rw [Finset.inter_comm] at h2
  omega

/-- The number of transitions in which the bit lists `s` and `r` differ. -/
def hamL (s r : List Bool) : ℕ :=
  ((List.range r.length).filter fun i => decide (s.getD i false ≠ r.getD i false)).length

lemma gE_mem_of_eq (s r : List Bool) (i : ℕ) (hs : i < s.length) (hr : i < r.length)
    (heq : s.getD i false = r.getD i false) (f : Bool) :
    gE s f i = gE r false i ∨ gE s f i = gE r true i := by
  have h1 := gE_pair s i hs
  have h2 := gE_pair r i hr
  cases hb : r.getD i false
  · have a1 := h1.1 (by rw [heq, hb])
    have a2 := h2.1 hb
    cases f <;> rcases a1 with ⟨a1, a1'⟩ | ⟨a1, a1'⟩ <;> rcases a2 with ⟨a2, a2'⟩ | ⟨a2, a2'⟩ <;>
      simp [a1, a1', a2, a2']
  · have a1 := h1.2 (by rw [heq, hb])
    have a2 := h2.2 hb
    cases f <;> rcases a1 with ⟨a1, a1'⟩ | ⟨a1, a1'⟩ <;> rcases a2 with ⟨a2, a2'⟩ | ⟨a2, a2'⟩ <;>
      simp [a1, a1', a2, a2']

lemma len_filter_ladder (q : ℕ × ℕ → Bool) (LS LS' : List (ℕ × ℕ)) (c0 c1 c2 : ℕ × ℕ) :
    ((c0 :: (LS ++ c1 :: (LS' ++ [c2]))).filter q).length =
      (if q c0 then 1 else 0) + (LS.filter q).length + (if q c1 then 1 else 0) +
        (LS'.filter q).length + (if q c2 then 1 else 0) := by
  simp only [List.filter_cons, List.filter_append, List.filter_nil]
  split_ifs <;> simp <;> omega

lemma mem_rowEdges_layer (r : List Bool) (i : ℕ) (hi : i < r.length) (f : Bool) :
    gE r f i ∈ edges (frame (ladderWord r)) := by
  rw [edges_frame_ladderWord]
  have hm : gE r f i ∈ (List.range r.length).map (gE r f) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  cases f
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ hm)))

lemma mem_rowEdges_zero (r : List Bool) : ((0, 1) : ℕ × ℕ) ∈ edges (frame (ladderWord r)) := by
  rw [edges_frame_ladderWord]; exact List.mem_cons_self

lemma mem_rowEdges_close1 (r : List Bool) :
    (node r.length (side r r.length), 2) ∈ edges (frame (ladderWord r)) := by
  rw [edges_frame_ladderWord]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)

lemma mem_rowEdges_close2 (r : List Bool) :
    (node r.length (!side r r.length), 2 * r.length + 3) ∈ edges (frame (ladderWord r)) := by
  rw [edges_frame_ladderWord]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_singleton_self _))))

lemma length_filter_le_of_imp {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    simp only [List.filter_cons]
    by_cases hp : p a = true
    · have hq := ha hp
      simp [hp, hq, ih']
    · by_cases hq : q a = true
      · simp [hp, hq]; omega
      · simp [hp, hq, ih']

lemma len_filter_layer_le (s r : List Bool) (hs : s.length = r.length) (f : Bool) :
    ((layerEdges s f).filter fun e => !(edges (frame (ladderWord r))).contains e).length
      ≤ hamL s r := by
  unfold layerEdges hamL
  rw [← hs]
  rw [List.filter_map, List.length_map]
  refine length_filter_le_of_imp (fun i hi hq => ?_)
  have his : i < s.length := List.mem_range.mp hi
  have hi' : i < r.length := hs ▸ his
  by_contra hne
  have heq : s.getD i false = r.getD i false := by simpa using hne
  have hmem := gE_mem_of_eq s r i his hi' heq f
  have hin : gE s f i ∈ edges (frame (ladderWord r)) := by
    rcases hmem with h | h <;> rw [h] <;> exact mem_rowEdges_layer r i hi' _
  have hq' : (!(edges (frame (ladderWord r))).contains (gE s f i)) = true := hq
  simp [hin] at hq'

lemma not_contains_of_mem {l : List (ℕ × ℕ)} {c : ℕ × ℕ} (h : c ∈ l) : (!l.contains c) = false := by
  simp [h]

/-- Upper bound for the breakpoint distance between two ladder rows. -/
theorem breakpoints_ladder_le (s r : List Bool) (hs : s.length = r.length) :
    breakpoints (ladderWord s) (ladderWord r) ≤
      2 * hamL s r + (if side s r.length = side r r.length then 0 else 2) := by
  rw [breakpoints_eq, edges_frame_ladderWord s, len_filter_ladder]
  rw [not_contains_of_mem (mem_rowEdges_zero r)]
  have b1 := len_filter_layer_le s r hs false
  have b2 := len_filter_layer_le s r hs true
  have hs' := hs
  have i1 : ∀ b : Bool, (if b = true then 1 else 0) ≤ 1 := by
    intro b; split_ifs <;> omega
  by_cases hside : side s r.length = side r r.length
  · have e1 : (node s.length (side s s.length), 2) ∈ edges (frame (ladderWord r)) := by
      rw [hs', hside]; exact mem_rowEdges_close1 r
    have e2 : (node s.length (!side s s.length), 2 * s.length + 3) ∈
        edges (frame (ladderWord r)) := by
      rw [hs', hside]; exact mem_rowEdges_close2 r
    rw [not_contains_of_mem e1, not_contains_of_mem e2]
    simp only [hside, ↓reduceIte, Bool.false_eq_true]
    omega
  · simp only [hside, ↓reduceIte, Bool.false_eq_true]
    have k1 := i1 (!(edges (frame (ladderWord r))).contains (node s.length (side s s.length), 2))
    have k2 := i1 (!(edges (frame (ladderWord r))).contains
      (node s.length (!side s s.length), 2 * s.length + 3))
    omega

/-- The number of differing transitions among the first `k`. -/
def cntK (s r : List Bool) (k : ℕ) : ℕ :=
  ((List.range k).filter fun i => decide (s.getD i false ≠ r.getD i false)).length

lemma cntK_succ (s r : List Bool) (k : ℕ) :
    cntK s r (k + 1) = cntK s r k + if s.getD k false ≠ r.getD k false then 1 else 0 := by
  simp only [cntK, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split_ifs <;> simp_all

lemma side_eq_iff_even (s r : List Bool) (hs : s.length = r.length) :
    ∀ k, k ≤ r.length → (side s k = side r k ↔ Even (cntK s r k)) := by
  intro k
  induction k with
  | zero => intro _; simp [side, cntK]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [cntK_succ, side_succ s k (by omega), side_succ r k (by omega)]
    cases hA : side s k <;> cases hB : side r k <;> cases hx : s.getD k false <;>
      cases hy : r.getD k false <;> simp [hA, hB, Nat.even_add_one] at ih' ⊢ <;> tauto

lemma nodup_edges {l : List ℕ} (hl : l.Nodup) : (edges l).Nodup := by
  induction l with
  | nil => simp [edges]
  | cons x t ih =>
    cases t with
    | nil => simp [edges]
    | cons y t =>
      have hnd := List.nodup_cons.mp hl
      change ((x, y) :: edges (y :: t)).Nodup
      rw [List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      exact hnd.1 (fst_mem_of_mem_edges hmem)

lemma length_edges (l : List ℕ) : (edges l).length = l.length - 1 := by
  simp [edges, List.length_zip]

/-- Not both a straight edge and a crossed edge of a transition can lie on a path. -/
lemma layer_forbid {E : List (ℕ × ℕ)}
    (hout : ∀ a b b', (a, b) ∈ E → (a, b') ∈ E → b = b')
    (hin : ∀ a a' b, (a, b) ∈ E → (a', b) ∈ E → a = a') (i : ℕ)
    (h : eC i ∈ E ∨ eD i ∈ E) : eA i ∉ E ∧ eB i ∉ E := by
  unfold eA eB eC eD at *
  have n1 : node (i + 1) false ≠ node (i + 1) true := by simp [node_eq_iff]
  have n2 : node i false ≠ node i true := by simp [node_eq_iff]
  rcases h with h | h
  · refine ⟨fun hA => n1 (hout _ _ _ hA h), fun hB => n2 (hin _ _ _ h hB)⟩
  · refine ⟨fun hA => n2 (hin _ _ _ hA h), fun hB => n1.symm (hout _ _ _ hB h)⟩

lemma frame_nodup {x : List ℕ} {N : ℕ} (h : x.Perm (List.range' 1 N)) :
    (frame x).Nodup ∧ x.length = N := by
  have hlen : x.length = N := by simpa using h.length_eq
  have hnd : x.Nodup := h.nodup_iff.mpr List.nodup_range'
  have hmem : ∀ a ∈ x, 1 ≤ a ∧ a ≤ N := by
    intro a ha
    have := (h.mem_iff.mp ha)
    rw [List.mem_range'_1] at this
    omega
  refine ⟨?_, hlen⟩
  unfold frame
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, hnd, List.nodup_singleton _, ?_⟩
  · intro h0
    rcases List.mem_append.mp h0 with h0 | h0
    · have := hmem 0 h0; omega
    · simp at h0
  · intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb
    have := hmem _ ha
    omega

lemma t_pointwise {x : List ℕ} (hx : (frame x).Nodup) (L : ℕ) (r : List Bool) (i : ℕ)
    (hi : i < r.length) (f : Bool)
    (hd : decide ((List.map (fun k => decide (eC k ∈ edges (frame x) ∨ eD k ∈ edges (frame x)))
      (List.range L)).getD i false ≠ r.getD i false) = true) (hiL : i < L) :
    (!(edges (frame x)).contains (gE r f i)) = true := by
  have hout := fun a b b' => @edges_out_functional (frame x) hx a b b'
  have hin := fun a a' b => @edges_in_functional (frame x) hx a a' b
  have ht : (List.map (fun k => decide (eC k ∈ edges (frame x) ∨ eD k ∈ edges (frame x)))
      (List.range L)).getD i false = decide (eC i ∈ edges (frame x) ∨ eD i ∈ edges (frame x)) := by
    simp [List.getD_eq_getElem?_getD, hiL]
  rw [ht] at hd
  have hg := gE_pair r i hi
  cases hr : r.getD i false
  · -- r_i = false, so t_i = true
    have hct : eC i ∈ edges (frame x) ∨ eD i ∈ edges (frame x) := by
      by_contra hc
      rw [hr] at hd
      simp [hc] at hd
    obtain ⟨hA, hB⟩ := layer_forbid hout hin i hct
    have h1 := hg.1 hr
    cases f <;> rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> simp [h1, h1', hA, hB]
  · have hct : ¬ (eC i ∈ edges (frame x) ∨ eD i ∈ edges (frame x)) := by
      intro hc
      rw [hr] at hd
      simp [hc] at hd
    have hC : eC i ∉ edges (frame x) := fun h => hct (Or.inl h)
    have hD : eD i ∉ edges (frame x) := fun h => hct (Or.inr h)
    have h1 := hg.2 hr
    cases f <;> rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> simp [h1, h1', hC, hD]

/-- The ladder vertex read off from a center word: a transition is crossed exactly when the
center path uses one of its two crossed edges. -/
def tOf (x : List ℕ) (L : ℕ) : List Bool :=
  (List.range L).map fun k => decide (eC k ∈ edges (frame x) ∨ eD k ∈ edges (frame x))

lemma length_tOf (x : List ℕ) (L : ℕ) : (tOf x L).length = L := by simp [tOf]

/-- **Lower bound.** Every center word is at least as far from the ladder row `r` as the ladder
vertex `tOf x L` is in Hamming distance, doubled. -/
theorem breakpoints_ladder_ge (x : List ℕ) (L : ℕ) (hx : x.Perm (List.range' 1 (2 * (L + 1))))
    (r : List Bool) (hr : r.length = L) :
    2 * hamL (tOf x L) r ≤ breakpoints x (ladderWord r) := by
  obtain ⟨hn1, hl1⟩ := frame_nodup hx
  have hperm2 := ladderWord_perm r
  rw [hr] at hperm2
  obtain ⟨hn2, hl2⟩ := frame_nodup hperm2
  have hlen : (edges (frame x)).length = (edges (frame (ladderWord r))).length := by
    rw [length_edges, length_edges]
    simp [frame, hl1, hl2]
  rw [breakpoints_eq, len_filter_symm (nodup_edges hn1) (nodup_edges hn2) hlen,
    edges_frame_ladderWord r, len_filter_ladder]
  have key : ∀ f : Bool, hamL (tOf x L) r ≤
      ((layerEdges r f).filter fun e => !(edges (frame x)).contains e).length := by
    intro f
    unfold layerEdges hamL
    rw [List.filter_map, List.length_map]
    refine length_filter_le_of_imp (fun i hi hd => ?_)
    have hi' : i < r.length := List.mem_range.mp hi
    exact t_pointwise hn1 L r i hi' f (by simpa [tOf] using hd) (by omega)
  have k1 := key false
  have k2 := key true
  omega

lemma breakpoints_ladder_le_of_ham (s r : List Bool) (hs : s.length = r.length) (B : ℕ)
    (hB : Even B) (h : hamL s r ≤ B) :
    breakpoints (ladderWord s) (ladderWord r) ≤ 2 * B := by
  have h1 := breakpoints_ladder_le s r hs
  by_cases hside : side s r.length = side r r.length
  · simp only [hside, ↓reduceIte] at h1
    omega
  · simp only [hside, ↓reduceIte] at h1
    have h2 := (side_eq_iff_even s r hs r.length le_rfl).not.mp hside
    have h3 : cntK s r r.length = hamL s r := rfl
    rw [h3] at h2
    rw [Nat.even_iff] at hB h2
    omega

/-- **The ordered breakpoint distance is NP-hard.** Rows that are the ladder words of the bit rows
`rows` of length `L`, with radius `2B` for even `B`, have a center exactly when the bit rows have
a Hamming center within `B`. -/
theorem accepts_ladderRows_iff (L B : ℕ) (hB : Even B) (σ : List Bool) (σs : List (List Bool))
    (hrows : ∀ τ ∈ σ :: σs, τ.length = L) :
    accepts .breakpoint .closest none (((σ :: σs).map ladderWord), 2 * B) = true ↔
      ∃ t : List Bool, t.length = L ∧ ∀ τ ∈ σ :: σs, hamL t τ ≤ B := by
  have hperm : ∀ τ ∈ σ :: σs, (ladderWord τ).Perm (List.range' 1 (2 * (L + 1))) := by
    intro τ hτ
    have := ladderWord_perm τ
    rwa [hrows τ hτ] at this
  have hwf : wellFormed ((σ :: σs).map ladderWord) = true := by
    simp only [wellFormed, List.map_cons, List.all_eq_true, List.mem_cons, List.mem_map,
      decide_eq_true_eq]
    rintro y (rfl | ⟨τ, hτ, rfl⟩)
    · rw [length_ladderWord, hrows σ List.mem_cons_self]
      exact hperm σ List.mem_cons_self
    · rw [length_ladderWord, hrows σ List.mem_cons_self]
      exact hperm τ (List.mem_cons_of_mem _ hτ)
  have hhead : (((σ :: σs).map ladderWord).headD []).length = 2 * (L + 1) := by
    simp [length_ladderWord, hrows σ List.mem_cons_self]
  simp only [accepts, hwf, Bool.true_and, hhead, List.any_eq_true, List.mem_permutations, fits,
    List.all_eq_true, within, decide_eq_true_eq]
  simp only [List.mem_map]
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨tOf s L, length_tOf s L, fun τ hτ => ?_⟩
    have hle := h (ladderWord τ) ⟨τ, hτ, rfl⟩
    have hge := breakpoints_ladder_ge s L hs τ (hrows τ hτ)
    omega
  · rintro ⟨t, ht, h⟩
    refine ⟨ladderWord t, ?_, fun y ⟨τ, hτ, hy⟩ => ?_⟩
    · have := ladderWord_perm t
      rwa [ht] at this
    · subst hy
      exact breakpoints_ladder_le_of_ham t τ (by rw [ht, hrows τ hτ]) B hB (h τ hτ)

end Cslib.Complexity.PermutationConsensus.Ladder
