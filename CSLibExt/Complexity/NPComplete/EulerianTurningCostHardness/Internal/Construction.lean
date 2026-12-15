/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostDecision
public import CSLibExt.Computability.Complexity.DenseSAT
public import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.NNRat
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Combinatorics.SimpleGraph.EulerCircuit

/-!
# The flower instance of a dense CNF formula

This internal module builds the instance of the zero-cost Eulerian circuit problem with 0/1
turning costs that the reduction from dense CNF-SAT assigns to a formula, and proves that, when
every clause of the formula has length at most the bound `W > 0` of the construction, the
instance has 0/1 costs and a zero-cost Eulerian circuit exactly when the formula is satisfiable.
`CSLibExt.Complexity.NPComplete.EulerianTurningCostHardness` describes the construction.
-/

@[expose] public section

open scoped NNRat

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

namespace SatReduction

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

/-! ### Walk lemmas -/

section Walks

variable {V E : Type*} {M : EdgeIndexedMultigraph V E}

private theorem length_support {u v : V} (p : M.IndexedWalk u v) :
    p.support.length = p.edges.length + 1 := by
  induction p with
  | nil => rfl
  | cons e he p ih => simp [ih]

private theorem getElem_turns {u v : V} (p : M.IndexedWalk u v) (j : ℕ)
    (hj : j < p.edges.length) :
    ∃ h : j < p.turns.length, p.turns[j] =
      (p.support[j + 1]'(by rw [length_support]; omega),
        s(p.edges[j], p.edges[(j + 1) % p.edges.length]'(Nat.mod_lt _ (by omega)))) := by
  have hlen := length_support p
  have hl : j < p.turns.length := by simp [IndexedWalk.turns, hlen, hj]
  refine ⟨hl, ?_⟩
  simp only [IndexedWalk.turns, List.getElem_zip, List.getElem_map, List.getElem_tail,
    List.getElem_rotate]

/- If a set of edges meets a closed Eulerian walk and is closed under its turns, it holds every
edge. -/
private theorem all_of_turn_closed {u : V} (p : M.IndexedWalk u u) (hp : p.IsEulerian)
    (P : E → Prop) (e₀ : E) (h₀ : P e₀)
    (hcl : ∀ t ∈ p.turns, ∀ e f, t.2 = s(e, f) → P e → P f) (e : E) : P e := by
  have hm : 0 < p.edges.length := List.length_pos_of_mem (hp.2 e₀)
  obtain ⟨j₀, hj₀, hj₀e⟩ := List.mem_iff_getElem.mp (hp.2 e₀)
  have step : ∀ t, P (p.edges[(j₀ + t) % p.edges.length]'(Nat.mod_lt _ hm)) := by
    intro t
    induction t with
    | zero =>
      have h : (j₀ + 0) % p.edges.length = j₀ := by simp [Nat.mod_eq_of_lt hj₀]
      simp only [h, hj₀e]
      exact h₀
    | succ t ih =>
      have hj : (j₀ + t) % p.edges.length < p.edges.length := Nat.mod_lt _ hm
      obtain ⟨ht, hteq⟩ := getElem_turns p _ hj
      have hmem : p.turns[(j₀ + t) % p.edges.length] ∈ p.turns := List.getElem_mem ht
      have := hcl _ hmem _ _ (by rw [hteq]) ih
      have hidx : ((j₀ + t) % p.edges.length + 1) % p.edges.length =
          (j₀ + (t + 1)) % p.edges.length := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      simpa only [hidx] using this
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hp.2 e)
  have h := step (j + p.edges.length - j₀)
  have hidx : (j₀ + (j + p.edges.length - j₀)) % p.edges.length = j := by
    rw [show j₀ + (j + p.edges.length - j₀) = j + p.edges.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  simpa only [hidx] using h

variable {V' : Type*} {M' : EdgeIndexedMultigraph V' E}

/- An indexed walk mapped along a vertex map compatible with the endpoints. -/
private def mapV (π : V' → V) (hπ : ∀ e, M.ends e = (M'.ends e).map π) :
    {a b : V'} → M'.IndexedWalk a b → M.IndexedWalk (π a) (π b)
  | _, _, .nil v => .nil (π v)
  | _, _, .cons e he p => .cons e (by rw [hπ, he]; rfl) (mapV π hπ p)

private theorem edges_mapV (π : V' → V) (hπ : ∀ e, M.ends e = (M'.ends e).map π) {a b : V'}
    (q : M'.IndexedWalk a b) : (mapV π hπ q).edges = q.edges := by
  induction q with
  | nil => rfl
  | cons e he p ih => simp [mapV, ih]

private theorem support_mapV (π : V' → V) (hπ : ∀ e, M.ends e = (M'.ends e).map π) {a b : V'}
    (q : M'.IndexedWalk a b) : (mapV π hπ q).support = q.support.map π := by
  induction q with
  | nil => rfl
  | cons e he p ih => simp [mapV, ih]

private theorem turns_mapV (π : V' → V) (hπ : ∀ e, M.ends e = (M'.ends e).map π) {a b : V'}
    (q : M'.IndexedWalk a b) :
    (mapV π hπ q).turns = q.turns.map fun t => (π t.1, t.2) := by
  simp only [IndexedWalk.turns, edges_mapV, support_mapV, ← List.map_tail, List.zip_map_left]
  rfl

end Walks

/-! ### Lists of blocks -/

section Blocks

variable {α : Type*}

/- The total length of the blocks before index `j`. -/
private def pre (F : ℕ → List α) (j : ℕ) : ℕ := ((List.range j).map fun i => (F i).length).sum

private theorem pre_succ (F : ℕ → List α) (j : ℕ) : pre F (j + 1) = pre F j + (F j).length := by
  simp [pre, List.range_succ]

private theorem length_flatMap_range (F : ℕ → List α) (W : ℕ) :
    ((List.range W).flatMap F).length = pre F W := by
  induction W with
  | zero => rfl
  | succ W ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, pre_succ]; simp

private theorem pre_mono (F : ℕ → List α) {j j' : ℕ} (h : j ≤ j') : pre F j ≤ pre F j' := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ j' _ ih => rw [pre_succ]; omega

private theorem getElem_flatMap_range (F : ℕ → List α) {W j p : ℕ} (hj : j < W)
    (hp : p < (F j).length) :
    ∃ h : pre F j + p < ((List.range W).flatMap F).length,
      ((List.range W).flatMap F)[pre F j + p] = (F j)[p] := by
  induction W with
  | zero => omega
  | succ W ih =>
    have hlen : pre F j + p < ((List.range (W + 1)).flatMap F).length := by
      rw [length_flatMap_range]
      have := pre_mono F (show j + 1 ≤ W + 1 by omega)
      rw [pre_succ] at this
      omega
    refine ⟨hlen, ?_⟩
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge j W with hjW | hjW
    · obtain ⟨h, hh⟩ := ih hjW
      rw [List.getElem_append_left h]
      exact hh
    · have hjW' : j = W := by omega
      subst hjW'
      have h0 : ((List.range j).flatMap F).length ≤ pre F j + p := by
        rw [length_flatMap_range]; omega
      rw [List.getElem_append_right h0]
      congr 1
      rw [length_flatMap_range]
      omega

private theorem exists_of_lt_flatMap_range (F : ℕ → List α) {W e : ℕ}
    (he : e < ((List.range W).flatMap F).length) :
    ∃ j < W, ∃ p < (F j).length, e = pre F j + p := by
  induction W with
  | zero => simp at he
  | succ W ih =>
    rw [length_flatMap_range, pre_succ] at he
    rcases Nat.lt_or_ge e (pre F W) with h | h
    · obtain ⟨j, hj, p, hp, rfl⟩ := ih (by rw [length_flatMap_range]; exact h)
      exact ⟨j, by omega, p, hp, rfl⟩
    · exact ⟨W, by omega, e - pre F W, by omega, by omega⟩

private theorem pre_inj (F : ℕ → List α) {j j' p p' : ℕ} (hp : p < (F j).length)
    (hp' : p' < (F j').length) (h : pre F j + p = pre F j' + p') : j = j' ∧ p = p' := by
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · exfalso
    have := pre_mono F (show j + 1 ≤ j' by omega)
    rw [pre_succ] at this
    omega
  · exact ⟨rfl, by omega⟩
  · exfalso
    have := pre_mono F (show j' + 1 ≤ j by omega)
    rw [pre_succ] at this
    omega

end Blocks

/-! ### The construction -/

/- Two parallel edges between a variable vertex `X` and a clause vertex `Q`. -/
def petal (X Q : ℕ) : List (ℕ × ℕ) := [(X, Q), (X, Q)]

/- Apex edges between two consecutive occurrences around a variable vertex `X`: two when the
occurrences have the same sign, one otherwise. -/
def gap (X : ℕ) (b b' : Bool) : List (ℕ × ℕ) := if b = b' then [(X, 0), (X, 0)] else [(X, 0)]

/- The edges around a variable vertex `X`, for its occurrences `(Q, b)` (clause vertex and sign)
in order, where `b₀` is the sign of the first occurrence: each occurrence's petal followed by the
gap to the next occurrence, the last gap leading back to the first one. -/
def chain (X : ℕ) (b₀ : Bool) : List (ℕ × Bool) → List (ℕ × ℕ)
  | [] => []
  | [(Q, b)] => petal X Q ++ gap X b b₀
  | (Q, b) :: (Q', b') :: rest => petal X Q ++ gap X b b' ++ chain X b₀ ((Q', b') :: rest)

/- The edges at a variable vertex `X` with occurrences `qs`: the chain of `qs`, or two apex edges
when `qs` is empty. -/
def block (X : ℕ) : List (ℕ × Bool) → List (ℕ × ℕ)
  | [] => [(X, 0), (X, 0)]
  | (Q, b) :: rest => chain X b ((Q, b) :: rest)

section BlockFacts

variable {X : ℕ}

private theorem chain_cons_cons (b₀ : Bool) (Q Q' : ℕ) (b b' : Bool) (rest : List (ℕ × Bool)) :
    chain X b₀ ((Q, b) :: (Q', b') :: rest) =
      petal X Q ++ gap X b b' ++ chain X b₀ ((Q', b') :: rest) := rfl

private theorem chain_single (b₀ : Bool) (Q : ℕ) (b : Bool) :
    chain X b₀ [(Q, b)] = petal X Q ++ gap X b b₀ := rfl

private theorem mem_gap {b b' : Bool} {e : ℕ × ℕ} (h : e ∈ gap X b b') : e = (X, 0) := by
  unfold gap at h
  split_ifs at h <;> simp_all

private theorem fst_of_mem_chain (b₀ : Bool) :
    ∀ (Q : ℕ) (b : Bool) (rest : List (ℕ × Bool)) (e : ℕ × ℕ),
      e ∈ chain X b₀ ((Q, b) :: rest) → e.1 = X ∧ (e.2 = 0 ∨ ∃ b', (e.2, b') ∈ (Q, b) :: rest) := by
  intro Q b rest
  induction rest generalizing Q b with
  | nil =>
    intro e he
    rw [chain_single, List.mem_append] at he
    rcases he with he | he
    · have he' : e = (X, Q) := by simpa [petal] using he
      subst he'; exact ⟨rfl, Or.inr ⟨b, by simp⟩⟩
    · rw [mem_gap he]; exact ⟨rfl, Or.inl rfl⟩
  | cons q rest ih =>
    obtain ⟨Q', b'⟩ := q
    intro e he
    rw [chain_cons_cons, List.mem_append, List.mem_append] at he
    rcases he with (he | he) | he
    · have he' : e = (X, Q) := by simpa [petal] using he
      subst he'; exact ⟨rfl, Or.inr ⟨b, by simp⟩⟩
    · rw [mem_gap he]; exact ⟨rfl, Or.inl rfl⟩
    · obtain ⟨h1, h2⟩ := ih Q' b' e he
      refine ⟨h1, h2.imp_right fun ⟨c, hc⟩ => ⟨c, List.mem_cons_of_mem _ hc⟩⟩

/- Every edge of a block joins its variable vertex to the apex or to the clause vertex of one of
its occurrences. -/
private theorem mem_block {qs : List (ℕ × Bool)} {e : ℕ × ℕ} (he : e ∈ block X qs) :
    e.1 = X ∧ (e.2 = 0 ∨ ∃ b, (e.2, b) ∈ qs) := by
  cases qs with
  | nil =>
    have he' : e = (X, 0) := by simpa [block] using he
    subst he'; exact ⟨rfl, Or.inl rfl⟩
  | cons q rest => obtain ⟨Q, b⟩ := q; exact fst_of_mem_chain b Q b rest e he

private theorem length_gap (b b' : Bool) : (gap X b b').length = if b = b' then 2 else 1 := by
  unfold gap; split_ifs <;> rfl

private theorem countP_gap (b b' : Bool) (P : ℕ × ℕ → Bool) :
    (gap X b b').countP P = (if b = b' then 2 else 1) * (if P (X, 0) then 1 else 0) := by
  unfold gap; by_cases hb : b = b' <;> by_cases h : P (X, 0) = true <;> simp [hb, h]

private theorem length_chain_mod (b₀ : Bool) :
    ∀ (Q : ℕ) (b : Bool) (rest : List (ℕ × Bool)),
      (chain X b₀ ((Q, b) :: rest)).length % 2 = if b = b₀ then 0 else 1 := by
  intro Q b rest
  induction rest generalizing Q b with
  | nil => rw [chain_single]; cases b <;> cases b₀ <;> simp [petal, gap]
  | cons q rest ih =>
    obtain ⟨Q', b'⟩ := q
    rw [chain_cons_cons, List.length_append, List.length_append, Nat.add_mod, ih Q' b',
      length_gap]
    cases b <;> cases b' <;> cases b₀ <;> simp [petal]

private theorem even_length_block (qs : List (ℕ × Bool)) : Even (block X qs).length := by
  cases qs with
  | nil => exact ⟨1, rfl⟩
  | cons q rest =>
    obtain ⟨Q, b⟩ := q
    have := length_chain_mod (X := X) b Q b rest
    simp only [↓reduceIte] at this
    exact Nat.even_iff.mpr this

private theorem countP_apex_chain_mod (b₀ : Bool) :
    ∀ (Q : ℕ) (b : Bool) (rest : List (ℕ × Bool)), (∀ q ∈ (Q, b) :: rest, q.1 ≠ 0) →
      (chain X b₀ ((Q, b) :: rest)).countP (fun e => e.2 = 0) % 2 = if b = b₀ then 0 else 1 := by
  intro Q b rest
  induction rest generalizing Q b with
  | nil =>
    intro hQ
    have hQ0 : Q ≠ 0 := hQ (Q, b) (by simp)
    rw [chain_single, List.countP_append, countP_gap]
    cases b <;> cases b₀ <;> simp [petal, hQ0]
  | cons q rest ih =>
    obtain ⟨Q', b'⟩ := q
    intro hQ
    have hQ0 : Q ≠ 0 := hQ (Q, b) (by simp)
    rw [chain_cons_cons, List.countP_append, List.countP_append, countP_gap, Nat.add_mod,
      ih Q' b' (fun q hq => hQ q (List.mem_cons_of_mem _ hq))]
    cases b <;> cases b' <;> cases b₀ <;> simp [petal, hQ0]

private theorem even_countP_apex_block (qs : List (ℕ × Bool)) (hQ : ∀ q ∈ qs, q.1 ≠ 0) :
    Even ((block X qs).countP fun e => e.2 = 0) := by
  cases qs with
  | nil => exact ⟨1, by simp [block]⟩
  | cons q rest =>
    obtain ⟨Q, b⟩ := q
    have := countP_apex_chain_mod (X := X) b Q b rest hQ
    simp only [↓reduceIte] at this
    exact Nat.even_iff.mpr this

private theorem countP_clause_chain (b₀ : Bool) {Q₀ : ℕ} (hQ₀ : Q₀ ≠ 0) :
    ∀ (Q : ℕ) (b : Bool) (rest : List (ℕ × Bool)), (((Q, b) :: rest).map Prod.fst).Nodup →
      (chain X b₀ ((Q, b) :: rest)).countP (fun e => e.2 = Q₀) =
        if Q₀ ∈ ((Q, b) :: rest).map Prod.fst then 2 else 0 := by
  have hQ₀' : (0 : ℕ) ≠ Q₀ := Ne.symm hQ₀
  intro Q b rest
  induction rest generalizing Q b with
  | nil =>
    intro _
    rw [chain_single, List.countP_append, countP_gap]
    by_cases h : Q = Q₀
    · subst h; simp [petal, hQ₀']
    · simp [petal, h, hQ₀', Ne.symm h]
  | cons q rest ih =>
    obtain ⟨Q', b'⟩ := q
    intro hnd
    rw [chain_cons_cons, List.countP_append, List.countP_append, countP_gap,
      ih Q' b' (List.Nodup.of_cons hnd)]
    have hnotin : Q ∉ ((Q', b') :: rest).map Prod.fst := (List.nodup_cons.mp hnd).1
    by_cases h : Q = Q₀
    · subst h
      rw [ite_eq_right hnotin,
        ite_eq_left (show Q ∈ ((Q, b) :: (Q', b') :: rest).map Prod.fst by simp)]
      simp [petal, hQ₀']
    · have : (Q₀ ∈ ((Q, b) :: (Q', b') :: rest).map Prod.fst) ↔
          (Q₀ ∈ ((Q', b') :: rest).map Prod.fst) := by
        simp only [List.map_cons, List.mem_cons]
        constructor
        · rintro (h' | h')
          · exact absurd h'.symm h
          · exact h'
        · exact Or.inr
      rw [if_congr this rfl rfl]
      simp [petal, h, hQ₀']

private theorem countP_clause_block {Q₀ : ℕ} (hQ₀ : Q₀ ≠ 0) (qs : List (ℕ × Bool))
    (hnd : (qs.map Prod.fst).Nodup) :
    (block X qs).countP (fun e => e.2 = Q₀) = if Q₀ ∈ qs.map Prod.fst then 2 else 0 := by
  cases qs with
  | nil => simp [block, Ne.symm hQ₀]
  | cons q rest => obtain ⟨Q, b⟩ := q; exact countP_clause_chain b hQ₀ Q b rest hnd

private theorem apex_mem_block (qs : List (ℕ × Bool)) : (X, 0) ∈ block X qs := by
  cases qs with
  | nil => simp [block]
  | cons q rest =>
    obtain ⟨Q, b⟩ := q
    cases rest with
    | nil => rw [block, chain_single]; unfold gap; split_ifs <;> simp
    | cons q' rest =>
      obtain ⟨Q', b'⟩ := q'
      rw [block, chain_cons_cons]; unfold gap; split_ifs <;> simp

end BlockFacts

/-! ### Consecutive pairings around a variable vertex -/

section Pairings

variable {R : ℕ → ℕ → Prop} {D : ℕ}

/- Around a variable vertex with `D` positions, a symmetric relation pairing every position with
exactly one other, and only with a cyclically consecutive one. -/
private structure Consec (R : ℕ → ℕ → Prop) (D : ℕ) : Prop where
  symm : ∀ p q, R p q → R q p
  uniq : ∀ p q q', R p q → R p q' → q = q'
  total : ∀ p < D, ∃ q, R p q
  cons : ∀ p q, R p q → 1 ≤ p → p + 2 ≤ D → q = p + 1 ∨ q + 1 = p

private theorem Consec.no_back (hR : Consec R D) {p : ℕ} (h : R p (p + 1)) :
    ¬R (p + 1) (p + 2) := fun h' => by
  have := hR.uniq _ _ _ (hR.symm _ _ h) h'
  omega

private theorem Consec.fwd (hR : Consec R D) {r : ℕ} (hr : r + 3 ≤ D) (hn : ¬R (r + 1) r) :
    R (r + 1) (r + 2) := by
  obtain ⟨q, hq⟩ := hR.total (r + 1) (by omega)
  rcases hR.cons (r + 1) q hq (by omega) (by omega) with rfl | h
  · exact hq
  · have hqr : q = r := by omega
    exact absurd (hqr ▸ hq) hn

/- Passing a gap of `g` apex positions: the petal after it is paired exactly when the petal
before it is paired and the gap has two positions, or is unpaired and the gap has one. -/
private theorem Consec.step (hR : Consec R D) (o g : ℕ) (hg : g = 1 ∨ g = 2)
    (hD : o + g + 4 ≤ D) : R (o + 2 + g) (o + 3 + g) ↔ (R o (o + 1) ↔ g = 2) := by
  have hpaired : R o (o + 1) → R (o + 2) (o + 3) := fun h0 =>
    hR.fwd (r := o + 1) (by omega) fun h => hR.no_back h0 (hR.symm _ _ h)
  have hunpaired : ¬R o (o + 1) → R (o + 1) (o + 2) := fun h0 =>
    hR.fwd (r := o) (by omega) fun h => h0 (hR.symm _ _ h)
  rcases hg with rfl | rfl
  · simp only [show (1 : ℕ) = 2 ↔ False by decide, iff_false]
    constructor
    · intro h h0
      exact hR.no_back (hpaired h0) h
    · intro h0
      exact hR.fwd (r := o + 2) (by omega) fun h => hR.no_back (hunpaired h0) (hR.symm _ _ h)
  · simp only [iff_true]
    constructor
    · intro h
      by_contra h0
      have h3 : R (o + 3) (o + 4) :=
        hR.fwd (r := o + 2) (by omega) fun h' => hR.no_back (hunpaired h0) (hR.symm _ _ h')
      exact hR.no_back h3 h
    · intro h0
      exact hR.fwd (r := o + 3) (by omega) fun h => hR.no_back (hpaired h0) (hR.symm _ _ h)

private theorem length_chain_ge (X : ℕ) (b₀ : Bool) (Q : ℕ) (b : Bool) (rest : List (ℕ × Bool)) :
    3 ≤ (chain X b₀ ((Q, b) :: rest)).length := by
  cases rest with
  | nil => rw [chain_single, List.length_append, length_gap]; simp [petal]; split_ifs <;> omega
  | cons q rest =>
    obtain ⟨Q', b'⟩ := q
    rw [chain_cons_cons, List.length_append, List.length_append, length_gap]
    simp only [petal, List.length_cons, List.length_nil]
    split_ifs <;> omega

/- Along a chain at offset `o` whose first petal is paired exactly when the sign of its first
occurrence differs from `v`, the petal of every occurrence is paired exactly when its sign
differs from `v`. -/
private theorem Consec.along_chain (hR : Consec R D) (X : ℕ) (b₀ v : Bool) :
    ∀ (Q : ℕ) (b : Bool) (rest : List (ℕ × Bool)) (o : ℕ),
      (∀ q ∈ (Q, b) :: rest, q.1 ≠ 0) →
      o + (chain X b₀ ((Q, b) :: rest)).length ≤ D →
      (R o (o + 1) ↔ b ≠ v) →
      ∀ t (ht : t < (chain X b₀ ((Q, b) :: rest)).length),
        ((chain X b₀ ((Q, b) :: rest))[t]).2 ≠ 0 →
        ∃ t', (t = t' ∨ t = t' + 1) ∧ ∃ h' : t' + 1 < (chain X b₀ ((Q, b) :: rest)).length,
          ((chain X b₀ ((Q, b) :: rest))[t']).2 = ((chain X b₀ ((Q, b) :: rest))[t]).2 ∧
          ((chain X b₀ ((Q, b) :: rest))[t' + 1]).2 = ((chain X b₀ ((Q, b) :: rest))[t]).2 ∧
          ∃ b', (((chain X b₀ ((Q, b) :: rest))[t]).2, b') ∈ (Q, b) :: rest ∧
            (R (o + t') (o + t' + 1) ↔ b' ≠ v) := by
  intro Q b rest
  induction rest generalizing Q b with
  | nil =>
    intro o hQ hD h0 t ht hne
    simp only [chain_single, List.length_append, petal, List.length_cons, List.length_nil] at ht
    have hgap : ∀ t (h : t < (gap X b b₀).length), ((gap X b b₀)[t]).2 = 0 := by
      intro t h; rw [mem_gap (List.getElem_mem h)]
    rcases (by omega : t < 2 ∨ 2 ≤ t) with h2 | h2
    · have hl : 0 + 1 < (chain X b₀ [(Q, b)]).length := by
        rw [chain_single]
        simp only [List.length_append, petal, List.length_cons, List.length_nil]
        omega
      have hq : ∀ s (hs : s < 2), ((chain X b₀ [(Q, b)])[s]'(by omega)).2 = Q := by
        intro s hs
        simp only [chain_single, petal]
        obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
        all_goals simp
      refine ⟨0, by omega, hl, by rw [hq 0 (by omega), hq t h2], by rw [hq 1 (by omega), hq t h2],
        b, by rw [hq t h2]; simp, by simpa using h0⟩
    · exfalso; apply hne
      simp only [chain_single]
      rw [List.getElem_append_right (by simp [petal]; omega)]
      exact hgap _ _
  | cons q rest ih =>
    obtain ⟨Q', b'⟩ := q
    intro o hQ hD h0 t ht hne
    set g := (gap X b b').length with hg
    have hg12 : g = 1 ∨ g = 2 := by rw [hg, length_gap]; split_ifs <;> simp
    have hg2 : g = 2 ↔ b = b' := by rw [hg, length_gap]; split_ifs <;> simp_all
    have hlen : (chain X b₀ ((Q, b) :: (Q', b') :: rest)).length =
        2 + g + (chain X b₀ ((Q', b') :: rest)).length := by
      rw [chain_cons_cons]; simp [petal, hg]; omega
    have hlen' := length_chain_ge X b₀ Q' b' rest
    have hstep := hR.step o g hg12 (by omega)
    have h0' : R (o + 2 + g) (o + 2 + g + 1) ↔ b' ≠ v := by
      rw [show o + 2 + g + 1 = o + 3 + g by omega, hstep, h0, hg2]
      cases b <;> cases b' <;> cases v <;> simp
    rcases (by omega : t < 2 ∨ (2 ≤ t ∧ t < 2 + g) ∨ 2 + g ≤ t) with h2 | ⟨h2, h3⟩ | h2
    · have hq : ∀ s (hs : s < 2),
          ((chain X b₀ ((Q, b) :: (Q', b') :: rest))[s]'(by omega)).2 = Q := by
        intro s hs
        simp only [chain_cons_cons, petal]
        obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
        all_goals simp
      refine ⟨0, by omega, by omega, by rw [hq 0 (by omega), hq t h2],
        by rw [hq 1 (by omega), hq t h2], b, by rw [hq t h2]; simp, by simpa using h0⟩
    · exfalso; apply hne
      simp only [chain_cons_cons]
      rw [List.getElem_append_left (by simp [petal]; omega),
        List.getElem_append_right (by simp [petal]; omega)]
      exact (mem_gap (List.getElem_mem _)).symm ▸ rfl
    · have ht' : t - (2 + g) < (chain X b₀ ((Q', b') :: rest)).length := by omega
      have hget : ∀ s (hs : 2 + g ≤ s) (hs' : s < (chain X b₀ ((Q, b) :: (Q', b') :: rest)).length),
          (chain X b₀ ((Q, b) :: (Q', b') :: rest))[s] =
            (chain X b₀ ((Q', b') :: rest))[s - (2 + g)]'(by omega) := by
        intro s hs hs'
        simp only [chain_cons_cons]
        rw [List.getElem_append_right (by simp [petal]; omega)]
        congr 1
        simp only [List.length_append, petal, List.length_cons, List.length_nil]
        omega
      rw [hget t h2 ht] at hne ⊢
      obtain ⟨t'', ht'', h', e1, e2, b'', hmem, hiff⟩ :=
        ih Q' b' (o + 2 + g) (fun q hq => hQ q (List.mem_cons_of_mem _ hq)) (by omega) h0'
          (t - (2 + g)) ht' hne
      refine ⟨t'' + (2 + g), by omega, by omega, ?_, ?_, b'', List.mem_cons_of_mem _ hmem, ?_⟩
      · rw [hget _ (by omega) (by omega)]; simpa using e1
      · rw [hget _ (by omega) (by omega)]; simpa [show t'' + (2 + g) + 1 - (2 + g) = t'' + 1 by
          omega] using e2
      · rw [show o + (t'' + (2 + g)) = o + 2 + g + t'' by omega]; exact hiff

/- In a chain, the two edges of a petal are followed by an apex edge. -/
private theorem chain_after_petal (X : ℕ) (b₀ : Bool) :
    ∀ (Q : ℕ) (b : Bool) (rest : List (ℕ × Bool)), (∀ q ∈ (Q, b) :: rest, q.1 ≠ 0) →
      ∀ t (ht : t + 1 < (chain X b₀ ((Q, b) :: rest)).length),
        ((chain X b₀ ((Q, b) :: rest))[t]).2 ≠ 0 →
        ((chain X b₀ ((Q, b) :: rest))[t + 1]).2 = ((chain X b₀ ((Q, b) :: rest))[t]).2 →
        ∃ h : t + 2 < (chain X b₀ ((Q, b) :: rest)).length,
          ((chain X b₀ ((Q, b) :: rest))[t + 2]).2 = 0 := by
  intro Q b rest
  induction rest generalizing Q b with
  | nil =>
    intro hQ t ht hne heq
    have hlen := length_chain_ge X b₀ Q b []
    have hsnd : ∀ s (hs : s < (chain X b₀ [(Q, b)]).length), 2 ≤ s →
        ((chain X b₀ [(Q, b)])[s]).2 = 0 := by
      intro s hs h2
      simp only [chain_single]
      rw [List.getElem_append_right (by simp [petal]; omega)]
      exact (mem_gap (List.getElem_mem _)).symm ▸ rfl
    rcases (by omega : t = 0 ∨ 1 ≤ t) with rfl | h1
    · exact ⟨by omega, hsnd 2 (by omega) le_rfl⟩
    · exact absurd (heq.symm.trans (hsnd (t + 1) ht (by omega))) hne
  | cons q rest ih =>
    obtain ⟨Q', b'⟩ := q
    intro hQ t ht hne heq
    have hQ0 : Q ≠ 0 := hQ (Q, b) (by simp)
    set g := (gap X b b').length with hg
    have hg12 : g = 1 ∨ g = 2 := by rw [hg, length_gap]; split_ifs <;> simp
    have hlen : (chain X b₀ ((Q, b) :: (Q', b') :: rest)).length =
        2 + g + (chain X b₀ ((Q', b') :: rest)).length := by
      rw [chain_cons_cons]; simp [petal, hg]; omega
    have hlen' := length_chain_ge X b₀ Q' b' rest
    have hgapz : ∀ s (hs : s < (chain X b₀ ((Q, b) :: (Q', b') :: rest)).length), 2 ≤ s →
        s < 2 + g → ((chain X b₀ ((Q, b) :: (Q', b') :: rest))[s]).2 = 0 := by
      intro s hs h2 h3
      simp only [chain_cons_cons]
      rw [List.getElem_append_left (by simp [petal]; omega),
        List.getElem_append_right (by simp [petal]; omega)]
      exact (mem_gap (List.getElem_mem _)).symm ▸ rfl
    have hget : ∀ s (hs : 2 + g ≤ s) (hs' : s < (chain X b₀ ((Q, b) :: (Q', b') :: rest)).length),
        (chain X b₀ ((Q, b) :: (Q', b') :: rest))[s] =
          (chain X b₀ ((Q', b') :: rest))[s - (2 + g)]'(by omega) := by
      intro s hs hs'
      simp only [chain_cons_cons]
      rw [List.getElem_append_right (by simp [petal]; omega)]
      congr 1
      simp only [List.length_append, petal, List.length_cons, List.length_nil]
      omega
    rcases (by omega : t = 0 ∨ (1 ≤ t ∧ t + 1 < 2 + g) ∨ t + 1 = 2 + g ∨ 2 + g ≤ t) with
      rfl | ⟨h1, h2⟩ | h1 | h1
    · exact ⟨by omega, hgapz 2 (by omega) le_rfl (by omega)⟩
    · exact absurd (heq.symm.trans (hgapz (t + 1) ht (by omega) h2)) hne
    · exact absurd (hgapz t (by omega) (by omega) (by omega)) hne
    · rw [hget t h1 (by omega)] at hne
      rw [hget (t + 1) (by omega) ht, hget t h1 (by omega)] at heq
      have := ih Q' b' (fun q hq => hQ q (List.mem_cons_of_mem _ hq)) (t - (2 + g)) (by omega)
        hne (by simpa [show t + 1 - (2 + g) = t - (2 + g) + 1 by omega] using heq)
      obtain ⟨h, hz⟩ := this
      refine ⟨by omega, ?_⟩
      rw [hget (t + 2) (by omega) (by omega)]
      simpa [show t + 2 - (2 + g) = t - (2 + g) + 2 by omega] using hz

private theorem after_petal_list {L : List (ℕ × ℕ)} {X Q : ℕ} {b : Bool}
    {rest : List (ℕ × Bool)} (hL : L = chain X b ((Q, b) :: rest))
    (hQ : ∀ q ∈ (Q, b) :: rest, q.1 ≠ 0) (t : ℕ) (ht : t + 1 < L.length) (hne : (L[t]).2 ≠ 0)
    (heq : (L[t + 1]).2 = (L[t]).2) : ∃ h : t + 2 < L.length, (L[t + 2]).2 = 0 := by
  subst hL
  exact chain_after_petal X b Q b rest hQ t ht hne heq

private theorem Consec.along_list (hR : Consec R D) {L : List (ℕ × ℕ)} {X Q : ℕ} {b v : Bool}
    {rest : List (ℕ × Bool)} (hL : L = chain X b ((Q, b) :: rest)) (hD : L.length = D)
    (hQ : ∀ q ∈ (Q, b) :: rest, q.1 ≠ 0) (h0 : R 0 1 ↔ b ≠ v) :
    ∀ t (ht : t < L.length), (L[t]).2 ≠ 0 →
      ∃ t', (t = t' ∨ t = t' + 1) ∧ ∃ h' : t' + 1 < L.length, (L[t']).2 = (L[t]).2 ∧
        (L[t' + 1]).2 = (L[t]).2 ∧ ∃ b', ((L[t]).2, b') ∈ (Q, b) :: rest ∧
          (R t' (t' + 1) ↔ b' ≠ v) := by
  subst hL
  intro t ht hne
  obtain ⟨t', h1, h2, h3, h4, b', h5, h6⟩ :=
    hR.along_chain X b v Q b rest 0 hQ (by omega) (by simpa using h0) t ht hne
  exact ⟨t', h1, h2, h3, h4, b', h5, by simpa using h6⟩

end Pairings


variable (φ : Cslib.Complexity.DenseSAT.CNF) (W : ℕ)

/- The occurrences of variable `j` in the dense formula `φ`, as clause vertices `W + 1 + c` with
the sign of the literal, in clause order. -/
def occ (j : ℕ) : List (ℕ × Bool) :=
  (List.range φ.length).filterMap fun c => ((φ.getD c []).getD j none).map fun b => (W + 1 + c, b)

/- The block of edges of variable `j`, at vertex `j + 1`. -/
def blk (j : ℕ) : List (ℕ × ℕ) := block (j + 1) (occ φ W j)

/- The edge list: the blocks of the variables `0, …, W - 1` in order. -/
def edges : List (ℕ × ℕ) := (List.range W).flatMap (blk φ W)

/- The index of the first edge of the block of variable `j`. -/
def base (j : ℕ) : ℕ := ((List.range j).map fun i => (blk φ W i).length).sum

/- The number of positions `f` of a block of `D` edges with `e + 2 ≤ f` that are not
consecutive to `e` in cyclic order: `f` runs up to `D - 1`, and up to `D - 2` when `e = 0`. -/
def cntOf (D e : ℕ) : ℕ := D - e - 2 - if e = 0 then 1 else 0

/- The turning-cost entries of a block at vertex `X` with first edge `B` and `D` edges: cost one
for every pair of its edges that are not consecutive in cyclic order, listed as `(e, f)` with
`e < f`, by increasing `e` and then increasing `f`. -/
def costsOf (X B D : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range D).flatMap fun e =>
    (List.range (cntOf D e)).map fun i => (X, B + e, B + (e + 2 + i), 1, 1)

/- The turning-cost entries of all blocks. -/
def costs : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range W).flatMap fun j => costsOf (j + 1) (base φ W j) (blk φ W j).length

/- The instance: vertex `0` is the apex, `j + 1` is variable `j < W`, and `W + 1 + c` is clause
`c`; the cost bound is `0 / 1`. -/
abbrev inst : TurningCostInstance := (W + 1 + φ.length, edges φ W, costs φ W, 0, 1)


/-! ### Facts about the instance -/

section InstFacts

variable {φ W}

private theorem mem_occ {j Q : ℕ} {b : Bool} :
    (Q, b) ∈ occ φ W j ↔ ∃ c < φ.length, Q = W + 1 + c ∧ (φ.getD c []).getD j none = some b := by
  simp only [occ, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, b', hb', rfl, rfl⟩; exact ⟨c, hc, rfl, hb'⟩
  · rintro ⟨c, hc, rfl, hb⟩; exact ⟨c, hc, b, hb, rfl, rfl⟩

private theorem fst_ne_zero_of_mem_occ {j : ℕ} {q : ℕ × Bool} (hq : q ∈ occ φ W j) : q.1 ≠ 0 := by
  obtain ⟨Q, b⟩ := q
  obtain ⟨c, -, rfl, -⟩ := mem_occ.mp hq
  omega

private theorem nodup_occ (j : ℕ) : ((occ φ W j).map Prod.fst).Nodup := by
  have : (occ φ W j).map Prod.fst = (List.range φ.length).filterMap fun c =>
      ((φ.getD c []).getD j none).map fun _ => W + 1 + c := by
    simp only [occ, List.map_filterMap]
    congr 1; funext c; cases ((φ.getD c []).getD j none) <;> rfl
  rw [this]
  apply List.Nodup.filterMap _ List.nodup_range
  intro c c' y hy hy'
  have e1 : W + 1 + c = y := by obtain ⟨_, -, hb⟩ := Option.mem_map.mp hy; exact hb
  have e2 : W + 1 + c' = y := by obtain ⟨_, -, hb⟩ := Option.mem_map.mp hy'; exact hb
  omega

private theorem mem_blk {j : ℕ} {e : ℕ × ℕ} (he : e ∈ blk φ W j) :
    e.1 = j + 1 ∧ (e.2 = 0 ∨ ∃ b, (e.2, b) ∈ occ φ W j) := mem_block he

private theorem mem_edges {e : ℕ × ℕ} : e ∈ edges φ W ↔ ∃ j < W, e ∈ blk φ W j := by
  simp [edges]

private theorem edgesValid : (inst φ W).EdgesValid := by
  intro e he
  obtain ⟨j, hj, hej⟩ := mem_edges.mp he
  obtain ⟨h1, h2⟩ := mem_blk hej
  change e.1 < W + 1 + φ.length ∧ e.2 < W + 1 + φ.length ∧ e.1 ≠ e.2
  rcases h2 with h2 | ⟨b, hb⟩
  · omega
  · obtain ⟨c, hc, hQ, -⟩ := mem_occ.mp hb
    omega

private theorem mem_costsOf {X B D : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} :
    c ∈ costsOf X B D ↔
      ∃ e f, f < D ∧ e + 2 ≤ f ∧ ¬(e = 0 ∧ f + 1 = D) ∧ c = (X, B + e, B + f, 1, 1) := by
  simp only [costsOf, List.mem_flatMap, List.mem_range, List.mem_map, cntOf]
  constructor
  · rintro ⟨e, -, i, hi, rfl⟩
    refine ⟨e, e + 2 + i, ?_, by omega, ?_, rfl⟩ <;> split_ifs at hi <;> omega
  · rintro ⟨e, f, hf, h1, h2, rfl⟩
    refine ⟨e, by omega, f - (e + 2), ?_, ?_⟩
    · split_ifs <;> omega
    · simp only [Prod.mk.injEq, true_and, and_true]
      omega

private theorem mem_costs {c : ℕ × ℕ × ℕ × ℕ × ℕ} :
    c ∈ costs φ W ↔ ∃ j < W, c ∈ costsOf (j + 1) (base φ W j) (blk φ W j).length := by
  simp [costs]

private theorem nodup_key_costsOf (X B D : ℕ) :
    ((costsOf X B D).map fun c => (c.1, min c.2.1 c.2.2.1, max c.2.1 c.2.2.1)).Nodup := by
  simp only [costsOf, List.map_flatMap, List.map_map]
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => ?_, ?_⟩
  · apply List.Nodup.map_on _ List.nodup_range
    intro i _ i' _ h
    simp only [Function.comp_apply, Prod.mk.injEq] at h
    omega
  · refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun e _ e' _ hne => ?_
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_map, Function.comp_apply] at hx hx'
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨i', -, h⟩ := hx'
    simp only [Prod.mk.injEq] at h
    omega

private theorem wellFormed : (inst φ W).WellFormed := by
  refine ⟨edgesValid, ?_, ?_, Nat.one_pos⟩
  · change ((costs φ W).map _).Nodup
    simp only [costs, List.map_flatMap]
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => nodup_key_costsOf _ _ _, ?_⟩
    refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun j _ j' _ hne => ?_
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro x hx hx'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c', hc', h⟩ := List.mem_map.mp hx'
    obtain ⟨e₁, f₁, -, -, -, rfl⟩ := mem_costsOf.mp hc
    obtain ⟨e₂, f₂, -, -, -, rfl⟩ := mem_costsOf.mp hc'
    simp only [Prod.mk.injEq] at h
    omega
  · intro c hc
    obtain ⟨j, -, hj⟩ := mem_costs.mp hc
    obtain ⟨e₁, f₁, -, -, -, rfl⟩ := mem_costsOf.mp hj
    exact Nat.one_pos

private theorem isZeroOne : (inst φ W).IsZeroOne := by
  refine ⟨fun c hc => ?_, rfl⟩
  obtain ⟨j, -, hj⟩ := mem_costs.mp hc
  obtain ⟨e₁, f₁, -, -, -, rfl⟩ := mem_costsOf.mp hj
  exact Or.inr rfl

/- The turning cost of a pairing in the instance is one when some entry lists it, and zero
otherwise. -/
private theorem pairCost_eq (v e f : ℕ) :
    (inst φ W).pairCost v e f = if ∃ c ∈ costs φ W, c.1 = v ∧ ((c.2.1 = e ∧ c.2.2.1 = f) ∨
      (c.2.1 = f ∧ c.2.2.1 = e)) then 1 else 0 := by
  unfold TurningCostInstance.pairCost
  change (match (costs φ W).find? _ with | some c => _ | none => _) = _
  cases h : (costs φ W).find? (fun c => decide (c.1 = v ∧ ((c.2.1 = e ∧ c.2.2.1 = f) ∨
      (c.2.1 = f ∧ c.2.2.1 = e)))) with
  | some c =>
    have hmem := List.mem_of_find?_eq_some h
    have hP := List.find?_some h
    have hv : c.2.2.2.1 = 1 ∧ c.2.2.2.2 = 1 := by
      obtain ⟨j, -, hj⟩ := mem_costs.mp hmem
      obtain ⟨e', f', -, -, -, hc⟩ := mem_costsOf.mp hj
      rw [hc]; exact ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨_, hmem, of_decide_eq_true hP⟩]
    simp only [hv.1, hv.2]
    simp
  | none =>
    rw [ite_eq_right]
    rintro ⟨c, hc, hP⟩
    exact absurd (decide_eq_true hP) (by simpa using List.find?_eq_none.mp h c hc)

/- Two of `D` positions in cyclic order are consecutive. -/
private def CycAdj (D p q : ℕ) : Prop :=
  p + 1 = q ∨ q + 1 = p ∨ (p = 0 ∧ q + 1 = D) ∨ (q = 0 ∧ p + 1 = D)

private theorem base_eq_pre (j : ℕ) : base φ W j = pre (blk φ W) j := rfl

private theorem getElem_edges {j p : ℕ} (hj : j < W) (hp : p < (blk φ W j).length) :
    ∃ h : base φ W j + p < (edges φ W).length, (edges φ W)[base φ W j + p] = (blk φ W j)[p] :=
  getElem_flatMap_range (blk φ W) hj hp

private theorem exists_pos {k : ℕ} (hk : k < (edges φ W).length) :
    ∃ j < W, ∃ p < (blk φ W j).length, k = base φ W j + p :=
  exists_of_lt_flatMap_range (blk φ W) hk

private theorem pos_inj {j j' p p' : ℕ} (hp : p < (blk φ W j).length)
    (hp' : p' < (blk φ W j').length)
    (h : base φ W j + p = base φ W j' + p') : j = j' ∧ p = p' :=
  pre_inj (blk φ W) hp hp' h

private theorem fst_getElem_edges {k : ℕ} (hk : k < (edges φ W).length) :
    ∃ j < W, ∃ p < (blk φ W j).length, k = base φ W j + p ∧ ((edges φ W)[k]).1 = j + 1 ∧
      (((edges φ W)[k]).2 = 0 ∨ ∃ b, (((edges φ W)[k]).2, b) ∈ occ φ W j) := by
  obtain ⟨j, hj, p, hp, rfl⟩ := exists_pos hk
  obtain ⟨h, he⟩ := getElem_edges hj hp
  have hm := mem_blk (List.getElem_mem hp)
  refine ⟨j, hj, p, hp, rfl, ?_⟩
  rw [he]
  exact hm

private theorem pairCost_var {j p q : ℕ} (hj : j < W) (hp : p < (blk φ W j).length)
    (hq : q < (blk φ W j).length) :
    (inst φ W).pairCost (j + 1) (base φ W j + p) (base φ W j + q) = 0 ↔
      p = q ∨ CycAdj (blk φ W j).length p q := by
  rw [pairCost_eq]
  set D := (blk φ W j).length
  constructor
  · intro h
    by_contra hn
    simp only [CycAdj, not_or] at hn
    rw [ite_eq_left] at h
    · exact one_ne_zero h
    · rcases Nat.lt_or_gt_of_ne hn.1 with hpq | hpq
      · refine ⟨(j + 1, base φ W j + p, base φ W j + q, 1, 1), mem_costs.mpr ⟨j, hj,
          mem_costsOf.mpr ⟨p, q, hq, by omega, by omega, rfl⟩⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨(j + 1, base φ W j + q, base φ W j + p, 1, 1), mem_costs.mpr ⟨j, hj,
          mem_costsOf.mpr ⟨q, p, hp, by omega, by omega, rfl⟩⟩, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · intro h
    rw [ite_eq_right]
    rintro ⟨c, hc, hv, hm⟩
    obtain ⟨j', hj', hc'⟩ := mem_costs.mp hc
    obtain ⟨e, f, hf, h1, h2, rfl⟩ := mem_costsOf.mp hc'
    simp only at hv
    have hjj : j' = j := by omega
    subst hjj
    simp only [CycAdj] at h
    simp only at hm
    omega

private theorem pairCost_of_not_var {v : ℕ} (hv : v = 0 ∨ W < v) (e f : ℕ) :
    (inst φ W).pairCost v e f = 0 := by
  rw [pairCost_eq, ite_eq_right]
  rintro ⟨c, hc, hcv, -⟩
  obtain ⟨j', hj', hc'⟩ := mem_costs.mp hc
  obtain ⟨e, f, -, -, -, rfl⟩ := mem_costsOf.mp hc'
  simp only at hcv
  omega

end InstFacts

/-! ### From a zero-cost Eulerian circuit to a satisfying assignment -/

section Backward

variable {φ W}

private theorem inc_iff (v : Fin (inst φ W).1) (k : Fin (inst φ W).2.1.length) :
    ((inst φ W).multigraph edgesValid).Inc v k ↔
      v.1 = ((edges φ W)[k.1]'k.2).1 ∨ v.1 = ((edges φ W)[k.1]'k.2).2 := by
  simp only [EdgeIndexedMultigraph.inc_iff, TurningCostInstance.multigraph, Sym2.mem_iff,
    Fin.ext_iff, List.get_eq_getElem]

/- The edges at the vertex of variable `j` are the edges of its block. -/
private theorem inc_var_iff {j : ℕ} (hj : j < W) (k : Fin (inst φ W).2.1.length) :
    ((inst φ W).multigraph edgesValid).Inc ⟨j + 1, by change j + 1 < W + 1 + φ.length; omega⟩ k ↔
      ∃ p < (blk φ W j).length, k.1 = base φ W j + p := by
  rw [inc_iff]
  obtain ⟨j', hj', p, hp, hk, h1, h2⟩ := fst_getElem_edges (φ := φ) (W := W) k.2
  constructor
  · rintro (h | h)
    · simp only at h
      have : j' = j := by omega
      subst this
      exact ⟨p, hp, hk⟩
    · exfalso
      simp only at h
      rcases h2 with h2 | ⟨b, hb⟩
      · omega
      · obtain ⟨c, -, hc, -⟩ := mem_occ.mp hb
        omega
  · rintro ⟨p', hp', hk'⟩
    left
    have := pos_inj hp hp' (hk.symm.trans hk')
    simp only
    omega

private theorem costs_mk (v : Fin (inst φ W).1) (e f : Fin (inst φ W).2.1.length) :
    (inst φ W).costs v s(e, f) = (inst φ W).pairCost v e f := rfl

private theorem mem_transitionSystem_iff {V E : Type*} [DecidableEq V] [DecidableEq E]
    {M : EdgeIndexedMultigraph V E} {u : V} (p : M.IndexedWalk u u) (v : V) (s : Sym2 E) :
    s ∈ p.transitionSystem v ↔ ∃ t ∈ p.turns, t.1 = v ∧ t.2 = s := by
  simp only [IndexedWalk.transitionSystem, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨ht, hv⟩, rfl⟩; exact ⟨t, ht, hv, rfl⟩
  · rintro ⟨t, ht, hv, rfl⟩; exact ⟨t, ⟨ht, hv⟩, rfl⟩

/- The vertex of variable `j`. -/
private def vx {j : ℕ} (hj : j < W) : Fin (inst φ W).1 :=
  ⟨j + 1, by change j + 1 < W + 1 + φ.length; omega⟩

/- The edge at position `a` of the block of variable `j`, when it exists. -/
private def ed (j a : ℕ) (h : base φ W j + a < (edges φ W).length) : Fin (inst φ W).2.1.length :=
  ⟨base φ W j + a, h⟩

/- The pairing of positions of the block of variable `j` by an Eulerian circuit. -/
private def rel {u : Fin (inst φ W).1} (p : ((inst φ W).multigraph edgesValid).IndexedWalk u u)
    {j : ℕ} (hj : j < W) (a b : ℕ) : Prop :=
  ∃ (ha : base φ W j + a < (edges φ W).length) (hb : base φ W j + b < (edges φ W).length),
    s(ed j a ha, ed j b hb) ∈ p.transitionSystem (vx hj)

private theorem rel_spec {u : Fin (inst φ W).1}
    {p : ((inst φ W).multigraph edgesValid).IndexedWalk u u} (hp : p.IsEulerian)
    (hzero : ∀ t ∈ p.turns, (inst φ W).costs t.1 t.2 = 0) {j : ℕ} (hj : j < W) {a b : ℕ}
    (h : rel p hj a b) :
    a < (blk φ W j).length ∧ b < (blk φ W j).length ∧ a ≠ b ∧ CycAdj (blk φ W j).length a b := by
  obtain ⟨ha, hb, hs⟩ := h
  have hT := isTransitionSystem_transitionSystem hp (vx hj)
  obtain ⟨e, f, hef, hne, he, hf⟩ := hT.1 _ hs
  have hinc : ∀ c (hc : base φ W j + c < (edges φ W).length),
      ((inst φ W).multigraph edgesValid).Inc (vx hj) (ed j c hc) → c < (blk φ W j).length := by
    intro c hc hi
    obtain ⟨p', hp', hk⟩ := (inc_var_iff hj _).mp hi
    simp only [ed] at hk
    omega
  have hab : (ed j a ha = e ∧ ed j b hb = f) ∨ (ed j a ha = f ∧ ed j b hb = e) := by
    rcases Sym2.eq_iff.mp hef with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hA : a < (blk φ W j).length := by
    rcases hab with ⟨h1, -⟩ | ⟨h1, -⟩ <;> [exact hinc a ha (h1 ▸ he); exact hinc a ha (h1 ▸ hf)]
  have hB : b < (blk φ W j).length := by
    rcases hab with ⟨-, h2⟩ | ⟨-, h2⟩ <;> [exact hinc b hb (h2 ▸ hf); exact hinc b hb (h2 ▸ he)]
  have hab' : a ≠ b := by
    intro h
    subst h
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (h1.symm.trans h2)
    · exact hne (h2.symm.trans h1)
  obtain ⟨t, ht, htv, hts⟩ := (mem_transitionSystem_iff p _ _).mp hs
  have hc := hzero t ht
  rw [htv, hts, costs_mk] at hc
  have := (pairCost_var hj hA hB).mp hc
  exact ⟨hA, hB, hab', this.resolve_left hab'⟩

private theorem consec_rel {u : Fin (inst φ W).1}
    {p : ((inst φ W).multigraph edgesValid).IndexedWalk u u} (hp : p.IsEulerian)
    (hzero : ∀ t ∈ p.turns, (inst φ W).costs t.1 t.2 = 0) {j : ℕ} (hj : j < W) :
    Consec (rel p hj) (blk φ W j).length := by
  classical
  have hT := isTransitionSystem_transitionSystem hp (vx hj)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro a b ⟨ha, hb, hs⟩
    exact ⟨hb, ha, by rwa [Sym2.eq_swap]⟩
  · rintro a b b' ⟨ha, hb, hs⟩ ⟨ha', hb', hs'⟩
    have hia : ((inst φ W).multigraph edgesValid).Inc (vx hj) (ed j a ha) := by
      have := (rel_spec hp hzero hj ⟨ha, hb, hs⟩).1
      exact (inc_var_iff hj _).mpr ⟨a, this, rfl⟩
    obtain ⟨s₀, -, huniq⟩ := hT.2 _ hia
    have e1 := huniq _ ⟨hs, Sym2.mem_mk_left _ _⟩
    have e2 := huniq _ ⟨hs', Sym2.mem_mk_left _ _⟩
    have := e1.trans e2.symm
    rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨h1, h2⟩
    · simpa [ed] using congrArg Fin.val h
    · have hab := (rel_spec hp hzero hj ⟨ha, hb, hs⟩).2.2.1
      exact absurd (by simpa [ed] using congrArg Fin.val h2) (Ne.symm hab)
  · intro a ha
    obtain ⟨hk, -⟩ := getElem_edges (φ := φ) hj ha
    have hia : ((inst φ W).multigraph edgesValid).Inc (vx hj) (ed j a hk) :=
      (inc_var_iff hj _).mpr ⟨a, ha, rfl⟩
    obtain ⟨s₀, ⟨hs₀, hmem⟩, -⟩ := hT.2 _ hia
    obtain ⟨e, f, rfl, -, he, hf⟩ := hT.1 _ hs₀
    rcases Sym2.mem_iff.mp hmem with h | h
    · obtain ⟨q, hq, hfq⟩ := (inc_var_iff hj f).mp hf
      refine ⟨q, hk, by rw [← hfq]; exact f.2, ?_⟩
      have hf' : ed j q (by rw [← hfq]; exact f.2) = f := Fin.ext hfq.symm
      rw [hf', h]; exact hs₀
    · obtain ⟨q, hq, heq⟩ := (inc_var_iff hj e).mp he
      refine ⟨q, hk, by rw [← heq]; exact e.2, ?_⟩
      have he' : ed j q (by rw [← heq]; exact e.2) = e := Fin.ext heq.symm
      rw [he', h, Sym2.eq_swap]; exact hs₀
  · intro a b h h1 h2
    obtain ⟨-, -, -, hc⟩ := rel_spec hp hzero hj h
    simp only [CycAdj] at hc
    omega

/- The edge at a position of the block of a variable has the entry of that block there. -/
private theorem getElem_ed {j a : ℕ} (hj : j < W) (ha : a < (blk φ W j).length)
    (h : base φ W j + a < (edges φ W).length) :
    (edges φ W)[base φ W j + a] = (blk φ W j)[a] := by
  obtain ⟨_, he⟩ := getElem_edges (φ := φ) hj ha
  exact he

open Classical in
/- The value of variable `j` read off a circuit: the sign of its first occurrence, flipped when
the petal of that occurrence is paired. -/
private noncomputable def val {u : Fin (inst φ W).1}
    (p : ((inst φ W).multigraph edgesValid).IndexedWalk u u) (j : ℕ) : Bool :=
  if hj : j < W then
    match occ φ W j with
    | [] => false
    | (_, b) :: _ => if rel p hj 0 1 then !b else b
  else false

private theorem sat_of_isYes (hW : ∀ c ∈ φ, c.length ≤ W) (h : (inst φ W).IsYes) :
    ∃ a, Cslib.Complexity.DenseSAT.cnfSat φ a := by
  classical
  obtain ⟨hwf, hE, u, p, hp, hcost⟩ := h
  have hzero : ∀ t ∈ p.turns, (inst φ W).costs t.1 t.2 = 0 := by
    intro t ht
    have hle : (inst φ W).costs t.1 t.2 ≤ p.turningCost (inst φ W).costs :=
      List.le_sum_of_mem (List.mem_map_of_mem ht)
    have hb : (inst φ W).bound = 0 := by
      change ((0 : ℕ) : ℚ≥0) / ((1 : ℕ) : ℚ≥0) = 0
      simp
    exact le_antisymm (hle.trans (hcost.trans hb.le)) zero_le
  refine ⟨(List.range W).map (val p), ?_⟩
  intro cl hcl
  by_contra hns
  obtain ⟨c, hc, hcl'⟩ := List.mem_iff_getElem.mp hcl
  subst hcl'
  have hQ0 : W + 1 + c ≠ 0 := by omega
  have hQlt : W + 1 + c < (inst φ W).1 := by change W + 1 + c < W + 1 + φ.length; omega
  -- every edge at the clause vertex comes from a literal of the clause
  have hlit_of : ∀ (j : ℕ) (b : Bool), (W + 1 + c, b) ∈ occ φ W j → φ[c][j]? = some (some b) := by
    intro j b hb
    obtain ⟨c', hc', hQ, hget⟩ := mem_occ.mp hb
    have : c' = c := by omega
    subst this
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some] at hget
    cases h : φ[c'][j]? with
    | none => simp [h] at hget
    | some y => simp only [h, Option.getD_some] at hget; rw [hget]
  by_cases hlit : ∃ (j : ℕ) (b : Bool), φ[c][j]? = some (some b)
  · obtain ⟨j, b, hjb⟩ := hlit
    have hjc : j < φ[c].length := (List.getElem?_eq_some_iff.mp hjb).1
    have hjW : j < W := lt_of_lt_of_le hjc (hW _ hcl)
    have hocc : (W + 1 + c, b) ∈ occ φ W j := by
      refine mem_occ.mpr ⟨c, hc, rfl, ?_⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, hjb]
    -- an edge at the clause vertex
    have hcnt := countP_clause_block (X := j + 1) hQ0 (occ φ W j) (nodup_occ j)
    rw [ite_eq_left (List.mem_map.mpr ⟨_, hocc, rfl⟩)] at hcnt
    obtain ⟨x, hx, hxQ⟩ := List.countP_pos_iff.mp (by rw [← blk] at hcnt; omega :
      0 < (blk φ W j).countP fun e => e.2 = W + 1 + c)
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨hk₀, he₀⟩ := getElem_edges (φ := φ) hjW ha₀
    let P : Fin (inst φ W).2.1.length → Prop := fun k => ((edges φ W)[k.1]'k.2).2 = W + 1 + c
    have hP₀ : P (ed j a₀ hk₀) := by
      change ((edges φ W)[base φ W j + a₀]).2 = _
      rw [he₀]; simpa using hxQ
    have hclosed : ∀ t ∈ p.turns, ∀ e f, t.2 = s(e, f) → P e → P f := by
      intro t ht e f hts hPe
      have hT := isTransitionSystem_transitionSystem hp t.1
      have hs : s(e, f) ∈ p.transitionSystem t.1 :=
        (mem_transitionSystem_iff p _ _).mpr ⟨t, ht, rfl, hts⟩
      obtain ⟨e', f', hef, -, he', hf'⟩ := hT.1 _ hs
      have hinc : ((inst φ W).multigraph edgesValid).Inc t.1 e ∧
          ((inst φ W).multigraph edgesValid).Inc t.1 f := by
        rcases Sym2.eq_iff.mp hef with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ he', h2 ▸ hf'⟩
        · exact ⟨h1 ▸ hf', h2 ▸ he'⟩
      obtain ⟨hie, hif⟩ := hinc
      rw [inc_iff] at hie hif
      obtain ⟨je, hje, pe, hpe, hke, h1e, -⟩ := fst_getElem_edges (φ := φ) (W := W) e.2
      rcases hie with hie | hie
      · -- the turn is at the variable vertex of `e`
        have hv : t.1 = vx hje := Fin.ext (by rw [hie, h1e]; rfl)
        have hLe : ((edges φ W)[e.1]'e.2) = (blk φ W je)[pe] := by
          simp only [hke]; exact getElem_ed hje hpe _
        have hne0 : ((blk φ W je)[pe]).2 ≠ 0 := by
          rw [← hLe]; change ((edges φ W)[e.1]'e.2).2 = W + 1 + c at hPe; rw [hPe]; exact hQ0
        obtain ⟨Q, b', rest, hocc⟩ : ∃ Q b rest, occ φ W je = (Q, b) :: rest := by
          cases h : occ φ W je with
          | nil =>
            exfalso; apply hne0
            have : blk φ W je = [(je + 1, 0), (je + 1, 0)] := by simp [blk, h, block]
            simp only [this] at hpe ⊢
            obtain rfl | rfl : pe = 0 ∨ pe = 1 := by simp at hpe; omega
            all_goals rfl
          | cons q rest => exact ⟨q.1, q.2, rest, rfl⟩
        have hL : blk φ W je = chain (je + 1) b' ((Q, b') :: rest) := by
          simp [blk, hocc, block]
        have h0 : rel p hje 0 1 ↔ b' ≠ val p je := by
          simp only [val, hje, ↓reduceDIte, hocc]
          by_cases hr : rel p hje 0 1 <;> simp [hr]
        obtain ⟨t', ht', h', e1, e2, b'', hmem, hiff⟩ :=
          (consec_rel hp hzero hje).along_list hL rfl
            (fun q hq => fst_ne_zero_of_mem_occ (hocc ▸ hq)) h0 pe hpe hne0
        have hQe : ((blk φ W je)[pe]).2 = W + 1 + c := by
          rw [← hLe]; exact hPe
        rw [hQe, ← hocc] at hmem
        have hlit' := hlit_of je b'' hmem
        have hfalse : b'' ≠ val p je := by
          intro hb
          apply hns
          refine ⟨je, b'', hlit', ?_⟩
          simp [hje, hb]
        obtain ⟨ha, hb, hs'⟩ := hiff.mpr hfalse
        have hT' := isTransitionSystem_transitionSystem hp (vx hje)
        have hie' : ((inst φ W).multigraph edgesValid).Inc (vx hje) e :=
          (inc_var_iff hje e).mpr ⟨pe, hpe, hke⟩
        obtain ⟨s₀, -, huniq⟩ := hT'.2 _ hie'
        have hee : e = ed je pe (hke ▸ e.2) := Fin.ext hke
        have hm1 := huniq _ ⟨hv ▸ hs, Sym2.mem_mk_left _ _⟩
        have hm2 := huniq _ ⟨hs', by
          rcases ht' with rfl | rfl
          · rw [hee]; exact Sym2.mem_mk_left _ _
          · rw [hee]; exact Sym2.mem_mk_right _ _⟩
        have hf : f ∈ s(ed je t' ha, ed je (t' + 1) hb) := by
          rw [hm2.trans hm1.symm]; exact Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hf with rfl | rfl
        · change ((edges φ W)[base φ W je + t']).2 = _
          rw [getElem_ed hje (by omega) _, e1, hQe]
        · change ((edges φ W)[base φ W je + (t' + 1)]).2 = _
          rw [getElem_ed hje h' _, e2, hQe]
      · -- the turn is at the clause vertex
        obtain ⟨jf, hjf, pf, hpf, hkf, h1f, -⟩ := fst_getElem_edges (φ := φ) (W := W) f.2
        change ((edges φ W)[e.1]'e.2).2 = W + 1 + c at hPe
        change ((edges φ W)[f.1]'f.2).2 = W + 1 + c
        rcases hif with hif | hif
        · omega
        · omega
    obtain ⟨a₁, ha₁, ha₁e⟩ := List.mem_iff_getElem.mp (apex_mem_block (X := j + 1) (occ φ W j))
    obtain ⟨hk₁, he₁⟩ := getElem_edges (φ := φ) hjW ha₁
    have := all_of_turn_closed p hp P _ hP₀ hclosed (ed j a₁ hk₁)
    change ((edges φ W)[base φ W j + a₁]).2 = _ at this
    rw [he₁] at this
    change ((block (j + 1) (occ φ W j))[a₁]).2 = _ at this
    rw [ha₁e] at this
    exact hQ0 this.symm
  · -- the clause vertex is isolated, so the graph is not connected
    let q : Fin (inst φ W).1 := ⟨W + 1 + c, hQlt⟩
    let z : Fin (inst φ W).1 := ⟨0, by change 0 < W + 1 + φ.length; omega⟩
    have hqz : q ≠ z := fun h => hQ0 (congrArg Fin.val h)
    obtain ⟨w⟩ := hE.1.preconnected q z
    obtain ⟨y, hadj, -, -⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hqz w
    obtain ⟨k, hk⟩ := ((inst φ W).multigraph edgesValid).underlying_adj.mp hadj
    have hinc : ((inst φ W).multigraph edgesValid).Inc q k := by
      rw [EdgeIndexedMultigraph.Inc, hk]; exact Sym2.mem_mk_left _ _
    rw [inc_iff] at hinc
    obtain ⟨j', hj', p', hp', hkk, h1, h2⟩ := fst_getElem_edges (φ := φ) (W := W) k.2
    rcases hinc with hinc | hinc
    · simp only [q] at hinc; omega
    · rcases h2 with h2 | ⟨b, hb⟩
      · simp only [q] at hinc; omega
      · simp only [q] at hinc
        rw [← hinc] at hb
        exact hlit ⟨j', b, hlit_of j' b hb⟩

end Backward

/-! ### From a satisfying assignment to a zero-cost Eulerian circuit -/

section Forward

/- The partner of position `p` among `D` positions in cyclic order: in mode `A` the pairs are
`(2t, 2t + 1)`, otherwise they are `(2t + 1, 2t + 2)` and `(D - 1, 0)`. -/
private def tau (A : Bool) (D p : ℕ) : ℕ :=
  if A then (if p % 2 = 0 then p + 1 else p - 1)
  else if p = 0 then D - 1 else if p % 2 = 1 then (if p + 1 = D then 0 else p + 1) else p - 1

private theorem tau_spec (A : Bool) {D p : ℕ} (hD : Even D) (hD2 : 2 ≤ D) (hp : p < D) :
    tau A D p < D ∧ tau A D (tau A D p) = p ∧ tau A D p ≠ p ∧ CycAdj D p (tau A D p) := by
  obtain ⟨h, rfl⟩ := hD
  have hcases : (∃ t, p = 2 * t) ∨ ∃ t, p = 2 * t + 1 := by
    rcases Nat.even_or_odd p with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨t, by omega⟩
    · exact Or.inr ⟨t, ht⟩
  have ev : ∀ (A : Bool) (q r : ℕ), r < h + h → tau A (h + h) q = r →
      tau A (h + h) r = q → r ≠ q → CycAdj (h + h) q r →
      tau A (h + h) q < h + h ∧ tau A (h + h) (tau A (h + h) q) = q ∧ tau A (h + h) q ≠ q ∧
        CycAdj (h + h) q (tau A (h + h) q) := by
    intro A q r hr e1 e2 hne hc
    subst e1
    exact ⟨hr, e2, hne, hc⟩
  rcases hcases with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · cases A
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact ev false _ (h + h - 1) (by omega)
          (by simp only [tau]; split_ifs <;> first | omega | simp_all)
          (by simp only [tau]; split_ifs <;> first | omega | simp_all)
          (by omega) (by unfold CycAdj; omega)
      · exact ev false _ (2 * t - 1) (by omega)
          (by simp only [tau]; split_ifs <;> first | omega | simp_all)
          (by simp only [tau]; split_ifs <;> first | omega | simp_all)
          (by omega) (by unfold CycAdj; omega)
    · exact ev true _ (2 * t + 1) (by omega) (by simp only [tau]; split_ifs <;> omega)
        (by simp only [tau]; split_ifs <;> omega) (by omega) (by unfold CycAdj; omega)
  · cases A
    · rcases (by omega : 2 * t + 1 + 1 = h + h ∨ 2 * t + 1 + 1 < h + h) with he | he
      · exact ev false _ 0 (by omega) (by simp only [tau]; split_ifs <;> first | omega | simp_all)
          (by simp only [tau]; split_ifs <;> first | omega | simp_all)
          (by omega) (by unfold CycAdj; omega)
      · exact ev false _ (2 * t + 2) (by omega)
          (by simp only [tau]; split_ifs <;> first | omega | simp_all)
          (by simp only [tau]; split_ifs <;> first | omega | simp_all)
          (by omega) (by unfold CycAdj; omega)
    · exact ev true _ (2 * t) (by omega) (by simp only [tau]; split_ifs <;> omega)
        (by simp only [tau]; split_ifs <;> omega) (by omega) (by unfold CycAdj; omega)

private theorem consec_tau (A : Bool) {D : ℕ} (hD : Even D) (hD2 : 2 ≤ D) :
    Consec (fun p q => p < D ∧ q = tau A D p) D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p q ⟨hp, rfl⟩
    exact ⟨(tau_spec A hD hD2 hp).1, (tau_spec A hD hD2 hp).2.1.symm⟩
  · rintro p q q' ⟨-, rfl⟩ ⟨-, rfl⟩; rfl
  · intro p hp; exact ⟨_, hp, rfl⟩
  · rintro p q ⟨hp, rfl⟩ h1 h2
    have := (tau_spec A hD hD2 hp).2.2.2
    simp only [CycAdj] at this
    omega

private theorem card_filter_getElem {α : Type*} (P : α → Bool) :
    ∀ l : List α, (Finset.univ.filter fun k : Fin l.length => P (l[k.1]'k.2) = true).card =
      l.countP P
  | [] => rfl
  | a :: l => by
    change (Finset.univ.filter fun k : Fin (l.length + 1) =>
      P ((a :: l)[k.1]'(by simp; omega)) = true).card = _
    rw [Fin.card_filter_univ_succ', List.countP_cons]
    have := card_filter_getElem P l
    simp only [Fin.val_succ, List.getElem_cons_succ, Fin.val_zero, List.getElem_cons_zero] at this ⊢
    rw [this]
    split_ifs with h <;> simp [h, add_comm]

private theorem even_sum_of_even : ∀ l : List ℕ, (∀ x ∈ l, Even x) → Even l.sum
  | [] => fun _ => ⟨0, rfl⟩
  | x :: l => fun h => by
    rw [List.sum_cons]
    exact (h x (by simp)).add (even_sum_of_even l fun y hy => h y (by simp [hy]))

variable {φ W}

private theorem length_blk_two_le (j : ℕ) : 2 ≤ (blk φ W j).length := by
  unfold blk
  cases occ φ W j with
  | nil => simp [block]
  | cons q rest =>
    obtain ⟨Q, b⟩ := q
    have := length_chain_ge (j + 1) b Q b rest
    simp only [block]
    omega

/- The number of edges at the apex or at a clause vertex is even. -/
private theorem even_countP_snd {y : ℕ} (hy : y = 0 ∨ W < y) :
    Even ((edges φ W).countP fun e => e.2 = y) := by
  rw [edges, List.countP_flatMap]
  apply even_sum_of_even
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  change Even ((block (j + 1) (occ φ W j)).countP fun e => e.2 = y)
  rcases hy with rfl | hy
  · exact even_countP_apex_block _ fun q hq => fst_ne_zero_of_mem_occ hq
  · rw [countP_clause_block (by omega) _ (nodup_occ j)]
    split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

/- No edge ends at a variable vertex as its second endpoint. -/
private theorem snd_ne_var {k : ℕ} (hk : k < (edges φ W).length) {j : ℕ} (hj : j < W) :
    ((edges φ W)[k]).2 ≠ j + 1 := by
  obtain ⟨j', -, p', -, -, -, h2⟩ := fst_getElem_edges (φ := φ) (W := W) hk
  rcases h2 with h2 | ⟨b, hb⟩
  · omega
  · obtain ⟨c, -, hc, -⟩ := mem_occ.mp hb
    omega

private theorem countP_fst_var {j : ℕ} (hj : j < W) :
    (edges φ W).countP (fun e => e.1 = j + 1) = (blk φ W j).length := by
  rw [edges, List.countP_flatMap]
  have : ∀ i ∈ List.range W, (List.countP (fun e => decide (e.1 = j + 1)) ∘ blk φ W) i =
      if i = j then (blk φ W j).length else 0 := by
    intro i _
    simp only [Function.comp_apply]
    split_ifs with hij
    · subst hij
      exact List.countP_eq_length.mpr fun e he => by simp [(mem_blk he).1]
    · exact List.countP_eq_zero.mpr fun e he => by simp [(mem_blk he).1, hij]
  rw [List.map_congr_left this]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_ite_eq']
  simp [hj]

/- Every vertex of the instance has even degree. -/
private theorem even_degree (v : Fin (inst φ W).1) :
    Even (((inst φ W).multigraph edgesValid).degree v) := by
  classical
  rw [← EdgeIndexedMultigraph.filter_inc_card]
  have hcard : (Finset.univ.filter fun e => ((inst φ W).multigraph edgesValid).Inc v e).card =
      (edges φ W).countP (fun e => e.1 = v.1 ∨ e.2 = v.1) := by
    rw [← card_filter_getElem]
    congr 1
    apply Finset.filter_congr
    intro k _
    rw [inc_iff, decide_eq_true_eq]
    exact or_congr eq_comm eq_comm
  rw [hcard]
  rcases (by omega : v.1 = 0 ∨ (1 ≤ v.1 ∧ v.1 ≤ W) ∨ W < v.1) with hv | ⟨h1, h2⟩ | hv
  · have : (edges φ W).countP (fun e => e.1 = v.1 ∨ e.2 = v.1) =
        (edges φ W).countP (fun e => e.2 = v.1) := by
      apply List.countP_congr
      intro e he
      obtain ⟨j, -, hej⟩ := mem_edges.mp he
      have := (mem_blk hej).1
      simp only [decide_eq_true_eq]
      omega
    rw [this]; exact even_countP_snd (Or.inl hv)
  · have hj : v.1 - 1 < W := by omega
    have : (edges φ W).countP (fun e => e.1 = v.1 ∨ e.2 = v.1) =
        (edges φ W).countP (fun e => e.1 = v.1 - 1 + 1) := by
      apply List.countP_congr
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      have := snd_ne_var (φ := φ) hk hj
      simp only [decide_eq_true_eq]
      omega
    rw [this, countP_fst_var hj]
    exact even_length_block _
  · have : (edges φ W).countP (fun e => e.1 = v.1 ∨ e.2 = v.1) =
        (edges φ W).countP (fun e => e.2 = v.1) := by
      apply List.countP_congr
      intro e he
      obtain ⟨j, hj, hej⟩ := mem_edges.mp he
      have := (mem_blk hej).1
      simp only [decide_eq_true_eq]
      omega
    rw [this]; exact even_countP_snd (Or.inr hv)

private theorem adj_of_getElem {k : ℕ} (hk : k < (edges φ W).length)
    (u v : Fin (inst φ W).1) (hu : u.1 = ((edges φ W)[k]).1) (hv : v.1 = ((edges φ W)[k]).2) :
    ((inst φ W).multigraph edgesValid).underlying.Adj u v := by
  rw [EdgeIndexedMultigraph.underlying_adj]
  refine ⟨⟨k, hk⟩, ?_⟩
  simp only [TurningCostInstance.multigraph, List.get_eq_getElem]
  congr 1 <;> apply Fin.ext <;> simp [hu, hv]

/- The edges at a clause vertex. -/
private theorem exists_clause_edge {j c : ℕ} {b : Bool}
    (hocc : (W + 1 + c, b) ∈ occ φ W j) :
    ∃ p, ∃ hp : p < (blk φ W j).length, ((blk φ W j)[p]).2 = W + 1 + c := by
  have hcnt := countP_clause_block (X := j + 1) (show W + 1 + c ≠ 0 by omega) (occ φ W j)
    (nodup_occ j)
  rw [ite_eq_left (List.mem_map.mpr ⟨_, hocc, rfl⟩)] at hcnt
  obtain ⟨x, hx, hxQ⟩ := List.countP_pos_iff.mp (by
    change 0 < (block (j + 1) (occ φ W j)).countP _; omega :
      0 < (blk φ W j).countP fun e => e.2 = W + 1 + c)
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨p, hp, by simpa using hxQ⟩

/- When every clause has a literal on the first `W` variables, the instance graph is
connected. -/
private theorem connected (hlit : ∀ c, c < φ.length → ∃ j < W, ∃ b : Bool,
      (W + 1 + c, b) ∈ occ φ W j) :
    ((inst φ W).multigraph edgesValid).underlying.Connected := by
  set G := ((inst φ W).multigraph edgesValid).underlying
  let z : Fin (inst φ W).1 := ⟨0, by change 0 < W + 1 + φ.length; omega⟩
  have hvar : ∀ j (hj : j < W),
      G.Reachable ⟨j + 1, by change j + 1 < W + 1 + φ.length; omega⟩ z := by
    intro j hj
    obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp (apex_mem_block (X := j + 1) (occ φ W j))
    obtain ⟨hk, he⟩ := getElem_edges (φ := φ) hj hp
    apply SimpleGraph.Adj.reachable
    apply adj_of_getElem hk
    · rw [he]; change j + 1 = ((block (j + 1) (occ φ W j))[p]).1; rw [hpe]
    · rw [he]; change 0 = ((block (j + 1) (occ φ W j))[p]).2; rw [hpe]
  have hall : ∀ v, G.Reachable v z := by
    intro v
    rcases (by omega : v.1 = 0 ∨ (1 ≤ v.1 ∧ v.1 ≤ W) ∨ W < v.1) with hv | ⟨h1, h2⟩ | hv
    · have : v = z := Fin.ext hv
      rw [this]
    · have := hvar (v.1 - 1) (by omega)
      have hv' : v = ⟨v.1 - 1 + 1, by change v.1 - 1 + 1 < W + 1 + φ.length; omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hv']; exact this
    · have hc : v.1 - (W + 1) < φ.length := by
        have := v.2; change v.1 < W + 1 + φ.length at this; omega
      obtain ⟨j, hj, b, hocc⟩ := hlit _ hc
      rw [show W + 1 + (v.1 - (W + 1)) = v.1 by omega] at hocc
      have hocc' : (W + 1 + (v.1 - (W + 1)), b) ∈ occ φ W j := by
        rw [show W + 1 + (v.1 - (W + 1)) = v.1 by omega]; exact hocc
      obtain ⟨p, hp, hpQ⟩ := exists_clause_edge hocc'
      obtain ⟨hk, he⟩ := getElem_edges (φ := φ) hj hp
      have hadj := adj_of_getElem hk ⟨j + 1, by change j + 1 < W + 1 + φ.length; omega⟩ v
        (by rw [he]; exact ((mem_blk (List.getElem_mem hp)).1).symm) (by rw [he, hpQ]; omega)
      exact hadj.symm.reachable.trans (hvar j hj)
  have : Nonempty (Fin (inst φ W).1) := ⟨z⟩
  exact ⟨fun u v => (hall u).trans (hall v).symm⟩

/-! #### Splitting the variable vertices along the chosen pairings -/

private theorem exists_dec (k : Fin (inst φ W).2.1.length) :
    ∃ jp : ℕ × ℕ, jp.1 < W ∧ jp.2 < (blk φ W jp.1).length ∧ k.1 = base φ W jp.1 + jp.2 := by
  obtain ⟨j, hj, p, hp, hk⟩ := exists_pos (φ := φ) (W := W) k.2
  exact ⟨(j, p), hj, hp, hk⟩

/- The block and the position in it of an edge. -/
private noncomputable def dec (k : Fin (inst φ W).2.1.length) : ℕ × ℕ := (exists_dec k).choose

private theorem dec_spec (k : Fin (inst φ W).2.1.length) :
    (dec k).1 < W ∧ (dec k).2 < (blk φ W (dec k).1).length ∧ k.1 = base φ W (dec k).1 + (dec k).2 :=
  (exists_dec k).choose_spec

private theorem dec_eq {k : Fin (inst φ W).2.1.length} {j p : ℕ} (hp : p < (blk φ W j).length)
    (hk : k.1 = base φ W j + p) : dec k = (j, p) := by
  obtain ⟨-, hp', hk'⟩ := dec_spec k
  obtain ⟨h1, h2⟩ := pos_inj hp' hp (hk'.symm.trans hk)
  exact Prod.ext h1 h2

/- The mode of variable `j` for the value `v`: mode `A` (pairs `(2t, 2t + 1)`) exactly when the
first occurrence of the variable is a false literal. -/
private def mode (v : ℕ → Bool) (j : ℕ) : Bool :=
  match occ φ W j with
  | [] => true
  | (_, b) :: _ => b != v j

private theorem tau_lt_blk (v : ℕ → Bool) {j p : ℕ} (hp : p < (blk φ W j).length) :
    tau (mode (φ := φ) (W := W) v j) (blk φ W j).length p < (blk φ W j).length :=
  (tau_spec _ (even_length_block _) (length_blk_two_le j) hp).1

/- The partner of an edge under the chosen pairings. -/
private noncomputable def sig (v : ℕ → Bool) (k : Fin (inst φ W).2.1.length) :
    Fin (inst φ W).2.1.length :=
  ⟨base φ W (dec k).1 + tau (mode (φ := φ) (W := W) v (dec k).1) (blk φ W (dec k).1).length
      (dec k).2,
    (getElem_edges (φ := φ) (dec_spec k).1 (tau_lt_blk v (dec_spec k).2.1)).1⟩

private theorem dec_sig (v : ℕ → Bool) (k : Fin (inst φ W).2.1.length) :
    dec (sig v k) = ((dec k).1, tau (mode (φ := φ) (W := W) v (dec k).1)
      (blk φ W (dec k).1).length (dec k).2) :=
  dec_eq (tau_lt_blk v (dec_spec k).2.1) rfl

private theorem sig_sig (v : ℕ → Bool) (k : Fin (inst φ W).2.1.length) : sig v (sig v k) = k := by
  apply Fin.ext
  obtain ⟨hj, hp, hk⟩ := dec_spec k
  change base φ W (dec (sig v k)).1 + _ = _
  rw [dec_sig, hk]
  congr 1
  exact (tau_spec _ (even_length_block _) (length_blk_two_le _) hp).2.1

private theorem val_sig (v : ℕ → Bool) (k : Fin (inst φ W).2.1.length) :
    (sig v k).1 = base φ W (dec k).1 +
      tau (mode (φ := φ) (W := W) v (dec k).1) (blk φ W (dec k).1).length (dec k).2 := rfl

private theorem getElem_edges_eq {k : ℕ} (hk : k < (edges φ W).length) {j p : ℕ} (hj : j < W)
    (hp : p < (blk φ W j).length) (h : k = base φ W j + p) : (edges φ W)[k] = (blk φ W j)[p] := by
  subst h; exact getElem_ed hj hp hk

private theorem sig_ne (v : ℕ → Bool) (k : Fin (inst φ W).2.1.length) : sig v k ≠ k := by
  intro h
  obtain ⟨hj, hp, hk⟩ := dec_spec k
  have := congrArg Fin.val h
  rw [val_sig, hk] at this
  exact (tau_spec (mode (φ := φ) (W := W) v (dec k).1) (D := (blk φ W (dec k).1).length)
    (even_length_block _) (length_blk_two_le _) hp).2.2.1 (by omega)

private theorem fst_sig (v : ℕ → Bool) (k : Fin (inst φ W).2.1.length) :
    ((edges φ W)[(sig v k).1]'(sig v k).2).1 = ((edges φ W)[k.1]'k.2).1 := by
  obtain ⟨hj, hp, hk⟩ := dec_spec k
  rw [getElem_edges_eq _ hj hp hk, getElem_edges_eq _ hj (tau_lt_blk v hp) (val_sig v k),
    (mem_blk (List.getElem_mem _)).1, (mem_blk (List.getElem_mem _)).1]

/- The second endpoint of an edge, as a vertex. -/
private def sndV (k : Fin (inst φ W).2.1.length) : Fin (inst φ W).1 :=
  ⟨((edges φ W)[k.1]'k.2).2, (edgesValid _ (List.getElem_mem k.2)).2.1⟩

/- The first endpoint of an edge, as a vertex. -/
private def fstV (k : Fin (inst φ W).2.1.length) : Fin (inst φ W).1 :=
  ⟨((edges φ W)[k.1]'k.2).1, (edgesValid _ (List.getElem_mem k.2)).1⟩

/- The instance graph with every variable vertex split into one vertex per chosen pair: the
edge `k` joins the vertex of its pair to its second endpoint. -/
private noncomputable def split (v : ℕ → Bool) :
    EdgeIndexedMultigraph (Fin (inst φ W).1 ⊕ Fin (inst φ W).2.1.length)
      (Fin (inst φ W).2.1.length) where
  ends k := s(Sum.inr (min k (sig v k)), Sum.inl (sndV k))
  loopless k x h := by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sum.inr_ne_inl (h1.trans h2.symm)
    · exact Sum.inr_ne_inl (h1.trans h2.symm)

/- Merging the split vertices back. -/
private def merge : Fin (inst φ W).1 ⊕ Fin (inst φ W).2.1.length → Fin (inst φ W).1 :=
  Sum.elim id fstV

private theorem ends_merge (v : ℕ → Bool) (k : Fin (inst φ W).2.1.length) :
    ((inst φ W).multigraph edgesValid).ends k = ((split v).ends k).map merge := by
  change _ = s(fstV (min k (sig v k)), sndV k)
  have : fstV (min k (sig v k)) = fstV k := by
    rcases min_choice k (sig v k) with h | h <;> rw [h]
    apply Fin.ext; exact fst_sig v k
  rw [this]
  rfl

private theorem inc_split_inr (v : ℕ → Bool) (r k : Fin (inst φ W).2.1.length) :
    (split v).Inc (Sum.inr r) k ↔ min k (sig v k) = r := by
  rw [EdgeIndexedMultigraph.inc_iff]
  change Sum.inr r ∈ s(Sum.inr (min k (sig v k)), Sum.inl (sndV k)) ↔ _
  rw [Sym2.mem_iff]
  simp only [Sum.inr.injEq, reduceCtorEq, or_false]
  exact eq_comm

private theorem inc_split_inl (v : ℕ → Bool) (y : Fin (inst φ W).1)
    (k : Fin (inst φ W).2.1.length) : (split v).Inc (Sum.inl y) k ↔ sndV k = y := by
  rw [EdgeIndexedMultigraph.inc_iff]
  change Sum.inl y ∈ s(Sum.inr (min k (sig v k)), Sum.inl (sndV k)) ↔ _
  rw [Sym2.mem_iff]
  simp only [reduceCtorEq, Sum.inl.injEq, false_or]
  exact eq_comm

private theorem min_sig_iff (v : ℕ → Bool) (r k : Fin (inst φ W).2.1.length) :
    min k (sig v k) = r ↔ (k = r ∨ k = sig v r) ∧ r < sig v r := by
  constructor
  · intro h
    rcases min_choice k (sig v k) with hm | hm
    · rw [hm] at h; subst h
      have hle : k ≤ sig v k := min_eq_left_iff.mp hm
      exact ⟨Or.inl rfl, lt_of_le_of_ne hle (sig_ne v k).symm⟩
    · rw [hm] at h; subst h
      have hle : sig v k ≤ k := min_eq_right_iff.mp hm
      rw [sig_sig]
      exact ⟨Or.inr rfl, lt_of_le_of_ne hle (sig_ne v k)⟩
  · rintro ⟨rfl | rfl, hlt⟩
    · exact min_eq_left hlt.le
    · rw [sig_sig]; exact min_eq_right hlt.le

private theorem even_degree_split (v : ℕ → Bool)
    (x : Fin (inst φ W).1 ⊕ Fin (inst φ W).2.1.length) : Even ((split v).degree x) := by
  classical
  rw [← EdgeIndexedMultigraph.filter_inc_card]
  cases x with
  | inr r =>
    by_cases hr : r < sig v r
    · have : (Finset.univ.filter fun k => (split v).Inc (Sum.inr r) k) = {r, sig v r} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [inc_split_inr, min_sig_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, hr⟩⟩
      rw [this, Finset.card_pair (sig_ne v r).symm]
      exact ⟨1, rfl⟩
    · have : (Finset.univ.filter fun k => (split v).Inc (Sum.inr r) k) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [inc_split_inr, min_sig_iff]
        simp only [Finset.notMem_empty, iff_false, not_and]
        exact fun _ => hr
      rw [this]
      exact ⟨0, rfl⟩
  | inl y =>
    have hcard : (Finset.univ.filter fun k => (split v).Inc (Sum.inl y) k).card =
        (edges φ W).countP (fun e => e.2 = y.1) := by
      rw [← card_filter_getElem]
      congr 1
      apply Finset.filter_congr
      intro k _
      rw [inc_split_inl, decide_eq_true_eq]
      exact Fin.ext_iff
    rw [hcard]
    rcases (by omega : y.1 = 0 ∨ (1 ≤ y.1 ∧ y.1 ≤ W) ∨ W < y.1) with hy | ⟨h1, h2⟩ | hy
    · exact even_countP_snd (Or.inl hy)
    · rw [List.countP_eq_zero.mpr]
      · exact ⟨0, rfl⟩
      · intro e he
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
        have := snd_ne_var (φ := φ) hk (j := y.1 - 1) (by omega)
        simp only [decide_eq_true_eq]
        omega
    · exact even_countP_snd (Or.inr hy)

private theorem adj_split (v : ℕ → Bool) (k : Fin (inst φ W).2.1.length) :
    (split v).underlying.Adj (Sum.inr (min k (sig v k))) (Sum.inl (sndV k)) :=
  (split v).underlying_adj.mpr ⟨k, rfl⟩

/- With the pairings of a satisfying assignment, every second endpoint of an edge reaches the
apex in the split graph. -/
private theorem reach_split {a : List Bool} (ha : Cslib.Complexity.DenseSAT.cnfSat φ a)
    (hW : ∀ c ∈ φ, c.length ≤ W) (k : Fin (inst φ W).2.1.length) :
    (split (fun j => a.getD j false)).underlying.Reachable (Sum.inl (sndV k))
      (Sum.inl ⟨0, by change 0 < W + 1 + φ.length; omega⟩) := by
  set v : ℕ → Bool := fun j => a.getD j false with hv
  obtain ⟨j, hj, p, hp, hk, h1, h2⟩ := fst_getElem_edges (φ := φ) (W := W) k.2
  rcases h2 with h2 | ⟨b, hb⟩
  · have : sndV k = ⟨0, by change 0 < W + 1 + φ.length; omega⟩ := Fin.ext h2
    rw [this]
  obtain ⟨c, hc, hQ, -⟩ := mem_occ.mp hb
  obtain ⟨j', b', hlit, hval⟩ := ha _ (List.getElem_mem hc)
  have hj'c : j' < φ[c].length := (List.getElem?_eq_some_iff.mp hlit).1
  have hj' : j' < W := lt_of_lt_of_le hj'c (hW _ (List.getElem_mem hc))
  have hget : (φ.getD c []).getD j' none = some b' := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, hlit]
  have hocc : (W + 1 + c, b') ∈ occ φ W j' := mem_occ.mpr ⟨c, hc, rfl, hget⟩
  have hvj : v j' = b' := by
    simp only [hv, List.getD_eq_getElem?_getD, hval, Option.getD_some]
  obtain ⟨Q₀, b₀, rest, hocc0⟩ : ∃ Q b rest, occ φ W j' = (Q, b) :: rest := by
    cases h : occ φ W j' with
    | nil => rw [h] at hocc; simp at hocc
    | cons q rest => exact ⟨q.1, q.2, rest, rfl⟩
  have hL : blk φ W j' = chain (j' + 1) b₀ ((Q₀, b₀) :: rest) := by
    simp [blk, hocc0, block]
  have hlen3 : 3 ≤ (blk φ W j').length := by rw [hL]; exact length_chain_ge _ _ _ _ _
  have hR := consec_tau (mode (φ := φ) (W := W) v j') (D := (blk φ W j').length)
    (even_length_block (X := j' + 1) _) (length_blk_two_le (φ := φ) (W := W) j')
  have hmode : mode (φ := φ) (W := W) v j' = (b₀ != v j') := by simp [mode, hocc0]
  have h0 : (0 < (blk φ W j').length ∧ 1 = tau (mode (φ := φ) (W := W) v j')
      (blk φ W j').length 0) ↔ b₀ ≠ v j' := by
    rw [hmode]
    cases hb0 : (b₀ != v j')
    · have : b₀ = v j' := by simpa using hb0
      simp only [tau, Bool.false_eq_true, ↓reduceIte, this, ne_eq, not_true_eq_false, iff_false,
        not_and]
      omega
    · have : b₀ ≠ v j' := by simpa using hb0
      simp only [tau, ↓reduceIte, Nat.zero_mod, zero_add, this, ne_eq, not_false_eq_true,
        iff_true, and_true]
      omega
  obtain ⟨pc, hpc, hpcQ⟩ := exists_clause_edge hocc
  obtain ⟨t', ht', h', e1, e2, b'', hmem, hiff⟩ := hR.along_list hL rfl
    (fun q hq => fst_ne_zero_of_mem_occ (hocc0 ▸ hq)) h0 pc hpc (by rw [hpcQ]; omega)
  rw [hpcQ, ← hocc0] at hmem
  have hbb : b'' = b' := by
    obtain ⟨c', hc', hQ', hg⟩ := mem_occ.mp hmem
    have : c' = c := by omega
    subst this
    rw [hget] at hg
    exact (Option.some.inj hg).symm
  subst hbb
  have hnot : ¬(t' < (blk φ W j').length ∧
      t' + 1 = tau (mode (φ := φ) (W := W) v j') (blk φ W j').length t') := by
    rw [hiff, hvj]; simp
  obtain ⟨h2', hz⟩ := after_petal_list hL (fun q hq => fst_ne_zero_of_mem_occ (hocc0 ▸ hq)) t' h'
    (by rw [e1, hpcQ]; omega) (by rw [e2, e1])
  have hspec := tau_spec (mode (φ := φ) (W := W) v j') (D := (blk φ W j').length)
    (even_length_block _) (length_blk_two_le _) (p := t' + 1) h'
  have htau : tau (mode (φ := φ) (W := W) v j') (blk φ W j').length (t' + 1) = t' + 2 := by
    rcases hR.cons (t' + 1) _ ⟨h', rfl⟩ (by omega) (by omega) with h | h
    · exact h
    · exfalso; apply hnot
      refine ⟨by omega, ?_⟩
      have := hspec.2.1
      rw [show tau (mode (φ := φ) (W := W) v j') (blk φ W j').length (t' + 1) = t' by omega]
        at this
      exact this.symm
  obtain ⟨hk1, -⟩ := getElem_edges (φ := φ) hj' h'
  obtain ⟨hk2, -⟩ := getElem_edges (φ := φ) hj' h2'
  let k1 : Fin (inst φ W).2.1.length := ⟨base φ W j' + (t' + 1), hk1⟩
  let k2 : Fin (inst φ W).2.1.length := ⟨base φ W j' + (t' + 2), hk2⟩
  have hsig : sig v k1 = k2 := by
    apply Fin.ext
    rw [val_sig, dec_eq (k := k1) h' rfl]
    simp only [k2, htau]
  have hs1 : sndV k1 = sndV k := by
    apply Fin.ext
    change ((edges φ W)[base φ W j' + (t' + 1)]).2 = ((edges φ W)[k.1]'k.2).2
    rw [getElem_ed hj' h' hk1, e2, hpcQ]
    exact hQ.symm
  have hs2 : sndV k2 = ⟨0, by change 0 < W + 1 + φ.length; omega⟩ := by
    apply Fin.ext
    change ((edges φ W)[base φ W j' + (t' + 2)]).2 = 0
    rw [getElem_ed hj' h2' hk2, hz]
  have a1 := adj_split v k1
  have a2 := adj_split v k2
  rw [hsig, hs1] at a1
  rw [show sig v k2 = k1 by rw [← hsig, sig_sig], min_comm, hs2] at a2
  exact a1.symm.reachable.trans a2.reachable

private theorem snd_cases (k : Fin (inst φ W).2.1.length) :
    (sndV k).1 = 0 ∨ W < (sndV k).1 := by
  obtain ⟨j, -, p, -, -, -, h2⟩ := fst_getElem_edges (φ := φ) (W := W) k.2
  rcases h2 with h2 | ⟨b, hb⟩
  · exact Or.inl h2
  · obtain ⟨c, -, hc, -⟩ := mem_occ.mp hb
    right; change W < ((edges φ W)[k.1]'k.2).2; omega

private theorem isYes_of_sat (hW : ∀ c ∈ φ, c.length ≤ W) (hW0 : 0 < W) {a : List Bool}
    (ha : Cslib.Complexity.DenseSAT.cnfSat φ a) : (inst φ W).IsYes := by
  classical
  set v : ℕ → Bool := fun j => a.getD j false with hv
  have hlit : ∀ c, c < φ.length → ∃ j < W, ∃ b : Bool, (W + 1 + c, b) ∈ occ φ W j := by
    intro c hc
    obtain ⟨j, b, hjb, -⟩ := ha _ (List.getElem_mem hc)
    have hjc : j < φ[c].length := (List.getElem?_eq_some_iff.mp hjb).1
    refine ⟨j, lt_of_lt_of_le hjc (hW _ (List.getElem_mem hc)), b, mem_occ.mpr ⟨c, hc, rfl, ?_⟩⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, hjb]
  refine ⟨wellFormed, ⟨connected hlit, even_degree⟩, ?_⟩
  let z : Fin (inst φ W).1 := ⟨0, by change 0 < W + 1 + φ.length; omega⟩
  set H := split (φ := φ) (W := W) v with hH
  have hreach : ∀ x ∈ H.underlying.support, H.underlying.Reachable x (Sum.inl z) := by
    intro x hx
    obtain ⟨y, hxy⟩ := H.underlying.mem_support.mp hx
    obtain ⟨k, hk⟩ := H.underlying_adj.mp hxy
    have hr := reach_split ha hW k
    have hx' : x = Sum.inr (min k (sig v k)) ∨ x = Sum.inl (sndV k) := by
      have : x ∈ H.ends k := by rw [hk]; exact Sym2.mem_mk_left _ _
      exact Sym2.mem_iff.mp this
    rcases hx' with rfl | rfl
    · exact (adj_split v k).reachable.trans hr
    · exact hr
  have hz : Sum.inl z ∈ H.underlying.support := by
    obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp (apex_mem_block (X := 0 + 1) (occ φ W 0))
    obtain ⟨hk, -⟩ := getElem_edges (φ := φ) hW0 hp
    let k : Fin (inst φ W).2.1.length := ⟨base φ W 0 + p, hk⟩
    have hs : sndV k = z := by
      apply Fin.ext
      change ((edges φ W)[base φ W 0 + p]).2 = 0
      rw [getElem_ed hW0 hp hk]
      change ((block (0 + 1) (occ φ W 0))[p]).2 = 0
      rw [hpe]
    have := adj_split v k
    rw [hs] at this
    exact H.underlying.mem_support.mpr ⟨_, this.symm⟩
  have hconn : (H.underlying.induce H.underlying.support).Connected := by
    have : Nonempty H.underlying.support := ⟨⟨_, hz⟩⟩
    refine ⟨fun x y => ?_⟩
    exact SimpleGraph.Reachable.induce_support ((hreach x.1 x.2).trans (hreach y.1 y.2).symm)
      x.2 y.2
  obtain ⟨u, q, hq⟩ := H.exists_indexedEulerian_connectedSupport hconn (even_degree_split v)
  refine ⟨merge u, mapV merge (ends_merge v) q, ?_, ?_⟩
  · refine ⟨?_, fun e => ?_⟩
    · change (mapV merge (ends_merge v) q).edges.Nodup
      rw [edges_mapV]; exact hq.1
    · rw [edges_mapV]; exact hq.2 e
  · have hzero : ∀ t ∈ q.turns, (inst φ W).costs (merge t.1) t.2 = 0 := by
      intro t ht
      have hT := isTransitionSystem_transitionSystem hq t.1
      have hs : t.2 ∈ q.transitionSystem t.1 :=
        (mem_transitionSystem_iff q _ _).mpr ⟨t, ht, rfl, rfl⟩
      obtain ⟨e, f, hef, hne, he, hf⟩ := hT.1 _ hs
      rw [hef]
      obtain ⟨x, s₀⟩ := t
      simp only at he hf ⊢
      cases x with
      | inr r =>
        rw [inc_split_inr, min_sig_iff] at he hf
        have hpair : s(e, f) = s(r, sig v r) := by
          rcases he.1 with rfl | rfl <;> rcases hf.1 with rfl | rfl
          · exact absurd rfl hne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne
        rw [hpair, costs_mk]
        obtain ⟨hj, hp, hk⟩ := dec_spec r
        have h1 : (merge (Sum.inr r : Fin (inst φ W).1 ⊕ Fin (inst φ W).2.1.length)).1 =
            (dec r).1 + 1 := by
          change ((edges φ W)[r.1]'r.2).1 = _
          rw [getElem_edges_eq _ hj hp hk]; exact (mem_blk (List.getElem_mem _)).1
        rw [h1, show (r : ℕ) = base φ W (dec r).1 + (dec r).2 from hk,
          show ((sig v r : Fin _) : ℕ) = base φ W (dec r).1 + _ from val_sig v r]
        exact (pairCost_var hj hp (tau_lt_blk v hp)).mpr (Or.inr
          (tau_spec _ (D := (blk φ W (dec r).1).length) (even_length_block _)
            (length_blk_two_le _) hp).2.2.2)
      | inl y =>
        rw [inc_split_inl] at he
        rw [costs_mk]
        apply pairCost_of_not_var
        rw [← he]
        exact snd_cases e
    have hcost : (mapV merge (ends_merge v) q).turningCost (inst φ W).costs = 0 := by
      unfold IndexedWalk.turningCost
      rw [turns_mapV, List.map_map]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact hzero t ht
    rw [hcost]
    exact zero_le

end Forward

/-! ### Correctness -/

/- **The flower instance of a dense formula is a zero-cost yes-instance exactly when the formula
is satisfiable.** Let $\varphi$ be a dense CNF formula and $W \ge 1$ a bound on the lengths of
its clauses. The instance `inst φ W` has 0/1 turning costs and bound $0$, and it has a
zero-cost Eulerian circuit exactly when some finite bit sequence satisfies $\varphi$. -/
theorem isZeroOne_and_isYes_inst_iff (hW : ∀ c ∈ φ, c.length ≤ W) (hW0 : 0 < W) :
    ((inst φ W).IsZeroOne ∧ (inst φ W).IsYes) ↔ ∃ a, Cslib.Complexity.DenseSAT.cnfSat φ a := by
  constructor
  · rintro ⟨-, h⟩
    exact sat_of_isYes hW h
  · rintro ⟨a, ha⟩
    exact ⟨isZeroOne, isYes_of_sat hW hW0 ha⟩

end SatReduction

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
