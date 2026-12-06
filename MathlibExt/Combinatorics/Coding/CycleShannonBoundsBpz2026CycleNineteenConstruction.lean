/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ShannonBounds/BaseC19Data.lean` (shannon-capacity-lean,
https://github.com/spectra-research/shannon-capacity-lean, revision
aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65): the 7666-word base code, the 7666-word auxiliary
set and the two private pairs, re-encoded here with permuted coordinates as `dataCore`,
`dataNeutral`, `activeWords` and `portData`.
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/

module

public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyOneConstruction
import Mathlib.Data.List.GetD

/-!
# A code for the nineteen-cycle in length 16384

The dimension-four starting tuple has profile `(7666, 2, 7666, 7661)`: a base code of 7666
words, two of which are the parents of private pairs, and an auxiliary independent set of
7666 words, five of which are confusable with a pair endpoint. Squaring this tuple twelve
times under the valid-tuple product yields an independent code in length `4 · 2 ^ 12 = 16384`
whose size is exactly the code coordinate of the resulting `4096`-block profile.

A valid tuple is recorded together with its profile, and the product of two valid tuples,
whose words are concatenations, has the BPZ product of their profiles. The product uses every
condition of a valid tuple, in both factors: the core words are pairwise not confusable, no
core word is confusable with a pair endpoint, and the auxiliary words are pairwise not
confusable. Auxiliary vertices are marked neutral or assigned one label: a neutral vertex is
confusable with no pair endpoint, and a pair endpoint confusable with a labelled vertex carries
its label. Of the conditions between endpoints of distinct pairs, a valid tuple only requires
that endpoints carrying the same label are not confusable, and that the endpoints chosen for
the code are not confusable.

The base code without the parents and the auxiliary set without the five
labelled words are stored as `19 × 19 × 19` grids: the cell with indices `x`, `y`, `z` lists the
digits `t` of the words `t + 19z + 361y + 6859x`. Every cell is `[0, 2]`, `[1, 18]` or a single
digit, so each row of 19 cells is recorded as one natural number in base 19. The kernel checks
independence by comparing each cell of a grid with the 27 cells obtained by shifting its three
indices by `-1`, `0` or `1`. It also checks that no word of the core grid is confusable with
a pair endpoint, and that no word of the neutral grid is confusable with a pair endpoint or a
labelled word, by inspecting the 27 cells next to that endpoint or labelled word.

## Main results

* `bpzC19Pi1`, `bpzC19Pi4096`: the one-block and `4096`-block nineteen-cycle profiles.
* `bpz2026CycleNineteenConstruction`: an independent code in length 16384 modulo 19 with
  exactly `bpzC19Pi4096.code.toNat` words.

## References

* Pjotr Buys, Sven Polak and Jeroen Zuiddam, *Lean-verified lower bounds for the Shannon
  capacity of odd cycles*, arXiv:2607.29681v1 (2026), nineteen-cycle construction in
  dimension 16384; the data of the starting tuple is from the authors' Lean repository
  https://github.com/spectra-research/shannon-capacity-lean, revision
  aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65, `ShannonBounds/BaseC19Data.lean`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode

/-- **Buys–Polak–Zuiddam one-block profile for the 19-cycle.** This is the Buys–Polak–Zuiddam
(BPZ) profile whose code, pairs, auxiliary and neutral coordinates are $7666$, $2$, $7666$
and $7661$.

Only these four integers are recorded, not BPZ's four-dimensional construction behind them.

Source: BPZ, arXiv:2607.29681, nineteen-cycle construction. -/
def bpzC19Pi1 : BPZProfile := ⟨7666, 2, 7666, 7661⟩
/-- **Buys–Polak–Zuiddam 4096-block profile for the 19-cycle.** Let $p_0$ be the one-block
19-cycle profile, whose code, pairs, auxiliary and neutral coordinates are $7666$, $2$,
$7666$ and $7661$, and let $p_{j+1} = p_j \star p_j$, where $\star$ is the
Buys–Polak–Zuiddam (BPZ) profile product. This profile is $p_{12}$, the result of squaring
$p_0$ twelve times.

Source: BPZ, arXiv:2607.29681, nineteen-cycle construction. -/
def bpzC19Pi4096 : BPZProfile := bpzProfileSquareIter 12 bpzC19Pi1

/-- Two words of length `n` over $\mathbb{Z}/q\mathbb{Z}$ are confusable when every coordinate
difference lies in `{-1, 0, 1}`. -/
private abbrev Near {q n : ℕ} (a b : Fin n → ZMod q) : Prop :=
  ∀ i, a i - b i ∈ ({-1, 0, 1} : Finset (ZMod q))

private theorem near_self {q n : ℕ} (a : Fin n → ZMod q) : Near a a := fun i => by
  simp

private theorem Near.symm {q n : ℕ} {a b : Fin n → ZMod q} (h : Near a b) : Near b a := by
  intro i
  have hi := h i
  rw [← neg_sub]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
  rcases hi with hi | hi | hi <;> simp [hi]

/-- Concatenated words are confusable only if both halves are. -/
private theorem Near.of_append {q m n : ℕ} {a c : Fin m → ZMod q} {b d : Fin n → ZMod q}
    (h : Near (Fin.append a b) (Fin.append c d)) : Near a c ∧ Near b d :=
  ⟨fun i => by simpa using h (Fin.castAdd n i), fun i => by simpa using h (Fin.natAdd m i)⟩

/-- A valid tuple with profile `π` in the `n`-th strong power of the `q`-cycle, in indexed
form. `B` indexes the code words other than the parents of the private pairs, `P` the private
pairs, with endpoints `endpoint false p` and `endpoint true p`, and `N` and `A` the neutral
and the labelled auxiliary words. The code consists of the words indexed by `B` and of the
endpoint of each pair selected by `side`. Endpoints of distinct pairs with the same label are
not confusable, a neutral auxiliary word is confusable with no endpoint, and an endpoint
confusable with a labelled auxiliary word carries its label. The cardinalities of `B ⊕ P`,
`P`, `N ⊕ A` and `N` are the four coordinates of `π`. -/
private structure ValidTuple (q n : ℕ) (π : BPZProfile) where
  B : Type
  P : Type
  N : Type
  A : Type
  [instB : Fintype B]
  [instP : Fintype P]
  [instN : Fintype N]
  [instA : Fintype A]
  core : B → Fin n → ZMod q
  endpoint : Bool → P → Fin n → ZMod q
  side : P → Bool
  aux : N ⊕ A → Fin n → ZMod q
  label : A → Bool
  core_sep : ∀ {i j}, Near (core i) (core j) → i = j
  core_endpoint : ∀ i c p, ¬ Near (core i) (endpoint c p)
  endpoint_sep : ∀ {c p p'}, Near (endpoint c p) (endpoint c p') → p = p'
  side_sep : ∀ {p p'}, Near (endpoint (side p) p) (endpoint (side p') p') → p = p'
  aux_sep : ∀ {x y}, Near (aux x) (aux y) → x = y
  neutral_far : ∀ x c p, ¬ Near (aux (.inl x)) (endpoint c p)
  label_eq : ∀ {a c p}, Near (aux (.inr a)) (endpoint c p) → label a = c
  card_code : (Fintype.card B : ℤ) + Fintype.card P = π.code
  card_pairs : (Fintype.card P : ℤ) = π.pairs
  card_aux : (Fintype.card N : ℤ) + Fintype.card A = π.auxiliary
  card_neutral : (Fintype.card N : ℤ) = π.neutral

attribute [local instance] ValidTuple.instB ValidTuple.instP ValidTuple.instN ValidTuple.instA

namespace ValidTuple

variable {q m n : ℕ} {π π' : BPZProfile}

/-- Two code words built from a labelled auxiliary word of each factor cannot be confusable:
the labels would have to be both equal and opposite. -/
private theorem not_near_cross (T : ValidTuple q m π) (U : ValidTuple q n π') {a : T.A}
    {p : T.P} {b : U.A} {p' : U.P} (h₁ : Near (T.aux (.inr a)) (T.endpoint (!U.label b) p))
    (h₂ : Near (U.endpoint (T.label a) p') (U.aux (.inr b))) : False := by
  have e₁ := T.label_eq h₁
  rw [U.label_eq h₂.symm] at e₁
  simp at e₁

/-- The valid-tuple product of Buys, Polak and Zuiddam: the words are concatenations of a word
of `T` and a word of `U`, and the profile is the BPZ product of the two profiles. -/
private def mul (T : ValidTuple q m π) (U : ValidTuple q n π') :
    ValidTuple q (m + n) (π.star π') where
  B := (T.B × U.B) ⊕ (T.A × U.P) ⊕ (T.P × U.A)
  P := (T.N × U.P) ⊕ (T.P × U.N)
  N := (T.N × U.N) ⊕ (T.A × U.A)
  A := (T.N × U.A) ⊕ (T.A × U.N)
  core
    | .inl (i, j) => Fin.append (T.core i) (U.core j)
    | .inr (.inl (a, p)) => Fin.append (T.aux (.inr a)) (U.endpoint (T.label a) p)
    | .inr (.inr (p, b)) => Fin.append (T.endpoint (!U.label b) p) (U.aux (.inr b))
  endpoint c
    | .inl (x, p) => Fin.append (T.aux (.inl x)) (U.endpoint c p)
    | .inr (p, y) => Fin.append (T.endpoint c p) (U.aux (.inl y))
  side
    | .inl (_, p) => U.side p
    | .inr (p, _) => T.side p
  aux
    | .inl (.inl (x, y)) => Fin.append (T.aux (.inl x)) (U.aux (.inl y))
    | .inl (.inr (a, b)) => Fin.append (T.aux (.inr a)) (U.aux (.inr b))
    | .inr (.inl (x, b)) => Fin.append (T.aux (.inl x)) (U.aux (.inr b))
    | .inr (.inr (a, y)) => Fin.append (T.aux (.inr a)) (U.aux (.inl y))
  label
    | .inl (_, b) => U.label b
    | .inr (a, _) => T.label a
  core_sep := by
    rintro (⟨i, j⟩ | ⟨a, p⟩ | ⟨p, b⟩) (⟨i', j'⟩ | ⟨a', p'⟩ | ⟨p', b'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Near.of_append h
    · rw [T.core_sep h₁, U.core_sep h₂]
    · exact (U.core_endpoint _ _ _ h₂).elim
    · exact (T.core_endpoint _ _ _ h₁).elim
    · exact (U.core_endpoint _ _ _ h₂.symm).elim
    · obtain rfl := Sum.inr_injective (T.aux_sep h₁)
      rw [U.endpoint_sep h₂]
    · exact (T.not_near_cross U h₁ h₂).elim
    · exact (T.core_endpoint _ _ _ h₁.symm).elim
    · exact (T.not_near_cross U h₁.symm h₂.symm).elim
    · obtain rfl := Sum.inr_injective (U.aux_sep h₂)
      rw [T.endpoint_sep h₁]
  core_endpoint := by
    rintro (⟨i, j⟩ | ⟨a, p⟩ | ⟨p, b⟩) c (⟨x, p'⟩ | ⟨p', y⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Near.of_append h
    · exact U.core_endpoint _ _ _ h₂
    · exact T.core_endpoint _ _ _ h₁
    · exact Sum.inr_ne_inl (T.aux_sep h₁)
    · exact U.neutral_far _ _ _ h₂.symm
    · exact T.neutral_far _ _ _ h₁.symm
    · exact Sum.inr_ne_inl (U.aux_sep h₂)
  endpoint_sep := by
    rintro c (⟨x, p⟩ | ⟨p, y⟩) (⟨x', p'⟩ | ⟨p', y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Near.of_append h
    · obtain rfl := Sum.inl_injective (T.aux_sep h₁)
      rw [U.endpoint_sep h₂]
    · exact (T.neutral_far _ _ _ h₁).elim
    · exact (T.neutral_far _ _ _ h₁.symm).elim
    · obtain rfl := Sum.inl_injective (U.aux_sep h₂)
      rw [T.endpoint_sep h₁]
  side_sep := by
    rintro (⟨x, p⟩ | ⟨p, y⟩) (⟨x', p'⟩ | ⟨p', y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Near.of_append h
    · obtain rfl := Sum.inl_injective (T.aux_sep h₁)
      rw [U.side_sep (p := p) (p' := p') h₂]
    · exact (T.neutral_far _ _ _ h₁).elim
    · exact (T.neutral_far _ _ _ h₁.symm).elim
    · obtain rfl := Sum.inl_injective (U.aux_sep h₂)
      rw [T.side_sep (p := p) (p' := p') h₁]
  aux_sep := by
    rintro ((⟨x, y⟩ | ⟨x, y⟩) | (⟨x, y⟩ | ⟨x, y⟩))
      ((⟨x', y'⟩ | ⟨x', y'⟩) | (⟨x', y'⟩ | ⟨x', y'⟩)) h <;>
      obtain ⟨h₁, h₂⟩ := Near.of_append h <;>
      have e₁ := T.aux_sep h₁ <;> have e₂ := U.aux_sep h₂ <;> clear h h₁ h₂ <;> simp_all
  neutral_far := by
    rintro (⟨x, y⟩ | ⟨a, b⟩) c (⟨x', p⟩ | ⟨p, y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Near.of_append h
    · exact U.neutral_far _ _ _ h₂
    · exact T.neutral_far _ _ _ h₁
    · exact Sum.inr_ne_inl (T.aux_sep h₁)
    · exact Sum.inr_ne_inl (U.aux_sep h₂)
  label_eq := by
    rintro (⟨x, b⟩ | ⟨a, y⟩) c (⟨x', p⟩ | ⟨p, y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Near.of_append h
    · exact U.label_eq h₂
    · exact (Sum.inr_ne_inl (U.aux_sep h₂)).elim
    · exact (Sum.inr_ne_inl (T.aux_sep h₁)).elim
    · exact T.label_eq h₁
  card_code := by
    simp only [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul, BPZProfile.star]
    rw [← T.card_code, ← T.card_pairs, ← T.card_aux, ← U.card_code, ← U.card_pairs,
      ← U.card_aux]
    ring
  card_pairs := by
    simp only [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul, BPZProfile.star]
    rw [← T.card_pairs, ← T.card_neutral, ← U.card_pairs, ← U.card_neutral]
  card_aux := by
    simp only [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul, BPZProfile.star]
    rw [← T.card_aux, ← U.card_aux]
    ring
  card_neutral := by
    simp only [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul, BPZProfile.star]
    rw [← T.card_aux, ← T.card_neutral, ← U.card_aux, ← U.card_neutral]
    ring

/-- Squaring a valid tuple `k` times gives a valid tuple whose profile is the `k`-fold
iterated square of the profile. -/
private theorem nonempty_squareIter {n : ℕ} {π : BPZProfile} (h : Nonempty (ValidTuple q n π))
    (k : ℕ) : Nonempty (ValidTuple q (2 ^ k * n) (bpzProfileSquareIter k π)) := by
  induction k generalizing n π with
  | zero =>
    rw [pow_zero, one_mul]
    exact h
  | succ k ih =>
    obtain ⟨T⟩ := h
    rw [pow_succ, mul_assoc, two_mul]
    exact ih ⟨T.mul T⟩

/-- The code of a valid tuple is an independent code with as many words as the code
coordinate of its profile. -/
private theorem exists_code (T : ValidTuple q n π) :
    ∃ C : Finset (Fin n → ZMod q), IsCycleCode q C ∧ C.card = π.code.toNat := by
  let w : T.B ⊕ T.P → Fin n → ZMod q := Sum.elim T.core fun p => T.endpoint (T.side p) p
  have hw : ∀ {i j}, Near (w i) (w j) → i = j := by
    rintro (i | p) (j | p') h
    · exact congrArg Sum.inl (T.core_sep h)
    · exact (T.core_endpoint _ _ _ h).elim
    · exact (T.core_endpoint _ _ _ h.symm).elim
    · exact congrArg Sum.inr (T.side_sep h)
  have hinj : Function.Injective w := fun i j e => hw (by rw [e]; exact near_self _)
  refine ⟨Finset.univ.map ⟨w, hinj⟩, isCycleCode_iff_eq_of_confusable.mpr ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hb
    have hn : Near (w i) (w j) := fun k => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hab k
    rw [hw hn]
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_sum, ← T.card_code, ← Nat.cast_add,
      Int.toNat_natCast]

end ValidTuple

/-! ### The starting tuple in the fourth strong power of the nineteen-cycle

A word $(a_0, a_1, a_2, a_3)$ over $\mathbb{Z}/19\mathbb{Z}$ is encoded as the natural number
$a_0 + 19a_1 + 361a_2 + 6859a_3$, using the representatives $0, \ldots, 18$ for each digit.
-/

/-- The two private pairs `(parent, alternative, side)`. The endpoint with label `side` is the
parent, which lies in the base code; the other endpoint is the alternative. -/
private def portData : List (ℕ × ℕ × Bool) := [(38, 7278, false), (7981, 7620, true)]

/-- The base-19 digit of index `k` of `u`. -/
private def digit (u k : ℕ) : ℕ := u / 19 ^ k % 19

private def decode (a : ℕ) (i : Fin 4) : ZMod 19 := (digit a i.val : ℕ)

/-- Two digits are confusable exactly when they differ by `-1`, `0` or `1` modulo 19. -/
private def digitConf (a b : ℕ) : Bool := decide ((a + 20 - b) % 19 ≤ 2)

private def conf (u v : ℕ) : Bool :=
  digitConf (digit u 0) (digit v 0) && digitConf (digit u 1) (digit v 1) &&
    digitConf (digit u 2) (digit v 2) && digitConf (digit u 3) (digit v 3)

private theorem digit_lt (u k : ℕ) : digit u k < 19 := Nat.mod_lt _ (by norm_num)

private theorem digitConf_iff : ∀ a : ℕ, a < 19 → ∀ b : ℕ, b < 19 →
    (((a : ZMod 19) - b = -1 ∨ (a : ZMod 19) - b = 0 ∨ (a : ZMod 19) - b = 1) ↔
      digitConf a b = true) := by
  decide +kernel

private theorem conf_of_near {u v : ℕ} (h : Near (decode u) (decode v)) : conf u v = true := by
  have key (i : Fin 4) : digitConf (digit u i.val) (digit v i.val) = true := by
    have hi := h i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact (digitConf_iff _ (digit_lt _ _) _ (digit_lt _ _)).mp hi
  simp only [conf, Bool.and_eq_true]
  exact ⟨⟨⟨key 0, key 1⟩, key 2⟩, key 3⟩

private def shifts : List ℕ := [18, 0, 1]

private theorem digitConf_shift : ∀ a < 19, ∀ b < 19,
    digitConf a b = true → ∃ d ∈ shifts, b = (a + d) % 19 := by
  decide +kernel

/-- The entry of a grid with indices `x`, `y`, `z`. -/
private def cell (G : List (List (List (List ℕ)))) (x y z : ℕ) : List ℕ :=
  ((G.getD x []).getD y []).getD z []

/-- The words `t + 19z + 361y + 6859x` for the entries `t` of the cell with indices `x`, `y`,
`z` of a grid, in increasing order of `x`, `y`, `z` and of the position of `t`. -/
private def gridWords (G : List (List (List (List ℕ)))) : List ℕ :=
  G.zipIdx.flatMap fun A => A.1.zipIdx.flatMap fun B => B.1.zipIdx.flatMap fun C =>
    C.1.map fun t => t + 19 * C.2 + 361 * B.2 + 6859 * A.2

private def zipAll {α β : Type} (f : α → β → Bool) (l₁ : List α) (l₂ : List β) : Bool :=
  (l₁.zip l₂).all fun p => f p.1 p.2

/-- The grid whose cell with indices `x`, `y`, `z` is the cell of `G` with indices
`x + dx`, `y + dy`, `z + dz` modulo 19. -/
private def rotGrid (G : List (List (List (List ℕ)))) (dx dy dz : ℕ) :
    List (List (List (List ℕ))) :=
  (G.rotate dx).map fun A => (A.rotate dy).map fun B => B.rotate dz

private def cellsOK (same : Bool) (C C' : List ℕ) : Bool :=
  C.all fun t => C'.all fun t' => (same && t == t') || !digitConf t t'

/-- The grid is a `19 × 19 × 19` array of lists of digits. -/
private def gridShape (G : List (List (List (List ℕ)))) : Bool :=
  G.length == 19 && G.all fun A => A.length == 19 && A.all fun B =>
    B.length == 19 && B.all fun C => C.all fun t => decide (t < 19)

/-- Two entries of neighbouring cells of the grid are equal entries of one cell or are not
confusable. -/
private def gridCheck (G : List (List (List (List ℕ)))) : Bool :=
  gridShape G && shifts.all fun dx => shifts.all fun dy => shifts.all fun dz =>
    zipAll (zipAll (zipAll (cellsOK (dx == 0 && dy == 0 && dz == 0)))) G (rotGrid G dx dy dz)

private theorem zipAll_getD {α β : Type} {f : α → β → Bool} {l₁ : List α} {l₂ : List β}
    (h : zipAll f l₁ l₂ = true) {i : ℕ} (h₁ : i < l₁.length) (h₂ : i < l₂.length) (d₁ : α)
    (d₂ : β) : f (l₁.getD i d₁) (l₂.getD i d₂) = true := by
  have hi : i < (l₁.zip l₂).length := by simp [List.length_zip, h₁, h₂]
  rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂]
  have := List.all_eq_true.mp h _ (List.getElem_mem hi)
  rwa [List.getElem_zip] at this

private theorem getD_rotate {α : Type} {l : List α} {n i : ℕ} (hl : l.length = 19)
    (hi : i < 19) (d : α) : (l.rotate n).getD i d = l.getD ((i + n) % 19) d := by
  rw [List.getD_eq_getElem _ _ (by simpa [hl] using hi), List.getElem_rotate,
    List.getD_eq_getElem _ _ (by rw [hl]; exact Nat.mod_lt _ (by norm_num))]
  simp [hl]

private theorem getD_map_of_lt {α β : Type} {l : List α} {f : α → β} {i : ℕ}
    (hi : i < l.length) (d : α) (d' : β) : (l.map f).getD i d' = f (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

private structure Shape (G : List (List (List (List ℕ)))) : Prop where
  len : G.length = 19
  len₁ : ∀ x < 19, (G.getD x []).length = 19
  len₂ : ∀ x < 19, ∀ y < 19, ((G.getD x []).getD y []).length = 19
  digit : ∀ x < 19, ∀ y < 19, ∀ z < 19, ∀ t ∈ cell G x y z, t < 19

private theorem shape_of_gridShape {G : List (List (List (List ℕ)))}
    (h : gridShape G = true) : Shape G := by
  simp only [gridShape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hl, h⟩ := h
  have mem (x : ℕ) (hx : x < 19) : G.getD x [] ∈ G := by
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hx)]
    exact List.getElem_mem _
  have mem₁ (x : ℕ) (hx : x < 19) (y : ℕ) (hy : y < 19) :
      (G.getD x []).getD y [] ∈ G.getD x [] := by
    rw [List.getD_eq_getElem (G.getD x []) _ (by rw [(h _ (mem x hx)).1]; exact hy)]
    exact List.getElem_mem _
  refine ⟨hl, fun x hx => (h _ (mem x hx)).1,
    fun x hx y hy => ((h _ (mem x hx)).2 _ (mem₁ x hx y hy)).1, ?_⟩
  intro x hx y hy z hz t ht
  have h₂ := (h _ (mem x hx)).2 _ (mem₁ x hx y hy)
  refine h₂.2 _ ?_ t ht
  unfold cell
  rw [List.getD_eq_getElem ((G.getD x []).getD y []) _ (by rw [h₂.1]; exact hz)]
  exact List.getElem_mem _

private theorem cell_rotGrid {G : List (List (List (List ℕ)))} (hG : Shape G) {x y z : ℕ}
    (hx : x < 19) (hy : y < 19) (hz : z < 19) (dx dy dz : ℕ) :
    cell (rotGrid G dx dy dz) x y z = cell G ((x + dx) % 19) ((y + dy) % 19) ((z + dz) % 19) := by
  have hx' : (x + dx) % 19 < 19 := Nat.mod_lt _ (by norm_num)
  have hy' : (y + dy) % 19 < 19 := Nat.mod_lt _ (by norm_num)
  unfold cell rotGrid
  rw [getD_map_of_lt (by rw [List.length_rotate, hG.len]; exact hx) [], getD_rotate hG.len hx,
    getD_map_of_lt (by rw [List.length_rotate, hG.len₁ _ hx']; exact hy) [],
    getD_rotate (hG.len₁ _ hx') hy,
    getD_rotate (hG.len₂ _ hx' _ hy') hz]

private theorem cellsOK_of_gridCheck {G : List (List (List (List ℕ)))}
    (h : gridCheck G = true) {x y z : ℕ} (hx : x < 19) (hy : y < 19) (hz : z < 19)
    {dx dy dz : ℕ} (hdx : dx ∈ shifts) (hdy : dy ∈ shifts) (hdz : dz ∈ shifts) :
    cellsOK (dx == 0 && dy == 0 && dz == 0) (cell G x y z)
      (cell G ((x + dx) % 19) ((y + dy) % 19) ((z + dz) % 19)) = true := by
  simp only [gridCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, h⟩ := h
  have hG := shape_of_gridShape hs
  have hx' : (x + dx) % 19 < 19 := Nat.mod_lt _ (by norm_num)
  have hy' : (y + dy) % 19 < 19 := Nat.mod_lt _ (by norm_num)
  have hR : (rotGrid G dx dy dz).length = 19 := by
    rw [rotGrid, List.length_map, List.length_rotate, hG.len]
  have hR₁ : ((rotGrid G dx dy dz).getD x []).length = 19 := by
    unfold rotGrid
    rw [getD_map_of_lt (by rw [List.length_rotate, hG.len]; exact hx) [], getD_rotate hG.len hx]
    rw [List.length_map, List.length_rotate, hG.len₁ _ hx']
  have hR₂ : (((rotGrid G dx dy dz).getD x []).getD y []).length = 19 := by
    unfold rotGrid
    rw [getD_map_of_lt (by rw [List.length_rotate, hG.len]; exact hx) [], getD_rotate hG.len hx,
      getD_map_of_lt (by rw [List.length_rotate, hG.len₁ _ hx']; exact hy) [],
      getD_rotate (hG.len₁ _ hx') hy]
    rw [List.length_rotate, hG.len₂ _ hx' _ hy']
  have h₀ := h dx hdx dy hdy dz hdz
  have h₁ := zipAll_getD h₀ (by rw [hG.len]; exact hx) (by rw [hR]; exact hx) [] []
  have h₂ := zipAll_getD h₁ (by rw [hG.len₁ _ hx]; exact hy) (by rw [hR₁]; exact hy) [] []
  have h₃ := zipAll_getD h₂ (by rw [hG.len₂ _ hx _ hy]; exact hz) (by rw [hR₂]; exact hz) [] []
  rw [← cell_rotGrid hG hx hy hz]
  exact h₃

private theorem mem_gridWords {G : List (List (List (List ℕ)))} (hG : Shape G) {u : ℕ}
    (hu : u ∈ gridWords G) : ∃ x < 19, ∃ y < 19, ∃ z < 19, ∃ t ∈ cell G x y z,
      u = t + 19 * z + 361 * y + 6859 * x := by
  simp only [gridWords, List.mem_flatMap, List.mem_map] at hu
  obtain ⟨⟨A, x⟩, hA, ⟨B, y⟩, hB, ⟨C, z⟩, hC, t, ht, rfl⟩ := hu
  rw [List.mem_zipIdx_iff_getElem?] at hA hB hC
  have hx : x < 19 := hG.len ▸ (List.getElem?_eq_some_iff.mp hA).1
  have eA : G.getD x [] = A := by rw [List.getD_eq_getElem?_getD, hA]; rfl
  have hy : y < 19 := hG.len₁ x hx ▸ eA ▸ (List.getElem?_eq_some_iff.mp hB).1
  have eB : (G.getD x []).getD y [] = B := by rw [eA, List.getD_eq_getElem?_getD, hB]; rfl
  have hz : z < 19 := hG.len₂ x hx y hy ▸ eB ▸ (List.getElem?_eq_some_iff.mp hC).1
  have eC : cell G x y z = C := by
    unfold cell
    rw [eB, List.getD_eq_getElem?_getD, hC]
    rfl
  exact ⟨x, hx, y, hy, z, hz, t, eC ▸ ht, rfl⟩

private theorem digit_word {t x y z : ℕ} (ht : t < 19) (hx : x < 19) (hy : y < 19)
    (hz : z < 19) :
    digit (t + 19 * z + 361 * y + 6859 * x) 0 = t ∧
      digit (t + 19 * z + 361 * y + 6859 * x) 1 = z ∧
      digit (t + 19 * z + 361 * y + 6859 * x) 2 = y ∧
      digit (t + 19 * z + 361 * y + 6859 * x) 3 = x := by
  simp only [digit]
  norm_num
  omega

private theorem eq_of_gridCheck {G : List (List (List (List ℕ)))} (hG : gridCheck G = true)
    {u v : ℕ} (hu : u ∈ gridWords G) (hv : v ∈ gridWords G) (h : conf u v = true) :
    u = v := by
  have hS : Shape G := shape_of_gridShape (by
    simp only [gridCheck, Bool.and_eq_true] at hG
    exact hG.1)
  obtain ⟨x, hx, y, hy, z, hz, t, ht, rfl⟩ := mem_gridWords hS hu
  obtain ⟨x', hx', y', hy', z', hz', t', ht', rfl⟩ := mem_gridWords hS hv
  obtain ⟨d0, d1, d2, d3⟩ := digit_word (hS.digit x hx y hy z hz t ht) hx hy hz
  obtain ⟨e0, e1, e2, e3⟩ := digit_word (hS.digit x' hx' y' hy' z' hz' t' ht') hx' hy' hz'
  simp only [conf, Bool.and_eq_true, d0, d1, d2, d3, e0, e1, e2, e3] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  obtain ⟨dx, hdx, rfl⟩ := digitConf_shift _ hx _ hx' h3
  obtain ⟨dy, hdy, rfl⟩ := digitConf_shift _ hy _ hy' h2
  obtain ⟨dz, hdz, rfl⟩ := digitConf_shift _ hz _ hz' h1
  have hn := List.all_eq_true.mp (List.all_eq_true.mp
    (cellsOK_of_gridCheck hG hx hy hz hdx hdy hdz) t ht) t' ht'
  simp only [h0, Bool.not_true, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hn
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hn
  simp only [Nat.add_zero, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]

/-- The cell with code `c`: the digits `0` and `2` for `c = 0`, the digits `1` and `18` for
`c = 1`, and the single digit `c` otherwise. -/
private def codeCell (c : ℕ) : List ℕ := if c = 0 then [0, 2] else if c = 1 then [1, 18] else [c]

/-- The grid whose cell with indices `x`, `y`, `z` is the cell with code the base-19 digit of
index `z` of the entry with indices `x`, `y` of `D`. -/
private def decodeGrid (D : List (List ℕ)) : List (List (List (List ℕ))) :=
  D.map fun A => A.map fun r => (List.range 19).map fun z => codeCell (digit r z)

/-- The base code without the two parents of the private pairs, 7664 words in the fourth
strong power of the $19$-cycle, as the codes of the cells of `decodeGrid dataCore`. -/
private def dataCore : List (List ℕ) :=
  [[1049615023901694437544825, 1489005039991625673036221, 1049615023901694437544825,
  703132788102816168830892, 55242895994826023029036, 1598917243316185263457759,
  1148308374118856605442087, 813044991207283178280656, 372819333742094598569520,
  1708829446409068452856377, 1269150273771887245687585, 922957194299556692933603,
  483306784021744294852124, 1818741649501309879370952, 1379092753031885313340563,
  1032869397391796430604205, 593220580596497539945648, 158488897529058422091318,
  1489005039991625673036221], [1269150273771887245687585, 1708829446409068452856377,
  1269150273771887245687585, 922957194299556692939740, 483306784021744294852124,
  1818741649501309879370952, 1379092753031885313340563, 1032869397391796430604205,
  593220580596497539945648, 158488897529058422091318, 1489005039991625673036221,
  1049615023901694437544825, 703132788102816168830892, 55242895994826023029036,
  1598917243316185263457759, 1148308374118856605442087, 813044991207283178280656,
  372819333742094598569520, 1708829446409068452856377], [1049615023901694437544825,
  1489005039991625673036221, 1049615023901694437544825, 703132788102816168830892,
  55242895994826023029036, 1598917243316185263457759, 1148308374118856605442087,
  813044991207283178280656, 372819333742094598569520, 1708829446409068452856377,
  1269150273771887245687585, 922957194299556692933603, 483306784021744294852124,
  1818741649501309879370952, 1379092753031885313340563, 1032869397391796430604205,
  593220580596497539945648, 158488897529058422091318, 1489005039991625673036221],
  [922957194299556692933603, 1269150273771887245687585, 922957194299556692933603,
  483306784021744294852124, 1818741649501309879370952, 1379092753031885313340563,
  1032869397391796430604205, 593220580596497539945648, 158488897529058422091318,
  1489005039991625673036221, 1049615023901694437544825, 703132788102816168830892,
  55242895994826023029036, 1598917243316185263457759, 1148308374118856605442087,
  813044991207283178280656, 372819333742094598569520, 1708829446409068452856377,
  1269150273771887245687585], [703132788102816168830892, 1049615023901694437544825,
  703132788102816168830892, 55242895994826023029036, 1598917243316185263457759,
  1148308374118856605442087, 813044991207283178280656, 372819333742094598569520,
  1708829446409068452856377, 1269150273771887245687585, 922957194299556692933603,
  483306784021744294852124, 1818741649501309879370952, 1379092753031885313340563,
  1032869397391796430604205, 593220580596497539945648, 158488897529058422091318,
  1489005039991625673036221, 1049615023901694437544825], [483306784021744294852124,
  922957194299556692933603, 483306784021744294852124, 1818741649501309879370952,
  1379092753031885313340563, 1032869397391796430604205, 593220580596497539945648,
  158488897529058422091318, 1489005039991625673036221, 1049615023901694437544825,
  703132788102816168830892, 55242895994826023029036, 1598917243316185263457759,
  1148308374118856605442087, 813044991207283178280656, 372819333742094598569520,
  1708829446409068452856377, 1269150273771887245687585, 922957194299556692933603],
  [55242895994826023029036, 703132788102816168830892, 55242895994826023029036,
  1598917243316185263457759, 1148308374118856605442087, 813044991207283178280656,
  372819333742094598569520, 1708829446409068452856377, 1269150273771887245687585,
  922957194299556692933603, 483306784021744294852124, 1818741649501309879370952,
  1379092753031885313340563, 1032869397391796430604205, 593220580596497539945648,
  158488897529058422091318, 1489005039991625673036221, 1049615023901694437544825,
  703132788102816168830892], [1818741649501309879370952, 483306784021744294852124,
  1818741649501309879370952, 1379092753031885313340563, 1032869397391796430604205,
  593220580596497539945648, 158488897529058422091318, 1489005039991625673036221,
  1049615023901694437544825, 703132788102816168830892, 55242895994826023029036,
  1598917243316185263457759, 1148308374118856605442087, 813044991207283178280656,
  372819333742094598569520, 1708829446409068452856377, 1269150273771887245687585,
  922957194299556692933603, 483306784021744294852124], [1598917243316185263457759,
  55242895994826023029036, 1598917243316185263457759, 1148308374118856605442087,
  813044991207283178280656, 372819333742094598569520, 1708829446409068452856377,
  1269150273771887245687585, 922957194299556692933603, 483306784021744294852124,
  1818741649501309879370952, 1379092753031885313340563, 1032869397391796430604205,
  593220580596497539945648, 158488897529058422091318, 1489005039991625673036221,
  1049615023901694437544825, 703132788102816168830892, 55242895994826023029036],
  [1379092753031885313340563, 1818741649501309879370952, 1379092753031885313340563,
  1032869397391796430604205, 593220580596497539945648, 158488897529058422091318,
  1489005039991625673036221, 1049615023901694437544825, 703132788102816168830892,
  55242895994826023029036, 1598917243316185263457759, 1148308374118856605442087,
  813044991207283178280656, 372819333742094598569520, 1708829446409068452856377,
  1269150273771887245687585, 922957194299556692933603, 483306784021744294852124,
  1818741649501309879370952], [1148308374118856605442087, 1598917243316185263457759,
  1148308374118856605442087, 813044991207283178280656, 372819333742094598569520,
  1708829446409068452856377, 1269150273771887245687585, 922957194299556692933603,
  483306784021744294852124, 1818741649501309879370952, 1379092753031885313340563,
  1032869397391796430604205, 593220580596497539945648, 158488897529058422091318,
  1489005039991625673036221, 1049615023901694437544825, 703132788102816168830892,
  55242895994826023029036, 1598917243316185263457759], [1032869397391796430604205,
  1379092753031885313340563, 1032869397391796430604205, 593220580596497539945648,
  158488897529058422091318, 1489005039991625673036221, 1049615023901694437544825,
  703132788102816168830892, 55242895994826023029036, 1598917243316185263457759,
  1148308374118856605442087, 813044991207283178280656, 372819333742094598569520,
  1708829446409068452856377, 1269150273771887245687585, 922957194299556692933603,
  483306784021744294852124, 1818741649501309879370952, 1379092753031885313340563],
  [813044991207283178280656, 1148308374118856605442087, 813044991207283178280656,
  372819333742094598569520, 1708829446409068452856377, 1269150273771887245687585,
  922957194299556692933603, 483306784021744294852124, 1818741649501309879370952,
  1379092753031885313340563, 1032869397391796430604205, 593220580596497539945648,
  158488897529058422091318, 1489005039991625673036221, 1049615023901694437544825,
  703132788102816168830892, 55242895994826023029036, 1598917243316185263457759,
  1148308374118856605442087], [593220580596497539945648, 1032869397391796430604205,
  593220580596497539945648, 158488897529058422091318, 1489005039991625673036221,
  1049615023901694437544825, 703132788102816168830892, 55242895994826023029036,
  1598917243316185263457759, 1148308374118856605442087, 813044991207283178280656,
  372819333742094598569520, 1708829446409068452856377, 1269150273771887245687585,
  922957194299556692933603, 483306784021744294852124, 1818741649501309879370952,
  1379092753031885313340563, 1032869397391796430604205], [372819333742094598569520,
  813044991207283178280656, 372819333742094598569520, 1708829446409068452856377,
  1269150273771887245687585, 922957194299556692933603, 483306784021744294852124,
  1818741649501309879370952, 1379092753031885313340563, 1032869397391796430604205,
  593220580596497539945648, 158488897529058422091318, 1489005039991625673036221,
  1049615023901694437544825, 703132788102816168830892, 55242895994826023029036,
  1598917243316185263457759, 1148308374118856605442087, 813044991207283178280656],
  [158488897529058422091318, 593220580596497539945648, 158488897529058422091318,
  1489005039991625673036221, 1049615023901694437544825, 703132788102816168830892,
  55242895994826023029036, 1598917243316185263457759, 1148308374118856605442087,
  813044991207283178280656, 372819333742094598569520, 1708829446409068452856377,
  1269150273771887245687585, 922957194299556692933603, 483306784021744294852124,
  1818741649501309879370952, 1379092753031885313340563, 1032869397391796430604205,
  593220580596497539945648], [1708829446409068452856377, 372819333742094598569520,
  1708829446409068452856377, 1269150273771887245687585, 922957194299556692933603,
  483306784021744294852124, 1818741649501309879370952, 1379092753031885313340563,
  1032869397391796430604205, 593220580596497539945648, 158488897529058422091318,
  1489005039991625673036221, 1049615023901694437544825, 703132788102816168830892,
  55242895994826023029036, 1598917243316185263457759, 1148308374118856605442087,
  813044991207283178280656, 372819333742094598569520], [1489005039991625673036221,
  158488897529058422091318, 1489005039991625673036221, 1049615023901694437544825,
  703132788102816168830892, 55242895994826023029036, 1598917243316185263457759,
  1148308374118856605442087, 813044991207283178280656, 372819333742094598569520,
  1708829446409068452856377, 1269150273771887245687585, 922957194299556692933603,
  483306784021744294852124, 1818741649501309879370952, 1379092753031885313340563,
  1032869397391796430604205, 593220580596497539945648, 158488897529058422091318],
  [1269150273771887245687585, 1708829446409068452856377, 1269150273771887245687585,
  922957194299556692933603, 483306784021744294852124, 1818741649501309879370952,
  1379092753031885313340563, 1032869397391796430604205, 593220580596497539945648,
  158488897529058422091318, 1489005039991625673036221, 1049615023901694437544825,
  703132788102816168830892, 55242895994826023029036, 1598917243316185263457759,
  1148308374118856605442087, 813044991207283178280656, 372819333742094598569520,
  1708829446409068452856377]]

/-- The neutral part of the auxiliary set, 7661 words in the fourth strong power of the
$19$-cycle none of which is confusable with an endpoint of a private pair, as the codes of
the cells of `decodeGrid dataNeutral`. -/
private def dataNeutral : List (List ℕ) :=
  [[35980301872280236704999, 1227706324570034693075951, 35980301872280236704999,
  1227706324570034693075951, 354145607442742671460043, 1338195406062491020547515,
  464059408536090948772927, 1448107613581326533178519, 573971611640592631030834,
  1464853240091258506723217, 683625735573324497391010, 1563803954567209688082199,
  793507574431169990365634, 1684676847263566320917937, 903450139544473670186452,
  1794589134461127471783035, 1013362342869692043962707, 134336382489521380008319,
  1118371041931283915695829], [464059408536090948772927, 1448107613581326535393976,
  464059408536090948772927, 1448107613581326533178519, 573971611640592631036971,
  1464853240091258506723217, 683625735573324497391010, 1563803954567209688082199,
  793507574431169990365634, 1684676847263566320917937, 903450139544473670186452,
  1794589134461127471783035, 1013362342869692043962707, 134336382489521380008319,
  1118371041931283915682073, 35980301872280236704999, 1227706324570034693075951,
  354145607442742671460043, 1338195406062491020547515], [35980301872280236704999,
  1227706324570034693075951, 35980301872280236704999, 1227706324570034693075951,
  354145607442742671460043, 1338195406062491020547515, 464059408536090948772927,
  1448107613581326533178519, 573971611640592631030834, 1464853240091258506723217,
  683625735573324497391010, 1563803954567209688082199, 793507574431169990365634,
  1684676847263566320917937, 903450139544473670186452, 1794589134461127471783035,
  1013362342869692043962707, 134336382489521380008319, 1118371041931283915682073],
  [1794589134461127471783035, 1013362342869692043962707, 1794589134461127471783035,
  1013362342869692043962707, 134336382489521380008319, 1118371041931283915682073,
  35980301872280236704999, 1227706324570034693075951, 354145607442742671460043,
  1338195406062491020547515, 464059408536090948772927, 1448107613581326533178519,
  573971611640592631030834, 1464853240091258506723217, 683625735573324497391010,
  1563803954567209688082199, 793507574431169990365634, 1684676847263566320917937,
  903450139544473670186452], [1563803954567209688082199, 793507574431169990365634,
  1563803954567209688082199, 793507574431169990365634, 1684676847263566320917937,
  903450139544473670186452, 1794589134461127471783035, 1013362342869692043962707,
  134336382489521380008319, 1118371041931283915682073, 35980301872280236704999,
  1227706324570034693075951, 354145607442742671460043, 1338195406062491020547515,
  464059408536090948772927, 1448107613581326533178519, 573971611640592631030834,
  1464853240091258506723217, 683625735573324497391010], [1448107613581326533178519,
  573971611640592631030834, 1448107613581326533178519, 573971611640592631030834,
  1464853240091258506723217, 683625735573324497391010, 1563803954567209688082199,
  793507574431169990365634, 1684676847263566320917937, 903450139544473670186452,
  1794589134461127471783035, 1013362342869692043962707, 134336382489521380008319,
  1118371041931283915682073, 35980301872280236704999, 1227706324570034693075951,
  354145607442742671460043, 1338195406062491020547515, 464059408536090948772927],
  [1227706324570034693075951, 354145607442742671460043, 1227706324570034693075951,
  354145607442742671460043, 1338195406062491020547515, 464059408536090948772927,
  1448107613581326533178519, 573971611640592631030834, 1464853240091258506723217,
  683625735573324497391010, 1563803954567209688082199, 793507574431169990365634,
  1684676847263566320917937, 903450139544473670186452, 1794589134461127471783035,
  1013362342869692043962707, 134336382489521380008319, 1118371041931283915682073,
  35980301872280236704999], [1013362342869692043962707, 134336382489521380008319,
  1013362342869692043962707, 134336382489521380008319, 1118371041931283915682073,
  35980301872280236704999, 1227706324570034693075951, 354145607442742671460043,
  1338195406062491020547515, 464059408536090948772927, 1448107613581326533178519,
  573971611640592631030834, 1464853240091258506723217, 683625735573324497391010,
  1563803954567209688082199, 793507574431169990365634, 1684676847263566320917937,
  903450139544473670186452, 1794589134461127471783035], [793507574431169990365634,
  1684676847263566320917937, 793507574431169990365634, 1684676847263566320917937,
  903450139544473670186452, 1794589134461127471783035, 1013362342869692043962707,
  134336382489521380008319, 1118371041931283915682073, 35980301872280236704999,
  1227706324570034693075951, 354145607442742671460043, 1338195406062491020547515,
  464059408536090948772927, 1448107613581326533178519, 573971611640592631030834,
  1464853240091258506723217, 683625735573324497391010, 1563803954567209688082199],
  [573971611640592631030834, 1464853240091258506723217, 573971611640592631030834,
  1464853240091258506723217, 683625735573324497391010, 1563803954567209688082199,
  793507574431169990365634, 1684676847263566320917937, 903450139544473670186452,
  1794589134461127471783035, 1013362342869692043962707, 134336382489521380008319,
  1118371041931283915682073, 35980301872280236704999, 1227706324570034693075951,
  354145607442742671460043, 1338195406062491020547515, 464059408536090948772927,
  1448107613581326533178519], [354145607442742671460043, 1338195406062491020547515,
  354145607442742671460043, 1338195406062491020547515, 464059408536090948772927,
  1448107613581326533178519, 573971611640592631030834, 1464853240091258506723217,
  683625735573324497391010, 1563803954567209688082199, 793507574431169990365634,
  1684676847263566320917937, 903450139544473670186452, 1794589134461127471783035,
  1013362342869692043962707, 134336382489521380008319, 1118371041931283915682073,
  35980301872280236704999, 1227706324570034693075951], [134336382489521380008319,
  1118371041931283915682073, 134336382489521380008319, 1118371041931283915682073,
  35980301872280236704999, 1227706324570034693075951, 354145607442742671460043,
  1338195406062491020547515, 464059408536090948772927, 1448107613581326533178519,
  573971611640592631030834, 1464853240091258506723217, 683625735573324497391010,
  1563803954567209688082199, 793507574431169990365634, 1684676847263566320917937,
  903450139544473670186452, 1794589134461127471783035, 1013362342869692043962707],
  [1684676847263566320917937, 903450139544473670186452, 1684676847263566320917937,
  903450139544473670186452, 1794589134461127471783035, 1013362342869692043962707,
  134336382489521380008319, 1118371041931283915682073, 35980301872280236704999,
  1227706324570034693075951, 354145607442742671460043, 1338195406062491020547515,
  464059408536090948772927, 1448107613581326533178519, 573971611640592631030834,
  1464853240091258506723217, 683625735573324497391010, 1563803954567209688082199,
  793507574431169990365634], [1464853240091258506723217, 683625735573324497391010,
  1464853240091258506723217, 683625735573324497391010, 1563803954567209688082199,
  793507574431169990365634, 1684676847263566320917937, 903450139544473670186452,
  1794589134461127471783035, 1013362342869692043962707, 134336382489521380008319,
  1118371041931283915682073, 35980301872280236704999, 1227706324570034693075951,
  354145607442742671460043, 1338195406062491020547515, 464059408536090948772927,
  1448107613581326533178519, 573971611640592631030834], [1338195406062491020547515,
  464059408536090948772927, 1338195406062491020547515, 464059408536090948772927,
  1448107613581326533178519, 573971611640592631030834, 1464853240091258506723217,
  683625735573324497391010, 1563803954567209688082199, 793507574431169990365634,
  1684676847263566320917937, 903450139544473670186452, 1794589134461127471783035,
  1013362342869692043962707, 134336382489521380008319, 1118371041931283915682073,
  35980301872280236704999, 1227706324570034693075951, 354145607442742671460043],
  [1118371041931283915682073, 35980301872280236704999, 1118371041931283915682073,
  35980301872280236704999, 1227706324570034693075951, 354145607442742671460043,
  1338195406062491020547515, 464059408536090948772927, 1448107613581326533178519,
  573971611640592631030834, 1464853240091258506723217, 683625735573324497391010,
  1563803954567209688082199, 793507574431169990365634, 1684676847263566320917937,
  903450139544473670186452, 1794589134461127471783035, 1013362342869692043962707,
  134336382489521380008319], [903450139544473670186452, 1794589134461127471783035,
  903450139544473670186452, 1794589134461127471783035, 1013362342869692043962707,
  134336382489521380008319, 1118371041931283915682073, 35980301872280236704999,
  1227706324570034693075951, 354145607442742671460043, 1338195406062491020547515,
  464059408536090948772927, 1448107613581326533178519, 573971611640592631030834,
  1464853240091258506723217, 683625735573324497391010, 1563803954567209688082199,
  793507574431169990365634, 1684676847263566320917937], [683625735573324497391010,
  1563803954567209688082199, 683625735573324497391010, 1563803954567209688082199,
  793507574431169990365634, 1684676847263566320917937, 903450139544473670186452,
  1794589134461127471783035, 1013362342869692043962707, 134336382489521380008319,
  1118371041931283915682073, 35980301872280236704999, 1227706324570034693075951,
  354145607442742671460043, 1338195406062491020547515, 464059408536090948772927,
  1448107613581326533178519, 573971611640592631030834, 1464853240091258506723217],
  [464059408536090948772927, 1448107613581326533178519, 464059408536090948772927,
  1448107613581326533178519, 573971611640592631030834, 1464853240091258506723217,
  683625735573324497391010, 1563803954567209688082199, 793507574431169990365634,
  1684676847263566320917937, 903450139544473670186452, 1794589134461127471783035,
  1013362342869692043962707, 134336382489521380008319, 1118371041931283915682073,
  35980301872280236704999, 1227706324570034693075951, 354145607442742671460043,
  1338195406062491020547515]]

private def gridCore : List (List (List (List ℕ))) := decodeGrid dataCore

private def gridNeutral : List (List (List (List ℕ))) := decodeGrid dataNeutral

set_option maxRecDepth 100000 in
private theorem gridCheckCore : gridCheck gridCore = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gridCheckNeutral : gridCheck gridNeutral = true := by
  decide +kernel

private def rawEnd (c : Bool) (p : ℕ × ℕ × Bool) : ℕ := if c = p.2.2 then p.1 else p.2.1

private def rawFoot (c : Bool) (x : ℕ) : Bool := portData.any fun p => conf x (rawEnd c p)

/-- The endpoints of the private pairs. -/
private def endpoints : List ℕ := [false, true].flatMap fun c => portData.map (rawEnd c)

/-- The five words of the auxiliary set that are confusable with an endpoint of a private
pair. -/
private def activeWords : List ℕ := [380, 6517, 6555, 7297, 8342]

private def coreWords : List ℕ := gridWords gridCore

private def neutralWords : List ℕ := gridWords gridNeutral

/-- No word of the cell of `G` with indices `x`, `y`, `z` is confusable with `e`. -/
private def farCell (G : List (List (List (List ℕ)))) (e x y z : ℕ) : Bool :=
  (cell G x y z).all fun t => !conf (t + 19 * z + 361 * y + 6859 * x) e

/-- No word of `G` is confusable with `e`; only the 27 cells whose indices differ by `-1`, `0`
or `1` from the base-19 digits of index 3, 2 and 1 of `e` are inspected. -/
private def farCheck (G : List (List (List (List ℕ)))) (e : ℕ) : Bool :=
  shifts.all fun dx => shifts.all fun dy => shifts.all fun dz =>
    farCell G e ((digit e 3 + dx) % 19) ((digit e 2 + dy) % 19) ((digit e 1 + dz) % 19)

private theorem digitConf_symm : ∀ a < 19, ∀ b < 19,
    digitConf a b = true → digitConf b a = true := by
  decide +kernel

private theorem not_conf_of_farCheck {G : List (List (List (List ℕ)))}
    (hG : gridCheck G = true) {e : ℕ} (h : farCheck G e = true) {u : ℕ}
    (hu : u ∈ gridWords G) : conf u e = false := by
  have hS : Shape G := shape_of_gridShape (by
    simp only [gridCheck, Bool.and_eq_true] at hG
    exact hG.1)
  obtain ⟨x, hx, y, hy, z, hz, t, ht, rfl⟩ := mem_gridWords hS hu
  rw [← Bool.not_eq_true]
  intro hc
  have hc' := hc
  obtain ⟨d0, d1, d2, d3⟩ := digit_word (hS.digit x hx y hy z hz t ht) hx hy hz
  simp only [conf, Bool.and_eq_true, d0, d1, d2, d3] at hc'
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := hc'
  obtain ⟨dx, hdx, ex⟩ :=
    digitConf_shift _ (digit_lt e 3) _ hx (digitConf_symm _ hx _ (digit_lt e 3) h3)
  obtain ⟨dy, hdy, ey⟩ :=
    digitConf_shift _ (digit_lt e 2) _ hy (digitConf_symm _ hy _ (digit_lt e 2) h2)
  obtain ⟨dz, hdz, ez⟩ :=
    digitConf_shift _ (digit_lt e 1) _ hz (digitConf_symm _ hz _ (digit_lt e 1) h1)
  simp only [farCheck, List.all_eq_true] at h
  have hn := h dx hdx dy hdy dz hdz
  rw [← ex, ← ey, ← ez] at hn
  have ht' := List.all_eq_true.mp hn t ht
  simp [hc] at ht'

set_option maxRecDepth 100000 in
private theorem wordsCheck : coreWords.IsChain (· < ·) ∧ coreWords.length = 7664 ∧
    neutralWords.IsChain (· < ·) ∧ neutralWords.length = 7661 := by
  decide +kernel

private theorem farCheckCore : endpoints.all (fun e => farCheck gridCore e) = true := by
  decide +kernel

private theorem farCheckNeutral :
    (endpoints ++ activeWords).all (fun e => farCheck gridNeutral e) = true := by
  decide +kernel

private theorem activeCheck : activeWords.IsChain (· < ·) ∧
    activeWords.all (fun u => activeWords.all fun v => !conf u v || u == v) = true ∧
    activeWords.all (fun x => !(rawFoot false x && rawFoot true x)) = true := by
  decide +kernel

private theorem portsCheck : ∀ p q : Fin portData.length, ∀ c : Bool,
    conf (rawEnd c portData[p]) (rawEnd c portData[q]) = true → p = q := by
  decide +kernel

private theorem sideCheck : ∀ p q : Fin portData.length,
    conf (rawEnd portData[p].2.2 portData[p]) (rawEnd portData[q].2.2 portData[q]) = true →
      p = q := by
  decide +kernel

private theorem mem_endpoints (c : Bool) (p : Fin portData.length) :
    rawEnd c portData[p] ∈ endpoints := by
  simp only [endpoints, List.mem_flatMap, List.mem_map]
  exact ⟨c, by cases c <;> simp, _, List.getElem_mem _, rfl⟩

private theorem eq_index {l : List ℕ} (hl : l.IsChain (· < ·))
    (hconf : ∀ u ∈ l, ∀ v ∈ l, conf u v = true → u = v) {i j : Fin l.length}
    (h : conf l[i] l[j] = true) : i = j :=
  Fin.ext ((List.Nodup.getElem_inj_iff (hl.pairwise.imp Nat.ne_of_lt)).mp
    (hconf _ (List.getElem_mem _) _ (List.getElem_mem _) h))

private def auxSource : Fin neutralWords.length ⊕ Fin activeWords.length → ℕ :=
  Sum.elim (fun i => neutralWords[i]) (fun i => activeWords[i])

private theorem neutral_not_conf {i : Fin neutralWords.length} {e : ℕ}
    (he : e ∈ endpoints ++ activeWords) : conf neutralWords[i.1] e = false :=
  not_conf_of_farCheck gridCheckNeutral (List.all_eq_true.mp farCheckNeutral e he)
    (List.getElem_mem _)

private theorem auxSource_sep {i j : Fin neutralWords.length ⊕ Fin activeWords.length}
    (h : conf (auxSource i) (auxSource j) = true) : i = j := by
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg Sum.inl (eq_index wordsCheck.2.2.1
      (fun u hu v hv => eq_of_gridCheck gridCheckNeutral hu hv) h)
  · have hn := neutral_not_conf (i := i) (List.mem_append_right _ (List.getElem_mem j.isLt))
    exact absurd h (by simp [auxSource, hn])
  · have hn := neutral_not_conf (i := j) (List.mem_append_right _ (List.getElem_mem i.isLt))
    have hs : conf neutralWords[j.1] activeWords[i.1] = true := by
      simp only [conf, Bool.and_eq_true] at h ⊢
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      exact ⟨⟨⟨digitConf_symm _ (digit_lt _ _) _ (digit_lt _ _) h0,
        digitConf_symm _ (digit_lt _ _) _ (digit_lt _ _) h1⟩,
        digitConf_symm _ (digit_lt _ _) _ (digit_lt _ _) h2⟩,
        digitConf_symm _ (digit_lt _ _) _ (digit_lt _ _) h3⟩
    exact absurd hs (by simp [hn])
  · refine congrArg Sum.inr (eq_index activeCheck.1 (fun u hu v hv huv => ?_) h)
    have hh := List.all_eq_true.mp (List.all_eq_true.mp activeCheck.2.1 u hu) v hv
    simpa [huv] using hh

private theorem rawFoot_of_conf {c : Bool} {x : ℕ} {p : Fin portData.length}
    (h : conf x (rawEnd c portData[p]) = true) : rawFoot c x = true :=
  List.any_eq_true.mpr ⟨_, List.getElem_mem _, h⟩

private def c19BaseTuple : ValidTuple 19 4 bpzC19Pi1 where
  B := Fin coreWords.length
  P := Fin portData.length
  N := Fin neutralWords.length
  A := Fin activeWords.length
  core i := decode coreWords[i]
  endpoint c p := decode (rawEnd c portData[p])
  side p := portData[p].2.2
  aux i := decode (auxSource i)
  label i := rawFoot true activeWords[i]
  core_sep h := eq_index wordsCheck.1 (fun u hu v hv => eq_of_gridCheck gridCheckCore hu hv)
    (conf_of_near h)
  core_endpoint i c p h := by
    have hn := not_conf_of_farCheck gridCheckCore
      (List.all_eq_true.mp farCheckCore _ (mem_endpoints c p)) (List.getElem_mem i.isLt)
    exact Bool.false_ne_true (hn.symm.trans (conf_of_near h))
  endpoint_sep h := portsCheck _ _ _ (conf_of_near h)
  side_sep h := sideCheck _ _ (conf_of_near h)
  aux_sep h := auxSource_sep (conf_of_near h)
  neutral_far i c p h := by
    have hn := neutral_not_conf (i := i) (List.mem_append_left _ (mem_endpoints c p))
    exact Bool.false_ne_true (hn.symm.trans (conf_of_near h))
  label_eq := by
    intro i c p h
    have h' := conf_of_near h
    cases c
    · have hf : rawFoot false activeWords[i.1] = true := rawFoot_of_conf h'
      have hh := List.all_eq_true.mp activeCheck.2.2 _ (List.getElem_mem i.isLt)
      simp only [hf, Bool.true_and, Bool.not_eq_true'] at hh
      exact hh
    · exact rawFoot_of_conf h'
  card_code := by
    rw [Fintype.card_fin, Fintype.card_fin, wordsCheck.2.1]
    rfl
  card_pairs := rfl
  card_aux := by
    rw [Fintype.card_fin, Fintype.card_fin, wordsCheck.2.2.2]
    rfl
  card_neutral := by
    rw [Fintype.card_fin, wordsCheck.2.2.2]
    rfl

/-- **Buys–Polak–Zuiddam code for the nineteen-cycle in dimension 16384.** Let $c$ be the code
coordinate of the $4096$-block nineteen-cycle profile $\pi_{4096}$ of Buys–Polak–Zuiddam. There
is a finite set of words of length $16384$ over $\mathbb{Z}/19\mathbb{Z}$ that is an independent
code for the $19$-cycle and has exactly $\max(c, 0)$ elements.

Source: BPZ, arXiv:2607.29681, nineteen-cycle construction in dimension 16384. -/
theorem bpz2026CycleNineteenConstruction :
  ∃ A : Finset (Fin 16384 → ZMod 19), IsCycleCode 19 A ∧ A.card = bpzC19Pi4096.code.toNat
    := by
  obtain ⟨T⟩ := ValidTuple.nonempty_squareIter ⟨c19BaseTuple⟩ 12
  exact T.exists_code

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
