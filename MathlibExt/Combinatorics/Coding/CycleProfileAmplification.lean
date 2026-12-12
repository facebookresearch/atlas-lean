/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyOneConstruction

/-!
# Amplification of indexed cycle-code certificates

The product proof previously used for the nineteen-cycle applies to every alphabet and block
length. The public bound only requires separation and incidence checks on the initial blocks.
The internal product is kept indexed: no power of a large code needs to be enumerated.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode

/-- **Confusable words on a modular cycle.** Two words are confusable if their difference
in every coordinate is one of $-1,0,1$ modulo $q$.

Source: Buys, Polak and Zuiddam, *Lean-verified lower bounds for the Shannon capacity of odd
cycles*, [arXiv:2607.29681v1, §§1–2, p. 1](https://arxiv.org/pdf/2607.29681v1#page=1), for closed
neighborhoods in strong powers of cycles. The case $q<3$ is not stated there and is covered here. -/
abbrev CycleWordsClose {q n : ℕ} (a b : Fin n → ZMod q) : Prop :=
  ∀ i, a i - b i ∈ ({-1, 0, 1} : Finset (ZMod q))

private theorem near_self {q n : ℕ} (a : Fin n → ZMod q) : CycleWordsClose a a := fun i => by
  simp

private theorem CycleWordsClose.symm {q n : ℕ} {a b : Fin n → ZMod q} (h : CycleWordsClose a b) :
    CycleWordsClose b a := by
  intro i
  have hi := h i
  rw [← neg_sub]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
  rcases hi with hi | hi | hi <;> simp [hi]

/- Concatenated words are confusable only if both halves are. -/
private theorem CycleWordsClose.of_append {q m n : ℕ} {a c : Fin m → ZMod q} {b d : Fin n → ZMod q}
    (h : CycleWordsClose (Fin.append a b) (Fin.append c d)) :
    CycleWordsClose a c ∧ CycleWordsClose b d :=
  ⟨fun i => by simpa using h (Fin.castAdd n i), fun i => by simpa using h (Fin.natAdd m i)⟩

/- A valid tuple with profile `π` in the `n`-th strong power of the `q`-cycle, in indexed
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
  core_sep : ∀ {i j}, CycleWordsClose (core i) (core j) → i = j
  core_endpoint : ∀ i c p, ¬ CycleWordsClose (core i) (endpoint c p)
  endpoint_sep : ∀ {c p p'}, CycleWordsClose (endpoint c p) (endpoint c p') → p = p'
  side_sep : ∀ {p p'}, CycleWordsClose (endpoint (side p) p) (endpoint (side p') p') → p = p'
  aux_sep : ∀ {x y}, CycleWordsClose (aux x) (aux y) → x = y
  neutral_far : ∀ x c p, ¬ CycleWordsClose (aux (.inl x)) (endpoint c p)
  label_eq : ∀ {a c p}, CycleWordsClose (aux (.inr a)) (endpoint c p) → label a = c
  card_code : (Fintype.card B : ℤ) + Fintype.card P = π.code
  card_pairs : (Fintype.card P : ℤ) = π.pairs
  card_aux : (Fintype.card N : ℤ) + Fintype.card A = π.auxiliary
  card_neutral : (Fintype.card N : ℤ) = π.neutral

attribute [local instance] ValidTuple.instB ValidTuple.instP ValidTuple.instN ValidTuple.instA

namespace ValidTuple

variable {q m n : ℕ} {π π' : BPZProfile}

/- Two code words built from a labelled auxiliary word of each factor cannot be confusable:
the labels would have to be both equal and opposite. -/
private theorem not_near_cross (T : ValidTuple q m π) (U : ValidTuple q n π') {a : T.A}
    {p : T.P} {b : U.A} {p' : U.P}
    (h₁ : CycleWordsClose (T.aux (.inr a)) (T.endpoint (!U.label b) p))
    (h₂ : CycleWordsClose (U.endpoint (T.label a) p') (U.aux (.inr b))) : False := by
  have e₁ := T.label_eq h₁
  rw [U.label_eq h₂.symm] at e₁
  simp at e₁

/- The valid-tuple product of Buys, Polak and Zuiddam: the words are concatenations of a word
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
      obtain ⟨h₁, h₂⟩ := CycleWordsClose.of_append h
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
      obtain ⟨h₁, h₂⟩ := CycleWordsClose.of_append h
    · exact U.core_endpoint _ _ _ h₂
    · exact T.core_endpoint _ _ _ h₁
    · exact Sum.inr_ne_inl (T.aux_sep h₁)
    · exact U.neutral_far _ _ _ h₂.symm
    · exact T.neutral_far _ _ _ h₁.symm
    · exact Sum.inr_ne_inl (U.aux_sep h₂)
  endpoint_sep := by
    rintro c (⟨x, p⟩ | ⟨p, y⟩) (⟨x', p'⟩ | ⟨p', y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := CycleWordsClose.of_append h
    · obtain rfl := Sum.inl_injective (T.aux_sep h₁)
      rw [U.endpoint_sep h₂]
    · exact (T.neutral_far _ _ _ h₁).elim
    · exact (T.neutral_far _ _ _ h₁.symm).elim
    · obtain rfl := Sum.inl_injective (U.aux_sep h₂)
      rw [T.endpoint_sep h₁]
  side_sep := by
    rintro (⟨x, p⟩ | ⟨p, y⟩) (⟨x', p'⟩ | ⟨p', y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := CycleWordsClose.of_append h
    · obtain rfl := Sum.inl_injective (T.aux_sep h₁)
      rw [U.side_sep (p := p) (p' := p') h₂]
    · exact (T.neutral_far _ _ _ h₁).elim
    · exact (T.neutral_far _ _ _ h₁.symm).elim
    · obtain rfl := Sum.inl_injective (U.aux_sep h₂)
      rw [T.side_sep (p := p) (p' := p') h₁]
  aux_sep := by
    rintro ((⟨x, y⟩ | ⟨x, y⟩) | (⟨x, y⟩ | ⟨x, y⟩))
      ((⟨x', y'⟩ | ⟨x', y'⟩) | (⟨x', y'⟩ | ⟨x', y'⟩)) h <;>
      obtain ⟨h₁, h₂⟩ := CycleWordsClose.of_append h <;>
      have e₁ := T.aux_sep h₁ <;> have e₂ := U.aux_sep h₂ <;> clear h h₁ h₂ <;> simp_all
  neutral_far := by
    rintro (⟨x, y⟩ | ⟨a, b⟩) c (⟨x', p⟩ | ⟨p, y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := CycleWordsClose.of_append h
    · exact U.neutral_far _ _ _ h₂
    · exact T.neutral_far _ _ _ h₁
    · exact Sum.inr_ne_inl (T.aux_sep h₁)
    · exact Sum.inr_ne_inl (U.aux_sep h₂)
  label_eq := by
    rintro (⟨x, b⟩ | ⟨a, y⟩) c (⟨x', p⟩ | ⟨p, y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := CycleWordsClose.of_append h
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

/- Squaring a valid tuple `k` times gives a valid tuple whose profile is the `k`-fold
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

/- The code of a valid tuple is an independent code with as many words as the code
coordinate of its profile. -/
private theorem exists_code (T : ValidTuple q n π) :
    ∃ C : Finset (Fin n → ZMod q), IsCycleCode q C ∧ C.card = π.code.toNat := by
  let w : T.B ⊕ T.P → Fin n → ZMod q := Sum.elim T.core fun p => T.endpoint (T.side p) p
  have hw : ∀ {i j}, CycleWordsClose (w i) (w j) → i = j := by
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
    have hn : CycleWordsClose (w i) (w j) := fun k => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hab k
    rw [hw hn]
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_sum, ← T.card_code, ← Nat.cast_add,
      Int.toNat_natCast]

end ValidTuple

/-- **Cycle codes from repeated squaring of a certified profile.** Split the base code into
core words and one selected endpoint of each labelled pair. The core is independent and separated
from every endpoint, each fixed-label endpoint family and the selected family are independent, and
the auxiliary code is independent. Neutral auxiliary words meet neither endpoint family; each
other auxiliary word can meet only endpoints of its label. If $p$ records the resulting
code, pair, auxiliary and neutral counts, then $k$ squarings yield an independent code of
length $2^k n$ with the code count of the iterated profile.

Source: Buys, Polak and Zuiddam, *Lean-verified lower bounds for the Shannon capacity of odd
cycles*, [arXiv:2607.29681v1, §2, Theorem 1, pp. 1–2](https://arxiv.org/pdf/2607.29681v1#page=1),
for products of valid tuples, a theorem they attribute to Gao. The indexed sufficient conditions,
which do not require a nonselected endpoint to be confusable with its own parent, are not stated
there and are proved here. -/
theorem exists_cycleCode_of_profile_squaring {q n : ℕ} (p : BPZProfile)
    {B P N A : Type} [Fintype B] [Fintype P] [Fintype N] [Fintype A]
    (core : B → Fin n → ZMod q) (endpoint : Bool → P → Fin n → ZMod q) (side : P → Bool)
    (aux : N ⊕ A → Fin n → ZMod q) (label : A → Bool)
    (hB : ∀ {i j}, CycleWordsClose (core i) (core j) → i = j)
    (hBE : ∀ i c j, ¬ CycleWordsClose (core i) (endpoint c j))
    (hE : ∀ {c i j}, CycleWordsClose (endpoint c i) (endpoint c j) → i = j)
    (hS : ∀ {i j}, CycleWordsClose (endpoint (side i) i) (endpoint (side j) j) → i = j)
    (hX : ∀ {i j}, CycleWordsClose (aux i) (aux j) → i = j)
    (hN : ∀ i c j, ¬ CycleWordsClose (aux (.inl i)) (endpoint c j))
    (hA : ∀ {i c j}, CycleWordsClose (aux (.inr i)) (endpoint c j) → label i = c)
    (baseCount : (Fintype.card B : ℤ) + Fintype.card P = p.code)
    (pairCount : (Fintype.card P : ℤ) = p.pairs)
    (auxCount : (Fintype.card N : ℤ) + Fintype.card A = p.auxiliary)
    (neutralCount : (Fintype.card N : ℤ) = p.neutral) (k : ℕ) :
    ∃ C : Finset (Fin (2 ^ k * n) → ZMod q), IsCycleCode q C ∧
      C.card = (bpzProfileSquareIter k p).code.toNat := by
  let start : ValidTuple q n p := ⟨B, P, N, A, core, endpoint, side, aux, label, hB, hBE, hE, hS,
    hX, hN, hA, baseCount, pairCount, auxCount, neutralCount⟩
  obtain ⟨T⟩ := ValidTuple.nonempty_squareIter ⟨start⟩ k
  exact T.exists_code

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
