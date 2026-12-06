/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyOneConstruction

/-!
# The Buys–Polak–Zuiddam lower bound for the nineteen-cycle

This file defines the one-block and 4096-block nineteen-cycle profiles `bpzC19Pi1` and
`bpzC19Pi4096` of Buys, Polak and Zuiddam and proves the root-rate bound
`bpz2026CycleNineteenLowerBound`.

The proof works with gadgets in a strong power of the nineteen-cycle: a code split into core
words and ports, each port having two endpoints, and an auxiliary set split into neutral words,
confusable with no endpoint, and active words carrying a label, confusable only with endpoints
of that label. Two gadgets of lengths `m` and `n` combine into a gadget of length `m + n`,
whose words are concatenations, and the four counts combine by the BPZ profile product.

The starting gadget lies in the fourth strong power. Its code consists of the 7666 words
`(⌊(2a + 1)/807⌋, ⌊17a/361⌋, ⌊17a/19⌋, 2a)` modulo `19` for `a < 7666`; two words of this
form are never confusable, because for every difference `0 < d < 7666` of their indices some
coordinate changes by an amount that is not `-1`, `0` or `1` modulo `19`. It has two ports, at
the indices `7262` and `7581`. The auxiliary set is a second code of the same kind with other
offsets, with coordinates permuted, negated and translated; five of its words are active and
none of them is confusable with endpoints of both labels. Its profile is exactly `bpzC19Pi1`.
Twelve squarings then give a code of length `16384` whose size is the code coordinate of
`bpzC19Pi4096`, and `cycleConstruction_implies_lowerBound` gives the bound. The starting gadget
is not claimed to be the authors' own.

## References

* Pjotr Buys, Sven Polak and Jeroen Zuiddam, *Lean-verified lower bounds for the Shannon
  capacity of odd cycles*, arXiv:2607.29681v1 (2026), the nineteen-cycle profile, the profile
  product and the exact nineteen-cycle root rate.
* Gao arXiv:2607.27869, for the valid-tuple product used by Buys, Polak and Zuiddam.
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

/-! ### Confusability in strong powers of the nineteen-cycle -/

/-- An element of `ZMod 19` that is `-1`, `0` or `1`. -/
private abbrev Near (x : ZMod 19) : Prop := x = -1 ∨ x = 0 ∨ x = 1

/-- Two words of length `n` over `ZMod 19` are confusable when every coordinate difference is
`-1`, `0` or `1`. -/
private abbrev Conf {n : ℕ} (u v : Fin n → ZMod 19) : Prop := ∀ i, Near (u i - v i)

private theorem near_of_near_neg (x : ZMod 19) : Near (-x) → Near x := by
  revert x
  decide

private theorem Conf.refl {n : ℕ} (u : Fin n → ZMod 19) : Conf u u :=
  fun _ => Or.inr (Or.inl (sub_self _))

private theorem Conf.symm {n : ℕ} {u v : Fin n → ZMod 19} (h : Conf u v) : Conf v u :=
  fun i => near_of_near_neg _ (by rw [neg_sub]; exact h i)

private theorem Conf.append {m n : ℕ} {u u' : Fin m → ZMod 19} {v v' : Fin n → ZMod 19}
    (h : Conf (Fin.append u v) (Fin.append u' v')) : Conf u u' ∧ Conf v v' :=
  ⟨fun i => by simpa only [Fin.append_left] using h (Fin.castAdd n i),
    fun i => by simpa only [Fin.append_right] using h (Fin.natAdd m i)⟩

private theorem bool_false_of_eq_not {t u : Bool} (h₁ : t = !u) (h₂ : u = t) : False := by
  cases t <;> cases u <;> simp_all

/-! ### Gadgets and their product -/

/-- A gadget in the `n`-th strong power of the nineteen-cycle. The code consists of the core
words and of the endpoint `false` of every port; the auxiliary set consists of the neutral and
the active words. -/
private structure Gadget (n : ℕ) where
  B : Type
  P : Type
  N : Type
  A : Type
  instB : Fintype B
  instP : Fintype P
  instN : Fintype N
  instA : Fintype A
  core : B → Fin n → ZMod 19
  port : Bool → P → Fin n → ZMod 19
  neu : N → Fin n → ZMod 19
  act : A → Fin n → ZMod 19
  label : A → Bool
  core_core : ∀ {i j}, Conf (core i) (core j) → i = j
  core_port : ∀ i c p, ¬ Conf (core i) (port c p)
  port_port : ∀ {b c p q}, Conf (port b p) (port c q) → p = q
  neu_neu : ∀ {x y}, Conf (neu x) (neu y) → x = y
  act_act : ∀ {a b}, Conf (act a) (act b) → a = b
  neu_act : ∀ x a, ¬ Conf (neu x) (act a)
  neu_port : ∀ x c p, ¬ Conf (neu x) (port c p)
  act_port : ∀ {a c p}, Conf (act a) (port c p) → label a = c

namespace Gadget

attribute [local instance] instB instP instN instA

variable {m n : ℕ}

/-- The four counts of a gadget: code size, number of ports, auxiliary size and number of
neutral words. -/
private def counts (T : Gadget n) : BPZProfile :=
  ⟨Fintype.card (T.B ⊕ T.P), Fintype.card T.P, Fintype.card (T.N ⊕ T.A), Fintype.card T.N⟩

/-- The product of two gadgets. A core word is a pair of core words, or an active word next to
the endpoint of its label, or the endpoint opposite to the label next to an active word. A port
is a neutral word next to a port, on either side. -/
private def mul (T : Gadget m) (U : Gadget n) : Gadget (m + n) where
  B := (T.B × U.B) ⊕ (T.A × U.P) ⊕ (T.P × U.A)
  P := (T.N × U.P) ⊕ (T.P × U.N)
  N := (T.N × U.N) ⊕ (T.A × U.A)
  A := (T.N × U.A) ⊕ (T.A × U.N)
  instB := inferInstance
  instP := inferInstance
  instN := inferInstance
  instA := inferInstance
  core
    | .inl (i, j) => Fin.append (T.core i) (U.core j)
    | .inr (.inl (a, p)) => Fin.append (T.act a) (U.port (T.label a) p)
    | .inr (.inr (p, b)) => Fin.append (T.port (!U.label b) p) (U.act b)
  port c
    | .inl (x, p) => Fin.append (T.neu x) (U.port c p)
    | .inr (p, y) => Fin.append (T.port c p) (U.neu y)
  neu
    | .inl (x, y) => Fin.append (T.neu x) (U.neu y)
    | .inr (a, b) => Fin.append (T.act a) (U.act b)
  act
    | .inl (x, b) => Fin.append (T.neu x) (U.act b)
    | .inr (a, y) => Fin.append (T.act a) (U.neu y)
  label
    | .inl (_, b) => U.label b
    | .inr (a, _) => T.label a
  core_core := by
    rintro (⟨i, j⟩ | ⟨a, p⟩ | ⟨p, b⟩) (⟨i', j'⟩ | ⟨a', p'⟩ | ⟨p', b'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Conf.append h
    · rw [T.core_core h₁, U.core_core h₂]
    · exact (U.core_port _ _ _ h₂).elim
    · exact (T.core_port _ _ _ h₁).elim
    · exact (U.core_port _ _ _ h₂.symm).elim
    · rw [T.act_act h₁, U.port_port h₂]
    · exact (bool_false_of_eq_not (T.act_port h₁) (U.act_port h₂.symm)).elim
    · exact (T.core_port _ _ _ h₁.symm).elim
    · exact (bool_false_of_eq_not (T.act_port h₁.symm) (U.act_port h₂)).elim
    · rw [T.port_port h₁, U.act_act h₂]
  core_port := by
    rintro (⟨i, j⟩ | ⟨a, q⟩ | ⟨q, b⟩) c (⟨x, p⟩ | ⟨p, y⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Conf.append h
    · exact U.core_port _ _ _ h₂
    · exact T.core_port _ _ _ h₁
    · exact T.neu_act _ _ h₁.symm
    · exact U.neu_port _ _ _ h₂.symm
    · exact T.neu_port _ _ _ h₁.symm
    · exact U.neu_act _ _ h₂.symm
  port_port := by
    rintro b c (⟨x, p⟩ | ⟨p, y⟩) (⟨x', p'⟩ | ⟨p', y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Conf.append h
    · rw [T.neu_neu h₁, U.port_port h₂]
    · exact (T.neu_port _ _ _ h₁).elim
    · exact (T.neu_port _ _ _ h₁.symm).elim
    · rw [T.port_port h₁, U.neu_neu h₂]
  neu_neu := by
    rintro (⟨x, y⟩ | ⟨a, b⟩) (⟨x', y'⟩ | ⟨a', b'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Conf.append h
    · rw [T.neu_neu h₁, U.neu_neu h₂]
    · exact (T.neu_act _ _ h₁).elim
    · exact (T.neu_act _ _ h₁.symm).elim
    · rw [T.act_act h₁, U.act_act h₂]
  act_act := by
    rintro (⟨x, b⟩ | ⟨a, y⟩) (⟨x', b'⟩ | ⟨a', y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Conf.append h
    · rw [T.neu_neu h₁, U.act_act h₂]
    · exact (T.neu_act _ _ h₁).elim
    · exact (T.neu_act _ _ h₁.symm).elim
    · rw [T.act_act h₁, U.neu_neu h₂]
  neu_act := by
    rintro (⟨x, y⟩ | ⟨a, b⟩) (⟨x', b'⟩ | ⟨a', y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Conf.append h
    · exact U.neu_act _ _ h₂
    · exact T.neu_act _ _ h₁
    · exact T.neu_act _ _ h₁.symm
    · exact U.neu_act _ _ h₂.symm
  neu_port := by
    rintro (⟨x, y⟩ | ⟨a, b⟩) c (⟨x', p⟩ | ⟨p, y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Conf.append h
    · exact U.neu_port _ _ _ h₂
    · exact T.neu_port _ _ _ h₁
    · exact T.neu_act _ _ h₁.symm
    · exact U.neu_act _ _ h₂.symm
  act_port := by
    rintro (⟨x, b⟩ | ⟨a, y⟩) c (⟨x', p⟩ | ⟨p, y'⟩) h <;>
      obtain ⟨h₁, h₂⟩ := Conf.append h
    · exact U.act_port h₂
    · exact (T.neu_port _ _ _ h₁).elim
    · exact (T.neu_act _ _ h₁.symm).elim
    · exact T.act_port h₁

private theorem counts_mul (T : Gadget m) (U : Gadget n) :
    (T.mul U).counts = T.counts.star U.counts := by
  dsimp only [counts, mul, BPZProfile.star]
  simp only [Fintype.card_sum, Fintype.card_prod, BPZProfile.mk.injEq]
  push_cast
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The code of a gadget: its core words and the endpoints `false` of its ports. -/
private def codeWord (T : Gadget n) : T.B ⊕ T.P → Fin n → ZMod 19 :=
  Sum.elim T.core (T.port false)

private theorem codeWord_eq_of_conf (T : Gadget n) {i j : T.B ⊕ T.P}
    (h : Conf (T.codeWord i) (T.codeWord j)) : i = j := by
  rcases i with i | p <;> rcases j with j | q
  · rw [T.core_core h]
  · exact (T.core_port _ _ _ h).elim
  · exact (T.core_port _ _ _ h.symm).elim
  · rw [T.port_port h]

private theorem exists_code (T : Gadget n) :
    ∃ C : Finset (Fin n → ZMod 19), IsCycleCode 19 C ∧ C.card = Fintype.card (T.B ⊕ T.P) := by
  let e : T.B ⊕ T.P ↪ (Fin n → ZMod 19) :=
    ⟨T.codeWord, fun i j h => T.codeWord_eq_of_conf (h ▸ Conf.refl _)⟩
  refine ⟨Finset.univ.map e, isCycleCode_iff_eq_of_confusable.mpr ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
    exact congrArg e (T.codeWord_eq_of_conf hab)
  · rw [Finset.card_map, Finset.card_univ]

private theorem exists_squareIter :
    ∀ (k : ℕ) {n : ℕ} (T : Gadget n),
      ∃ U : Gadget (2 ^ k * n), U.counts = bpzProfileSquareIter k T.counts
  | 0, n, T => by
    rw [pow_zero, one_mul]
    exact ⟨T, rfl⟩
  | k + 1, n, T => by
    obtain ⟨U, hU⟩ := exists_squareIter k (T.mul T)
    rw [counts_mul] at hU
    rw [show 2 ^ (k + 1) * n = 2 ^ k * (n + n) by ring]
    exact ⟨U, hU⟩

end Gadget

/-! ### An explicit code and the differences of its indices -/

/-- The multipliers of the four coordinates of a code word. -/
private def coef : Fin 4 → ℕ := ![2, 17, 17, 2]

/-- The divisors of the four coordinates of a code word. -/
private def modulus : Fin 4 → ℕ := ![807, 361, 19, 1]

/-- The word with index `a` and offsets `off`: its coordinate `i` is
`⌊(coef i * a + off i) / modulus i⌋` modulo `19`. -/
private def word (off : Fin 4 → ℕ) (a : ℕ) : Fin 4 → ZMod 19 :=
  fun i => ((coef i * a + off i) / modulus i : ℕ)

/-- Whether a natural number is `-1`, `0` or `1` modulo `19`. -/
private def nearNat (n : ℕ) : Bool := n % 19 == 0 || n % 19 == 1 || n % 19 == 18

private theorem near_iff_nearNat (n : ℕ) : Near (n : ZMod 19) ↔ nearNat n = true := by
  rw [← ZMod.natCast_mod n 19]
  have hlt : n % 19 < 19 := Nat.mod_lt _ (by norm_num)
  unfold nearNat
  generalize n % 19 = m at hlt ⊢
  revert m
  decide

/-- Coordinate `i` separates two words whose indices differ by `D`: the change of that
coordinate, `⌊coef i * D / modulus i⌋` plus a possible carry, is never `-1`, `0` or `1`
modulo `19`. -/
private def separates (D : ℕ) (i : Fin 4) : Bool :=
  !nearNat (coef i * D / modulus i) &&
    (coef i * D % modulus i == 0 || !nearNat (coef i * D / modulus i + 1))

private theorem separatesCheck :
    (List.range 7666).all (fun D => D == 0 || (List.finRange 4).any (separates D)) = true := by
  decide +kernel

private theorem exists_separates {D : ℕ} (h0 : 0 < D) (hD : D < 7666) :
    ∃ i, separates D i = true := by
  have h := List.all_eq_true.mp separatesCheck D (List.mem_range.mpr hD)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and] at h
  exact h.resolve_left (by omega)

private theorem word_sub (off : Fin 4 → ℕ) (a D : ℕ) (i : Fin 4) :
    ∃ ε : ℕ, (ε = 0 ∨ (ε = 1 ∧ coef i * D % modulus i ≠ 0)) ∧
      word off (a + D) i - word off a i = ((coef i * D / modulus i + ε : ℕ) : ZMod 19) := by
  have hm : 0 < modulus i := by fin_cases i <;> decide
  have h := Nat.add_div (a := coef i * a + off i) (b := coef i * D) hm
  refine ⟨if modulus i ≤ (coef i * a + off i) % modulus i + coef i * D % modulus i then 1 else 0,
    ?_, ?_⟩
  · split_ifs with hc
    · refine Or.inr ⟨rfl, fun h0 => ?_⟩
      have := Nat.mod_lt (coef i * a + off i) hm
      omega
    · exact Or.inl rfl
  · simp only [word]
    rw [show coef i * (a + D) + off i = coef i * a + off i + coef i * D by ring, h]
    push_cast
    ring

/-- Two words with the same offsets and distinct indices below `7666` are not confusable. -/
private theorem word_not_conf (off : Fin 4 → ℕ) {a b : ℕ} (hab : a < b) (hb : b < 7666) :
    ¬ Conf (word off b) (word off a) := by
  obtain ⟨D, rfl⟩ : ∃ D, b = a + D := ⟨b - a, by omega⟩
  intro h
  obtain ⟨i, hi⟩ := exists_separates (D := D) (by omega) (by omega)
  obtain ⟨ε, hε, heq⟩ := word_sub off a D i
  have hn := (near_iff_nearNat _).mp (heq ▸ h i)
  simp only [separates, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    beq_iff_eq] at hi
  rcases hε with rfl | ⟨rfl, hne⟩
  · simp_all
  · rcases hi with ⟨_, h0 | h1⟩
    · exact hne h0
    · simp_all

private theorem word_eq_of_conf (off : Fin 4 → ℕ) {a b : ℕ} (ha : a < 7666)
    (hb : b < 7666) (h : Conf (word off a) (word off b)) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (word_not_conf off hab hb h.symm).elim
  · rfl
  · exact (word_not_conf off hba ha h).elim

/-! ### The starting gadget -/

/-- The words of the code. -/
private abbrev mainWord : ℕ → Fin 4 → ZMod 19 := word ![1, 0, 0, 0]

/-- The words from which the auxiliary set is obtained. -/
private abbrev auxBase : ℕ → Fin 4 → ZMod 19 := word ![44, 313, 3, 0]

/-- The auxiliary words: the words `auxBase b` with coordinates permuted, negated and
translated. -/
private def auxWord (b : ℕ) : Fin 4 → ZMod 19 :=
  ![18 - auxBase b 0, 17 - auxBase b 2, auxBase b 1, auxBase b 3 + 15]

private theorem auxBase_conf {a b : ℕ} (h : Conf (auxWord a) (auxWord b)) :
    Conf (auxBase a) (auxBase b) := by
  have h0 : Near ((18 - auxBase a 0) - (18 - auxBase b 0)) := h 0
  have h1 : Near ((17 - auxBase a 2) - (17 - auxBase b 2)) := h 1
  have h2 : Near (auxBase a 1 - auxBase b 1) := h 2
  have h3 : Near ((auxBase a 3 + 15) - (auxBase b 3 + 15)) := h 3
  rw [sub_sub_sub_cancel_left, ← neg_sub] at h0 h1
  rw [add_sub_add_right_eq_sub] at h3
  intro i
  fin_cases i
  · exact near_of_near_neg (auxBase a 0 - auxBase b 0) h0
  · exact h2
  · exact near_of_near_neg (auxBase a 2 - auxBase b 2) h1
  · exact h3

private theorem aux_eq_of_conf {a b : ℕ} (ha : a < 7666) (hb : b < 7666)
    (h : Conf (auxWord a) (auxWord b)) : a = b :=
  word_eq_of_conf _ ha hb (auxBase_conf h)

/-- The residue of coordinate `i` of `word off a`, as a natural number below `19`. -/
private def wordNat (off : Fin 4 → ℕ) (a : ℕ) (i : Fin 4) : ℕ :=
  (coef i * a + off i) / modulus i % 19

private theorem wordNat_lt (off : Fin 4 → ℕ) (a : ℕ) (i : Fin 4) : wordNat off a i < 19 :=
  Nat.mod_lt _ (by norm_num)

private theorem word_eq_cast (off : Fin 4 → ℕ) (a : ℕ) :
    word off a = fun i => (wordNat off a i : ZMod 19) := by
  funext i
  simp only [word, wordNat, ZMod.natCast_mod]

/-- The residues of the auxiliary word `auxWord b`, as natural numbers below `19`. -/
private def auxNat (b : ℕ) : Fin 4 → ℕ :=
  ![(37 - wordNat ![44, 313, 3, 0] b 0) % 19, (36 - wordNat ![44, 313, 3, 0] b 2) % 19,
    wordNat ![44, 313, 3, 0] b 1, (wordNat ![44, 313, 3, 0] b 3 + 15) % 19]

private theorem auxWord_eq_cast (b : ℕ) : auxWord b = fun i => (auxNat b i : ZMod 19) := by
  have hw := congrFun (word_eq_cast ![44, 313, 3, 0] b)
  have h0 := wordNat_lt ![44, 313, 3, 0] b 0
  have h2 := wordNat_lt ![44, 313, 3, 0] b 2
  funext i
  fin_cases i
  · change 18 - word ![44, 313, 3, 0] b 0 =
      (((37 - wordNat ![44, 313, 3, 0] b 0) % 19 : ℕ) : ZMod 19)
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), hw 0]
    rfl
  · change 17 - word ![44, 313, 3, 0] b 2 =
      (((36 - wordNat ![44, 313, 3, 0] b 2) % 19 : ℕ) : ZMod 19)
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), hw 2]
    rfl
  · exact hw 1
  · change word ![44, 313, 3, 0] b 3 + 15 =
      (((wordNat ![44, 313, 3, 0] b 3 + 15) % 19 : ℕ) : ZMod 19)
    rw [ZMod.natCast_mod, Nat.cast_add, hw 3]
    rfl

/-- Whether two vectors of residues below `19` are confusable. -/
private def confNat (u v : Fin 4 → ℕ) : Bool :=
  (List.finRange 4).all fun i => nearNat (u i + 19 - v i)

private theorem conf_cast_iff (u v : Fin 4 → ℕ) (hv : ∀ i, v i < 19) :
    Conf (fun i => (u i : ZMod 19)) (fun i => (v i : ZMod 19)) ↔ confNat u v = true := by
  simp only [Conf, confNat, List.all_eq_true, List.mem_finRange, forall_const]
  refine forall_congr' fun i => ?_
  rw [← near_iff_nearNat, Nat.cast_sub (by have := hv i; omega), Nat.cast_add,
    ZMod.natCast_self, add_zero]

/-- The indices of the code words that are endpoints `false` of the two ports. -/
private def portIndex : Fin 2 → ℕ := ![7262, 7581]

/-- The residues of the endpoints `true` of the two ports. -/
private def portPartner : Fin 2 → Fin 4 → ℕ := ![![18, 18, 18, 8], ![18, 14, 0, 0]]

/-- The endpoints of the two ports. -/
private def portWord (c : Bool) (p : Fin 2) : Fin 4 → ZMod 19 :=
  if c then fun i => (portPartner p i : ZMod 19) else mainWord (portIndex p)

/-- The residues of the endpoints of the two ports. -/
private def portNat (c : Bool) (p : Fin 2) : Fin 4 → ℕ :=
  if c then portPartner p else wordNat ![1, 0, 0, 0] (portIndex p)

private theorem portIndex_eq (p : Fin 2) : portIndex p = 7262 ∨ portIndex p = 7581 := by
  revert p
  decide

private theorem portPartner_lt (p : Fin 2) (i : Fin 4) : portPartner p i < 19 := by
  revert p i
  decide

private theorem portWord_sep :
    ∀ (b c : Bool) (p q : Fin 2), Conf (portWord b p) (portWord c q) → p = q := by
  decide +kernel

private theorem conf_aux_port_iff (x : ℕ) (c : Bool) (p : Fin 2) :
    Conf (auxWord x) (portWord c p) ↔ confNat (auxNat x) (portNat c p) = true := by
  rw [auxWord_eq_cast]
  cases c
  · change Conf _ (word ![1, 0, 0, 0] (portIndex p)) ↔ _
    rw [word_eq_cast]
    exact conf_cast_iff _ _ (wordNat_lt _ _)
  · exact conf_cast_iff _ _ (portPartner_lt p)

/-- Whether the auxiliary word `auxWord x` is confusable with an endpoint `c` of some port. -/
private def rawFoot (c : Bool) (x : ℕ) : Bool :=
  decide (∃ p : Fin 2, confNat (auxNat x) (portNat c p) = true)

private theorem rawFoot_of_conf {x : ℕ} {c : Bool} {p : Fin 2}
    (h : Conf (auxWord x) (portWord c p)) : rawFoot c x = true :=
  decide_eq_true ⟨p, (conf_aux_port_iff x c p).mp h⟩

/-- The indices of the core words. -/
private def coreSet : Finset ℕ := Finset.range 7666 \ {7262, 7581}

/-- The indices of the five active auxiliary words. -/
private def activeSet : Finset ℕ := {2, 785, 7644, 7649, 7650}

/-- The indices of the neutral auxiliary words. -/
private def neutralSet : Finset ℕ := Finset.range 7666 \ activeSet

private theorem mem_coreSet {a : ℕ} : a ∈ coreSet ↔ a < 7666 ∧ a ≠ 7262 ∧ a ≠ 7581 := by
  simp [coreSet]

private theorem mem_neutralSet {x : ℕ} : x ∈ neutralSet ↔ x < 7666 ∧ x ∉ activeSet := by
  simp [neutralSet]

private theorem corePortCheck : (List.range 7666).all (fun a => decide (∀ p : Fin 2,
    confNat (wordNat ![1, 0, 0, 0] a) (portPartner p) = true → a = portIndex p)) = true := by
  decide +kernel

private theorem neutralCheck : (List.range 7666).all (fun x =>
    decide (x ∈ activeSet) || !(rawFoot false x || rawFoot true x)) = true := by
  decide +kernel

private theorem activeCheck :
    ∀ a ∈ activeSet, a < 7666 ∧ (rawFoot false a && rawFoot true a) = false := by
  decide +kernel

private theorem core_core {a b : ℕ} (ha : a ∈ coreSet) (hb : b ∈ coreSet)
    (h : Conf (mainWord a) (mainWord b)) : a = b :=
  word_eq_of_conf _ (mem_coreSet.mp ha).1 (mem_coreSet.mp hb).1 h

private theorem core_port {a : ℕ} (ha : a ∈ coreSet) (c : Bool) (p : Fin 2) :
    ¬ Conf (mainWord a) (portWord c p) := by
  obtain ⟨hlt, h₁, h₂⟩ := mem_coreSet.mp ha
  intro h
  have hne : a ≠ portIndex p := by rcases portIndex_eq p with e | e <;> rw [e] <;> assumption
  cases c
  · have hp : portIndex p < 7666 := by rcases portIndex_eq p with e | e <;> rw [e] <;> norm_num
    exact hne (word_eq_of_conf _ hlt hp h)
  · change Conf (word ![1, 0, 0, 0] a) (fun i => (portPartner p i : ZMod 19)) at h
    rw [word_eq_cast, conf_cast_iff _ _ (portPartner_lt p)] at h
    have hc := List.all_eq_true.mp corePortCheck a (List.mem_range.mpr hlt)
    exact hne (of_decide_eq_true hc p h)

private theorem neutral_active {x a : ℕ} (hx : x ∈ neutralSet) (ha : a ∈ activeSet) :
    ¬ Conf (auxWord x) (auxWord a) := fun h => by
  obtain ⟨hlt, hna⟩ := mem_neutralSet.mp hx
  rw [aux_eq_of_conf hlt (activeCheck a ha).1 h] at hna
  exact hna ha

private theorem neutral_port {x : ℕ} (hx : x ∈ neutralSet) (c : Bool) (p : Fin 2) :
    ¬ Conf (auxWord x) (portWord c p) := fun h => by
  obtain ⟨hlt, hna⟩ := mem_neutralSet.mp hx
  have hc := List.all_eq_true.mp neutralCheck x (List.mem_range.mpr hlt)
  have hf := rawFoot_of_conf h
  cases c <;> simp_all

private theorem active_port {a : ℕ} (ha : a ∈ activeSet) {c : Bool} {p : Fin 2}
    (h : Conf (auxWord a) (portWord c p)) : rawFoot true a = c := by
  have hf := rawFoot_of_conf h
  have hc := (activeCheck a ha).2
  cases c <;> simp_all

/-- The starting gadget in the fourth strong power of the nineteen-cycle. -/
private def c19Gadget : Gadget 4 where
  B := coreSet
  P := Fin 2
  N := neutralSet
  A := activeSet
  instB := inferInstance
  instP := inferInstance
  instN := inferInstance
  instA := inferInstance
  core i := mainWord i.1
  port := portWord
  neu x := auxWord x.1
  act a := auxWord a.1
  label a := rawFoot true a.1
  core_core := fun {i j} h => Subtype.ext (core_core i.2 j.2 h)
  core_port i := core_port i.2
  port_port := fun {b c p q} h => portWord_sep b c p q h
  neu_neu := fun {x y} h =>
    Subtype.ext (aux_eq_of_conf (mem_neutralSet.mp x.2).1 (mem_neutralSet.mp y.2).1 h)
  act_act := fun {a b} h =>
    Subtype.ext (aux_eq_of_conf (activeCheck _ a.2).1 (activeCheck _ b.2).1 h)
  neu_act x a := neutral_active x.2 a.2
  neu_port x := neutral_port x.2
  act_port := fun {a _ _} h => active_port a.2 h

private theorem c19Gadget_counts : c19Gadget.counts = bpzC19Pi1 := by
  have hB : coreSet.card = 7664 := by
    rw [coreSet, Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff]),
      Finset.card_range]
    rfl
  have hA : activeSet.card = 5 := rfl
  have hN : neutralSet.card = 7661 := by
    rw [neutralSet, Finset.card_sdiff_of_subset (by simp [activeSet, Finset.insert_subset_iff]),
      Finset.card_range, hA]
  dsimp only [Gadget.counts, c19Gadget]
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hB, hN, hA, bpzC19Pi1,
    BPZProfile.mk.injEq]
  norm_num

/-- **Buys–Polak–Zuiddam lower bound for the capacity of the 19-cycle.** Let $c$ be the code
coordinate of BPZ's final nineteen-cycle profile after twelve squarings, and let
$M = \max(c, 0)$. Then $M^{1/16384}$ is at most the Shannon capacity of the $19$-cycle, as an
inequality in $[0, \infty]$.

Source: BPZ, arXiv:2607.29681, exact nineteen-cycle root rate. -/
public theorem bpz2026CycleNineteenLowerBound :
  ENNReal.rpow (bpzC19Pi4096.code.toNat : ENNReal) ((16384 : ℝ)⁻¹) ≤ shannonCapacityCycle 19
    := by
  obtain ⟨U, hU⟩ := Gadget.exists_squareIter 12 c19Gadget
  rw [c19Gadget_counts] at hU
  obtain ⟨C, hC, hcard⟩ := U.exists_code
  have hM : C.card = bpzC19Pi4096.code.toNat := by
    rw [show bpzC19Pi4096 = U.counts from hU.symm, hcard]
    exact (Int.toNat_natCast _).symm
  exact cycleConstruction_implies_lowerBound 19 16384 _ (by norm_num) ⟨C, hC, hM⟩

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
