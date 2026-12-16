/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.SetTheory.Cardinal.Finite
import CSLibExt.Computability.Languages.PumpingLemma
import Mathlib.Data.Set.Finite.List

/-! # Word-length windows for finite deterministic automata -/

public section

namespace DFA

variable {α σ : Type*} [Finite σ] (M : DFA α σ)

/-- **Shortening a run without changing either endpoint.**
Let a complete deterministic automaton have $p$ states and any input alphabet. Suppose a run
from $s$ on $w$ has length at least $b$. Some word of length in $[b,b+p)$ takes $s$ to the
same endpoint as $w$. The empty word is allowed and takes $s$ to itself.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, Exercises 2.24–2.25, p. 88,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
These exercises ask for accepted-word cutoffs for a DFA with $p$ states. Moving a run into
$[b,b+p)$ while preserving its endpoints over any alphabet is proved here. -/
theorem exists_evalFrom_eq_length_window (s : σ) (w : List α) (b : ℕ) (hw : b ≤ w.length) :
    ∃ v, M.evalFrom s v = M.evalFrom s w ∧ b ≤ v.length ∧ v.length < b + Nat.card σ := by
  classical
  let _ := Fintype.ofFinite σ
  rw [Nat.card_eq_fintype_card]
  let P (n : ℕ) := ∃ v, M.evalFrom s v = M.evalFrom s w ∧ b ≤ v.length ∧ v.length = n
  have hex : ∃ n, P n := ⟨w.length, w, rfl, hw, rfl⟩
  obtain ⟨v, hrun, hv, hmin⟩ := Nat.find_spec hex
  refine ⟨v, hrun, hv, ?_⟩
  by_contra! hbig
  obtain ⟨q, x, y, z, heq, hprefix, hy, hx, _, hz⟩ := M.evalFrom_split (by omega) hrun
  have hshort : M.evalFrom s (x ++ z) = M.evalFrom s w := by rw [M.evalFrom_of_append, hx, hz]
  have hypos := List.length_pos_iff.mpr hy
  have hlen := congrArg List.length heq
  simp only [List.length_append] at hlen
  have hb : b ≤ (x ++ z).length := by simp only [List.length_append]; omega
  have hlt : (x ++ z).length < Nat.find hex := by simp only [List.length_append]; omega
  exact Nat.find_min hex hlt ⟨x ++ z, hshort, hb, rfl⟩

/-- **A short witness for nonemptiness.**
For a complete deterministic automaton with $p$ states over any alphabet, its language is
nonempty exactly when it accepts some word shorter than $p$. Length zero is included: the empty
word is accepted precisely when the start state is accepting.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, Exercise 2.24, p. 88,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise asks for the nonemptiness equivalence with a witness of length strictly below the
DFA state count. It is proved here, allowing an arbitrary alphabet. -/
theorem accepts_nonempty_iff_exists_length_lt_card :
    M.accepts.Nonempty ↔ ∃ w ∈ M.accepts, w.length < Nat.card σ := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv, _, hlt⟩ := M.exists_evalFrom_eq_length_window M.start w 0 (Nat.zero_le _)
    refine ⟨v, ?_, by simpa using hlt⟩
    change M.evalFrom M.start v ∈ M.accept
    rwa [hv]
  · exact fun ⟨w, hw, _⟩ => ⟨w, hw⟩

private theorem infinite_of_long {w : List α} (hw : w ∈ M.accepts) (hlen : Nat.card σ ≤ w.length) :
    M.accepts.Infinite := by
  let _ := Fintype.ofFinite σ
  obtain ⟨x, y, z, _, _, hy, h⟩ := M.pumping_lemma hw
    (by simpa [Nat.card_eq_fintype_card] using hlen)
  let f := Cslib.Language.pump x y z
  have lengths (i : ℕ) : (f i).length = x.length + i * y.length + z.length := by
    simp [f, Cslib.Language.pump, Nat.add_assoc]
  have inc : StrictMono (fun i => (f i).length) := by
    intro i j hij
    change (f i).length < (f j).length
    rw [lengths, lengths]
    exact Nat.add_lt_add_right (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right hij (List.length_pos_iff.mpr hy)) _) _
  exact Set.infinite_of_injective_forall_mem
    (fun _ _ eq => inc.injective (congrArg List.length eq))
    (Cslib.Language.mem_of_pumping_language_le h)

/-- **Length bound for a finite accepted language.**
If a complete deterministic automaton with $p$ states accepts only finitely many words, each
accepted word has length strictly below $p$. Thus even the longest word, if one exists, uses
fewer than $p$ letters. The alphabet is arbitrary and the empty word has length zero.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, Exercise 2.23(2), p. 88,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise asks for at least $n+1$ states when a finite language has a longest word of length
$n$. The per-word bound, vacuous for an empty language, is proved here. -/
theorem length_lt_card_of_accepts_finite (hfin : M.accepts.Finite) {w : List α}
    (hw : w ∈ M.accepts) : w.length < Nat.card σ := by
  exact lt_of_not_ge (fun h => infinite_of_long M hw h hfin)

/-- **A finite length window detects infinitude.**
Let a complete deterministic automaton have $p$ states and a finite input alphabet. Infinitely
many words are accepted exactly when some accepted word has length at least $p$ but strictly
below $2p$. The state count includes the start state, so this window excludes the empty word.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, Exercise 2.25, p. 88,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
For a DFA with $p$ states, the exercise asks for the infinitude equivalence with an accepted
length in the inclusive interval from $p$ to $2p-1$. The finite-alphabet proof here uses the
equivalent half-open interval $[p,2p)$. -/
theorem accepts_infinite_iff_exists_length_window [Finite α] :
    M.accepts.Infinite ↔ ∃ w ∈ M.accepts, Nat.card σ ≤ w.length ∧ w.length < 2 * Nat.card σ := by
  constructor
  · intro hinf
    obtain ⟨w, hw, hlong⟩ := (hinf.sdiff (List.finite_length_lt α (Nat.card σ))).nonempty
    have hle : Nat.card σ ≤ w.length := le_of_not_gt hlong
    obtain ⟨v, hv, hlo, hhi⟩ := M.exists_evalFrom_eq_length_window M.start w _ hle
    refine ⟨v, ?_, hlo, by simpa [two_mul] using hhi⟩
    change M.evalFrom M.start v ∈ M.accept
    rwa [hv]
  · rintro ⟨w, hw, hlo, _⟩
    exact infinite_of_long M hw hlo

private def unaryCycle (s : ℕ) : DFA Unit (Fin (s + 1)) where
  start := 0
  step q _ := ⟨(q.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩
  accept := {q | q.val = s}

private theorem mem_unaryCycle (s : ℕ) (w : List Unit) :
    w ∈ (unaryCycle s).accepts ↔ w.length % (s + 1) = s := by
  suffices h : ((unaryCycle s).eval w).val = w.length % (s + 1) by
    change ((unaryCycle s).eval w).val = s ↔ _
    rw [h]
  induction w using List.reverseRecOn with
  | nil => simp [unaryCycle]
  | append_singleton w a ih =>
    rw [eval_append_singleton]
    change (((unaryCycle s).eval w).val + 1) % (s + 1) = _
    simp [ih, Nat.mod_add_mod]

/-- **The upper end of the infiniteness window is sharp.**
For each natural $s$, some complete DFA on a one-letter alphabet with $p=s+1$ states accepts an
infinite language whose shortest word has length $s$. Among its accepted words of length at least
$p$, the least length is $2s+1$, the last integer below $2p$. Length counts letters, so at $s=0$
the empty word realizes the first minimum.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, Exercises 2.24–2.25, p. 88,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercises ask for length cutoffs for nonempty and infinite DFA languages. Sharpness of
both upper cutoffs, $p-1$ for nonemptiness and $2p-1$ for infinitude, for one-letter automata
is proved here. -/
theorem exists_unary_sharp_length_window (s : ℕ) :
    ∃ M : DFA Unit (Fin (s + 1)), M.accepts.Infinite ∧
      IsLeast {n | ∃ w ∈ M.accepts, w.length = n} s ∧
      IsLeast {n | s + 1 ≤ n ∧ ∃ w ∈ M.accepts, w.length = n} (2 * s + 1) := by
  let M := unaryCycle s
  have realize (n : ℕ) (h : n % (s + 1) = s) : ∃ w ∈ M.accepts, w.length = n := by
    refine ⟨List.replicate n (), (mem_unaryCycle _ _).2 ?_, List.length_replicate⟩
    simpa using h
  have base := realize s (Nat.mod_eq_of_lt (Nat.lt_succ_self s))
  have top := realize (2 * s + 1) (by
    rw [show 2 * s + 1 = s + (s + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
  obtain ⟨v, hv, hlen⟩ := top
  refine ⟨M, infinite_of_long M hv (by simp [hlen]; omega), ⟨base, ?_⟩,
    ⟨⟨by omega, v, hv, hlen⟩, ?_⟩⟩
  · rintro n ⟨w, hw, rfl⟩
    exact (mem_unaryCycle s w).1 hw ▸ Nat.mod_le w.length (s + 1)
  · rintro n ⟨hlo, w, hw, rfl⟩
    have hm := (mem_unaryCycle s w).1 hw
    by_contra! h
    rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega)] at hm
    omega

end DFA
