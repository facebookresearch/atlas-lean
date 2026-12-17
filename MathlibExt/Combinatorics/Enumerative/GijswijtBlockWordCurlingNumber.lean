/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GijswijtProperPrefixes
import MathlibExt.Combinatorics.Enumerative.GijswijtBasic

/-!
# Curling number of a block word with a maximal exponent

We prove that a block word whose exponents are at most $m + 1$ and at least one of
which equals $m + 1$ has curling number exactly $m + 1$, following van de Pol's
Lemma 12.
-/

open MetaMathlibExt.Gijswijt (copies le_curling_of_suffix copies_rotate blockWord_succ)

namespace MetaMathlibExt.curlingNumber_blockWord_of_max

private theorem blockWord_split {q i : ℕ} (a : ℕ → ℕ) {u : ℕ} (hiu : i < u) :
    ∃ H, gijswijtBlockWord q u a =
      H ++ copies (a i) (gijswijtBlock q i) ++ gijswijtBlockWord q i a := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases hiu : i = u
    · subst hiu
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨[], ?_⟩
        rw [show gijswijtBlock q 0 = [] from rfl]
        simp [gijswijtBlockWord, copies]
      · exact ⟨[], by simpa using blockWord_succ q i (by omega) a⟩
    · obtain ⟨H, hH⟩ := ih (by omega)
      exact ⟨copies (a u) (gijswijtBlock q u) ++ H, by
        rw [blockWord_succ q u (by omega) a, hH]
        simp only [List.append_assoc]⟩

end MetaMathlibExt.curlingNumber_blockWord_of_max

namespace MetaMathlibExt

/-- **Curling number of block words with a maximal exponent.** Let $m \ge 1$ and $u \ge 1$, and
let $a_1, \dots, a_{u-1} \in \{0, \dots, m+1\}$ with $a_i = m + 1$ for some $1 \le i \le u - 1$.
Writing $B_t = B_t^{(m+1)}$ for the blocks of the $(m+1)$th order Gijswijt sequence $A^{(m+1)}$,
the string $P = B_{u-1}^{a_{u-1}} \cdots B_2^{a_2} B_1^{a_1}$ has curling number
$\mathcal{C}(P) = m + 1$.

Source: Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*, Journal of Integer Sequences
28 (2025), Article 25.4.6, Lemma 12 (`jis-2025-25.4.6-lem-12`). -/
public theorem curlingNumber_blockWord_of_max {m u : ℕ} (hm : 1 ≤ m) (hu : 1 ≤ u)
    (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ i → i < u → a i ≤ m + 1)
    (hmax : ∃ i, 1 ≤ i ∧ i < u ∧ a i = m + 1) :
    curlingNumber (gijswijtBlockWord (m + 1) u a) = m + 1 := by
  obtain ⟨i, hi1, hiu, hai⟩ := hmax
  have hupper : curlingNumber (gijswijtBlockWord (m + 1) u a) ≤ m + 1 := by
    have h := (gijswijtProperPrefix_curling_iff hm hu _).mpr ⟨a, ha, rfl⟩
    exact h.2.2
  have hlower : m + 1 ≤ curlingNumber (gijswijtBlockWord (m + 1) u a) := by
    let Q := gijswijtBlockWord (m + 1) i a
    have hQ := (gijswijtProperPrefix_curling_iff hm hi1 Q).mpr
      ⟨a, fun j hj1 hji => ha j hj1 (by omega), rfl⟩
    obtain ⟨R, hR⟩ := hQ.1
    obtain ⟨H, hsplit⟩ :=
      curlingNumber_blockWord_of_max.blockWord_split (q := m + 1) (i := i) a hiu
    have hRne : R ≠ [] := by
      intro hRnil
      have hlen := hQ.2.1
      rw [← hR, hRnil] at hlen
      simp at hlen
    have hYne : R ++ Q ≠ [] := by
      simp [hRne]
    have hsuffix :
        copies (m + 1) (R ++ Q) <:+
          gijswijtBlockWord (m + 1) u a := by
      have hmid :
          copies (a i) (gijswijtBlock (m + 1) i) ++ Q <:+
            gijswijtBlockWord (m + 1) u a := by
        refine ⟨H, ?_⟩
        rw [hsplit, List.append_assoc]
      rw [hai] at hmid
      have hrot :
          copies (m + 1) (gijswijtBlock (m + 1) i) ++ Q =
            Q ++ copies (m + 1) (R ++ Q) := by
        rw [← hR]
        exact copies_rotate _ Q R
      rw [hrot] at hmid
      exact (List.suffix_append Q _).trans hmid
    exact le_curling_of_suffix (by omega) hYne hsuffix
  exact le_antisymm hupper hlower

end MetaMathlibExt
