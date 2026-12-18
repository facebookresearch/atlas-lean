/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HockeyStickLatticeSequences
import all MathlibExt.Combinatorics.HockeyStickLatticeSequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lattice sequences counted by the statistics ω and μ

A map `L : Fin (m + 2) → Fin (h + 1)` is read as the sequence `L_0, …, L_{m+1}`; the lattice
sequences of `𝓛(m, h)` are those with `0 = L_0 ≤ L_1 ≤ ⋯ ≤ L_{m+1} = h`. For a position `η`, this
file defines the entries `L_j` (`0` past the end), the step `ω_η(L) = L_{η+1} - L_η` (truncated at
`0`), the position `γ_η(L)` of the last ascent `L_j < L_{j+1}` with `j < η` (`-1` if there is none),
and `μ_η(L) = η - 1 - γ_η(L)`. For `η = rk + n + 1` and `i ≤ k` it counts the `L ∈ 𝓛(η, k)` with
`ω_η(L) = k - i` and `μ_η(L) ≥ r ω_η(L)`: there are `C((r + 1)i + n, i)` of them. Such an `L` takes
the value `i` from position `ri + n + 1` to position `η`, so its first `ri + n + 2` entries form a
lattice sequence of `𝓛(ri + n, i)`, which determines it.

The file also holds small examples of compositions, labeled tableaux and lattice sequences.
-/

namespace MetaMathlibExt

@[expose] public section

/-- `𝒞(5, 3) = {∅, (2), (3), (4), (2, 2), (2, 3), (3, 2)}`.

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Example following Proposition 1. -/
theorem hockeyCompositions_five_three :
    hockeyCompositions 5 3 = {[], [2], [3], [4], [2, 2], [2, 3], [3, 2]} := by
  decide

/-- `|Λ((2, 2), 2)| = 4` and `|Λ(∅, 3)| = 1`.

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Section 2.3 (labeled tableaux). -/
theorem card_labeledTableaux_small :
    (labeledTableaux [2, 2] 2).card = 4 ∧ (labeledTableaux [] 3).card = 1 := by
  decide

/-- `|𝓛(1, 1)| = 2` and `|𝓛(2, 2)| = 6 = C(4, 2)`.

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Section 2.4 (lattice sequences). -/
theorem card_latticeSequences_small :
    (latticeSequences 1 1).card = 2 ∧ (latticeSequences 2 2).card = 6 := by
  decide

/-- The entry `L_j` of a lattice sequence (`0` past the end).

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Section 2.4. -/
def latticeEntry {m h : ℕ} (L : Fin (m + 2) → Fin (h + 1)) (j : ℕ) : ℕ :=
  if hj : j < m + 2 then (L ⟨j, hj⟩ : ℕ) else 0

/-- `ω_η(L) = L_{η+1} - L_η`.

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Section 2.4. -/
def latticeOmega {m h : ℕ} (L : Fin (m + 2) → Fin (h + 1)) (η : ℕ) : ℕ :=
  latticeEntry L (η + 1) - latticeEntry L η

/-- `γ_η(L)`: the largest ascent `i ∈ {0, …, η - 1}` (`L_i < L_{i+1}`) of `L_{[0, η]}`, or `-1` if
there is none.

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Section 2.4. -/
def latticeGamma {m h : ℕ} (L : Fin (m + 2) → Fin (h + 1)) (η : ℕ) : ℤ :=
  ((((Finset.range η).filter fun i => latticeEntry L i < latticeEntry L (i + 1)).image
    fun i : ℕ => (i : ℤ)).max).unbotD (-1)

/-- `μ_η(L) = η - 1 - γ_η(L)`.

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Section 2.4. -/
def latticeMu {m h : ℕ} (L : Fin (m + 2) → Fin (h + 1)) (η : ℕ) : ℤ :=
  η - 1 - latticeGamma L η

/-- For `L = (0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 4, 4, 4, 4)` and `η = 9`: `ω = 2`, `γ = 4`, `μ = 4`.

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Example before Lemma 9. -/
theorem lattice_omega_gamma_mu_example :
    latticeOmega (m := 12) (h := 4) ![0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 4, 4, 4, 4] 9 = 2 ∧
      latticeGamma (m := 12) (h := 4) ![0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 4, 4, 4, 4] 9 = 4 ∧
      latticeMu (m := 12) (h := 4) ![0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 4, 4, 4, 4] 9 = 4 := by
  decide

end

-- An entry of a map into `Fin (h + 1)` is at most `h`.
private theorem latticeEntry_le {m h : ℕ} (L : Fin (m + 2) → Fin (h + 1)) (j : ℕ) :
    latticeEntry L j ≤ h := by
  unfold latticeEntry
  split_ifs with hj
  · exact Nat.lt_succ_iff.mp (L ⟨j, hj⟩).isLt
  · exact Nat.zero_le h

-- Inside the range, an entry is a value of `L`.
private theorem latticeEntry_of_lt {m h : ℕ} (L : Fin (m + 2) → Fin (h + 1)) {j : ℕ}
    (hj : j < m + 2) : latticeEntry L j = L ⟨j, hj⟩ :=
  dite_eq_left hj

-- Two maps with the same entries are equal.
private theorem eq_of_latticeEntry_eq {m h : ℕ} {L L' : Fin (m + 2) → Fin (h + 1)}
    (hLL' : ∀ j < m + 2, latticeEntry L j = latticeEntry L' j) : L = L' := by
  funext j
  apply Fin.ext
  simpa only [latticeEntry_of_lt _ j.isLt] using hLL' j j.isLt

-- Membership in `𝓛(m, h)`, read on the entries.
private theorem mem_latticeSequences_iff_latticeEntry {m h : ℕ}
    {L : Fin (m + 2) → Fin (h + 1)} :
    L ∈ latticeSequences m h ↔ latticeEntry L 0 = 0 ∧
      (∀ j ≤ m, latticeEntry L j ≤ latticeEntry L (j + 1)) ∧ latticeEntry L (m + 1) = h := by
  rw [latticeEntry_of_lt L (by omega : 0 < m + 2), latticeEntry_of_lt L (by omega : m + 1 < m + 2)]
  simp only [latticeSequences, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
    Fin.val_zero, Fin.val_last, Fin.mk_zero]
  constructor
  · rintro ⟨h0, hstep, hlast⟩
    refine ⟨h0, fun j hj => ?_, hlast⟩
    rw [latticeEntry_of_lt L (by omega : j < m + 2),
      latticeEntry_of_lt L (by omega : j + 1 < m + 2)]
    exact hstep ⟨j, by omega⟩
  · rintro ⟨h0, hstep, hlast⟩
    refine ⟨h0, fun j => ?_, hlast⟩
    have := hstep j (by omega)
    rwa [latticeEntry_of_lt L (by omega : (j : ℕ) < m + 2),
      latticeEntry_of_lt L (by omega : (j : ℕ) + 1 < m + 2)] at this

-- The entries of a lattice sequence increase up to position `m + 1`.
private theorem latticeEntry_mono {m h : ℕ} {L : Fin (m + 2) → Fin (h + 1)}
    (hL : L ∈ latticeSequences m h) {j j' : ℕ} (hjj' : j ≤ j') (hj' : j' ≤ m + 1) :
    latticeEntry L j ≤ latticeEntry L j' := by
  obtain ⟨-, hstep, -⟩ := mem_latticeSequences_iff_latticeEntry.mp hL
  induction j', hjj' using Nat.le_induction with
  | base => exact le_rfl
  | succ j' hjj' ih => exact (ih (by omega)).trans (hstep j' (by omega))

-- `γ_η(L) ≤ c` says that every ascent before `η` sits at a position at most `c`.
private theorem latticeGamma_le_iff {m h : ℕ} (L : Fin (m + 2) → Fin (h + 1)) (η : ℕ) {c : ℤ}
    (hc : -1 ≤ c) :
    latticeGamma L η ≤ c ↔
      ∀ j < η, latticeEntry L j < latticeEntry L (j + 1) → (j : ℤ) ≤ c := by
  rw [latticeGamma, WithBot.unbotD_le_iff fun _ => hc, Finset.max_le_iff, Finset.forall_mem_image]
  simp only [Finset.mem_filter, Finset.mem_range, WithBot.coe_le_coe, and_imp]

-- With `p + 1 ≤ q`, `L_q = i` and no ascent after position `p` say that `L` equals `i` on
-- `[p + 1, q]`.
private theorem const_tail_iff {q k p i : ℕ} {L : Fin (q + 2) → Fin (k + 1)}
    (hL : L ∈ latticeSequences q k) (hpq : p + 1 ≤ q) :
    (latticeEntry L q = i ∧ latticeGamma L q ≤ (p : ℤ)) ↔
      ∀ j, p + 1 ≤ j → j ≤ q → latticeEntry L j = i := by
  obtain ⟨-, hstep, -⟩ := mem_latticeSequences_iff_latticeEntry.mp hL
  rw [latticeGamma_le_iff L q (by omega)]
  constructor
  · rintro ⟨hq, hasc⟩
    -- Go down from position `q`: a strict step would be an ascent after position `p`.
    have key : ∀ d, d ≤ q - (p + 1) → latticeEntry L (q - d) = i := by
      intro d
      induction d with
      | zero => exact fun _ => by simpa using hq
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hstep (q - (d + 1)) (by omega)
        rw [show q - (d + 1) + 1 = q - d by omega] at h2
        by_contra hne
        have h3 := hasc (q - (d + 1)) (by omega)
          (by rw [show q - (d + 1) + 1 = q - d by omega]; omega)
        omega
    intro j hj1 hj2
    simpa [show q - (q - j) = j by omega] using key (q - j) (by omega)
  · intro hconst
    refine ⟨hconst q hpq le_rfl, fun j hj hlt => ?_⟩
    by_contra hcon
    have h1 := hconst j (by omega) (by omega)
    have h2 := hconst (j + 1) (by omega) (by omega)
    omega

-- With `η = rk + n + 1` and `i ≤ k`, the condition of the count says `L_η = i` and
-- `γ_η(L) ≤ ri + n`.
private theorem mu_omega_condition_iff {r k n i : ℕ} (hi : i ≤ k)
    {L : Fin (r * k + n + 1 + 2) → Fin (k + 1)} (hL : L ∈ latticeSequences (r * k + n + 1) k) :
    ((r : ℤ) * latticeOmega L (r * k + n + 1) ≤ latticeMu L (r * k + n + 1) ∧
        latticeOmega L (r * k + n + 1) = k - i) ↔
      latticeEntry L (r * k + n + 1) = i ∧
        latticeGamma L (r * k + n + 1) ≤ ((r * i + n : ℕ) : ℤ) := by
  obtain ⟨-, -, hlast⟩ := mem_latticeSequences_iff_latticeEntry.mp hL
  have hle := latticeEntry_le L (r * k + n + 1)
  unfold latticeOmega latticeMu
  rw [hlast]
  constructor
  · rintro ⟨hμ, hω⟩
    have heq : latticeEntry L (r * k + n + 1) = i := by omega
    refine ⟨heq, ?_⟩
    rw [heq] at hμ
    push_cast [Nat.cast_sub hi] at hμ ⊢
    linarith
  · rintro ⟨heq, hγ⟩
    rw [heq]
    refine ⟨?_, rfl⟩
    push_cast [Nat.cast_sub hi] at hγ ⊢
    linarith

-- The first `p + 2` entries of `L`, capped at `h`.
private def capPrefix {q k : ℕ} (p h : ℕ) (L : Fin (q + 2) → Fin (k + 1)) :
    Fin (p + 2) → Fin (h + 1) :=
  fun j => ⟨min (latticeEntry L j) h, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem latticeEntry_capPrefix {q k p h : ℕ} (L : Fin (q + 2) → Fin (k + 1)) {j : ℕ}
    (hj : j < p + 2) : latticeEntry (capPrefix p h L) j = min (latticeEntry L j) h := by
  rw [latticeEntry_of_lt _ hj]
  rfl

-- The entries of `M`, then the value `h` up to position `q`, then `k` at position `q + 1`.
private def extendConst {p h : ℕ} (q k : ℕ) (hhk : h ≤ k) (M : Fin (p + 2) → Fin (h + 1)) :
    Fin (q + 2) → Fin (k + 1) :=
  fun j => ⟨if (j : ℕ) ≤ p + 1 then latticeEntry M j else if (j : ℕ) ≤ q then h else k, by
    have := latticeEntry_le M j
    split_ifs <;> omega⟩

private theorem latticeEntry_extendConst {p h q k : ℕ} (hhk : h ≤ k)
    (M : Fin (p + 2) → Fin (h + 1)) {j : ℕ} (hj : j < q + 2) :
    latticeEntry (extendConst q k hhk M) j =
      if j ≤ p + 1 then latticeEntry M j else if j ≤ q then h else k := by
  rw [latticeEntry_of_lt _ hj]
  rfl

-- The lattice sequences of `𝓛(q, k)` equal to `h` on `[p + 1, q]` correspond to `𝓛(p, h)`.
private theorem card_filter_const_tail {p q h k : ℕ} (hpq : p + 1 ≤ q) (hhk : h ≤ k) :
    ((latticeSequences q k).filter fun L =>
        ∀ j, p + 1 ≤ j → j ≤ q → latticeEntry L j = h).card = (latticeSequences p h).card := by
  refine Finset.card_nbij' (capPrefix p h) (extendConst q k hhk) ?_ ?_ ?_ ?_
  · intro L hL
    rw [Finset.mem_coe, Finset.mem_filter] at hL
    obtain ⟨hL, hconst⟩ := hL
    obtain ⟨h0, hstep, -⟩ := mem_latticeSequences_iff_latticeEntry.mp hL
    rw [Finset.mem_coe, mem_latticeSequences_iff_latticeEntry]
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · rw [latticeEntry_capPrefix _ (by omega), h0, Nat.zero_min]
    · rw [latticeEntry_capPrefix _ (by omega), latticeEntry_capPrefix _ (by omega)]
      exact min_le_min_right h (hstep j (by omega))
    · rw [latticeEntry_capPrefix _ (by omega), hconst (p + 1) le_rfl hpq, min_self]
  · intro M hM
    rw [Finset.mem_coe] at hM
    obtain ⟨h0, hstep, hlast⟩ := mem_latticeSequences_iff_latticeEntry.mp hM
    rw [Finset.mem_coe, Finset.mem_filter, mem_latticeSequences_iff_latticeEntry]
    refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj1 hj2 => ?_⟩
    · rw [latticeEntry_extendConst _ _ (by omega), ite_eq_left (by omega), h0]
    · have hj0 := latticeEntry_le M j
      rw [latticeEntry_extendConst _ _ (by omega), latticeEntry_extendConst _ _ (by omega)]
      split_ifs <;> first | exact hstep j (by omega) | omega
    · rw [latticeEntry_extendConst _ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [latticeEntry_extendConst _ _ (by omega)]
      by_cases h1 : j ≤ p + 1
      · rw [ite_eq_left h1, show j = p + 1 by omega, hlast]
      · rw [ite_eq_right h1, ite_eq_left hj2]
  · intro L hL
    rw [Finset.mem_coe, Finset.mem_filter] at hL
    obtain ⟨hL, hconst⟩ := hL
    obtain ⟨-, -, hlast⟩ := mem_latticeSequences_iff_latticeEntry.mp hL
    apply eq_of_latticeEntry_eq
    intro j hj
    rw [latticeEntry_extendConst _ _ hj]
    split_ifs with h1 h2
    · rw [latticeEntry_capPrefix _ (by omega : j < p + 2)]
      exact min_eq_left ((latticeEntry_mono hL (by omega : j ≤ q) (by omega)).trans
        (hconst q (by omega) le_rfl).le)
    · exact (hconst j (by omega) h2).symm
    · rw [show j = q + 1 by omega, hlast]
  · intro M hM
    apply eq_of_latticeEntry_eq
    intro j hj
    rw [latticeEntry_capPrefix _ hj, latticeEntry_extendConst _ _ (by omega),
      ite_eq_left (by omega)]
    exact min_eq_left (latticeEntry_le M j)

public section

/-- With `η = rk + n + 1`, the number of `L ∈ 𝓛(η, k)` with `μ_η(L) ≥ r ω_η(L)` and
`ω_η(L) = k - i` is `C((r + 1)i + n, i)`, for `i ≤ k`. The paper allows every `i ≥ 0`; for
`i > k` the set is empty (`r = k = n = 0`, `i = 1`: `0 ≠ C(1, 1) = 1`).

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Lemma 9 (`jis-2025-25.7.7-lem-9`). -/
theorem card_latticeSequences_mu_ge (r k n i : ℕ) (hi : i ≤ k) :
    ((latticeSequences (r * k + n + 1) k).filter fun L =>
        (r : ℤ) * latticeOmega L (r * k + n + 1) ≤ latticeMu L (r * k + n + 1) ∧
          latticeOmega L (r * k + n + 1) = k - i).card =
      ((r + 1) * i + n).choose i := by
  have hp : r * i + n + 1 ≤ r * k + n + 1 := by
    have := Nat.mul_le_mul_left r hi
    omega
  rw [Finset.filter_congr fun L hL => (mu_omega_condition_iff hi hL).trans (const_tail_iff hL hp),
    card_filter_const_tail hp hi, card_latticeSequences]
  congr 1
  ring

end

end MetaMathlibExt
