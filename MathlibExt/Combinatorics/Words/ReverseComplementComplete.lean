/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.Factor
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Find

/-!
# Reverse-complement-complete words

Fix a finite alphabet `α` with a letter map `c : α → α`, the complement. The reverse complement
`rc c x` of a word `x` is `x` reversed with every letter complemented, and `x` is a palindrome
when `rc c x = x`. A sequence with `t` windows of length `k` is read off `u : ℕ → α` at the
positions `0, …, t + k - 2`; it is reverse-complement complete (RC complete) of order `k` when
every word of length `k` or its reverse complement is one of its windows.

## Main results

When `c` is an involution without fixed points:

* `card_palindromes_odd`, `card_palindromes_even`: there is no palindrome of odd length, and
  there are `|α| ^ m` palindromes of length `2 * m`.
* `card_pow_add_card_palindromes_le`: an RC complete sequence of order `k` with `t` windows has
  `|α| ^ k + P ≤ 2 * t`, where `P` is the number of palindromes of length `k`.
* `two_mul_eq_card_pow_iff`: an RC complete sequence has `2 * t = |α| ^ k` exactly when the
  windows of the sequence and of its reverse complement, two paths in the de Bruijn graph of
  order `k - 1`, are together without repetition and cover every word of length `k`.
* `exists_isRCComplete_odd`, `two_mul_minLength_odd`: for odd `k` such a pair exists, so the
  optimal length is `|α| ^ k / 2`.
* `card_pow_add_lt_two_mul_even`: for even `k ≥ 4`, when `α` has two letters `x`, `y` with
  `y ≠ x` and `y ≠ c x`, every RC complete sequence has `|α| ^ k + |α| ^ (k / 2) < 2 * t`.

The existence proof is a paired Euler-tour argument. A longest sequence whose windows and their
reverse complements are pairwise distinct cannot be extended at its end; counting the windows
that enter and leave its last vertex shows that it closes up, since `|α|` is even. Every rotation
of the closed sequence is again longest, so every edge entering or leaving one of its vertices is
used, and the de Bruijn graph is strongly connected, so every edge is used.

Source: Y. Orenstein and R. Shamir, "Design of shortest double-stranded DNA sequences covering
all k-mers with applications to protein-binding microarrays and synthetic enhancers",
*Bioinformatics* 29 (2013), i71–i79, doi:10.1093/bioinformatics/btt230, PMC3694677: Section 2
(definitions), Section 3.1 (Proposition 1), Section 3.2 (Theorems 1 and 2, Algorithm 1,
Lemmas 1–3, Corollary 1) and Section 4 (Table 1).
-/

@[expose] public section

namespace MetaMathlibExt.ReverseComplement

open InfiniteWord
open scoped List

variable {α : Type*}

/-- **Reverse complement of a word.** Given a letter map `c : α → α` and a word
`x = x₀ x₁ ⋯ x_{k-1}`, written as `x : Fin k → α`, its reverse complement is the word
`c(x_{k-1}) ⋯ c(x₁) c(x₀)`, that is, `j ↦ c (x (k - 1 - j))`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (reverse
complement, palindrome, RC complete sequence). -/
def rc (c : α → α) {k : ℕ} (x : Fin k → α) : Fin k → α := fun j => c (x j.rev)

/-- **Palindromes of a given length.** For a finite alphabet `α`, a letter map `c : α → α` and a
natural number `k`, the finset of the words `x : Fin k → α` with `rc c x = x`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (reverse
complement, palindrome, RC complete sequence). -/
def palindromes [Fintype α] [DecidableEq α] (c : α → α) (k : ℕ) : Finset (Fin k → α) :=
  Finset.univ.filter fun x => rc c x = x

/-- **Reverse complement of a sequence.** A sequence with `t` windows of length `k` consists of
the letters `u 0, …, u (t + k - 2)` of `u : ℕ → α`. Its reverse complement is the sequence
`n ↦ c (u (t - 1 + (k - 1) - n))`, read at the same positions.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 and
Section 3.2 (reverse complement path). -/
def rcSeq (c : α → α) (k t : ℕ) (u : ℕ → α) : ℕ → α := fun n => c (u (t - 1 + (k - 1) - n))

/-- **Windows of a sequence.** For `u : ℕ → α` and natural numbers `k` and `t`, the list
`[factor u k 0, …, factor u k (t - 1)]` of the `t` length-`k` windows, in order of position.
A window is read as the edge of the de Bruijn graph of order `k - 1` from its first `k - 1`
letters to its last `k - 1` letters.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (de Bruijn
graph; the length of a sequence is its number of k-mers). -/
def windows (k t : ℕ) (u : ℕ → α) : List (Fin k → α) := (List.range t).map (factor u k)

/-- **Reverse-complement-complete sequence.** For a letter map `c : α → α` and natural numbers
`k` and `t`, the sequence with `t` windows of length `k` read off `u : ℕ → α` is
reverse-complement complete of order `k` when for every word `x : Fin k → α` some window
`factor u k i` with `i < t` equals `x` or `rc c x`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (reverse
complement, palindrome, RC complete sequence). -/
def IsRCComplete (c : α → α) (k t : ℕ) (u : ℕ → α) : Prop :=
  ∀ x : Fin k → α, ∃ i < t, factor u k i = x ∨ factor u k i = rc c x

/-- **Optimal length of reverse-complement-complete sequences.** For a letter map `c : α → α`
and a natural number `k`, the infimum `sInf {t | ∃ u, IsRCComplete c k t u}` of the numbers of
windows of the reverse-complement-complete sequences of order `k`; it is `0` when there is no
such sequence.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (optimal
RC complete sequence) and Section 3.1 (Proposition 1). -/
noncomputable def minLength (c : α → α) (k : ℕ) : ℕ :=
  sInf {t | ∃ u : ℕ → α, IsRCComplete c k t u}

private theorem rc_rc {c : α → α} (hc : Function.Involutive c) {k : ℕ} (x : Fin k → α) :
    rc c (rc c x) = x := by
  funext j
  simp only [rc, Fin.rev_rev]
  exact hc _

private theorem rc_injective {c : α → α} (hc : Function.Involutive c) {k : ℕ} :
    Function.Injective (rc c (k := k)) := fun x y h => by
  rw [← rc_rc hc x, h, rc_rc hc]

/-- **Consecutive windows form a path.** For `u : ℕ → α` and natural numbers `k` and `i`, the
last `k` letters of the window of length `k + 1` at position `i` are the first `k` letters of the
window at position `i + 1`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (de Bruijn
graph) and Section 3.2 (the `k`-mers of a sequence are consecutive edges of a path). -/
theorem tail_factor_eq_init_factor (u : ℕ → α) (k i : ℕ) :
    Fin.tail (factor u (k + 1) i) = Fin.init (factor u (k + 1) (i + 1)) := by
  funext j
  simp only [Fin.tail, Fin.init, factor_apply, Fin.val_succ, Fin.val_castSucc]
  congr 1
  omega

/-- **Windows of the reverse complement.** For a letter map `c : α → α`, natural numbers `k`,
`t` and `i` with `i < t`, and `u : ℕ → α`, the window of length `k` at position `i` of the
reverse complement of the sequence with `t` windows read off `u` is the reverse complement of
the window of `u` at position `t - 1 - i`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (reverse
complement) and Section 3.2 (reverse complement path). -/
theorem factor_rcSeq (c : α → α) {k t i : ℕ} (u : ℕ → α) (hi : i < t) :
    factor (rcSeq c k t u) k i = rc c (factor u k (t - 1 - i)) := by
  funext j
  have hj := j.isLt
  simp only [factor_apply, rcSeq, rc, Fin.val_rev]
  congr 2
  omega

/-- **Windows of the reverse complement as a list.** For a letter map `c : α → α`, natural
numbers `k` and `t`, and `u : ℕ → α`, the windows of the reverse complement of the sequence with
`t` windows read off `u` are the reverse complements of the windows of `u`, in reverse order.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.2 (reverse
complement path). -/
theorem windows_rcSeq (c : α → α) (k t : ℕ) (u : ℕ → α) :
    windows k t (rcSeq c k t u) = ((windows k t u).map (rc c)).reverse := by
  apply List.ext_getElem
  · simp [windows]
  · intro i h1 h2
    have hi : i < t := by simpa [windows] using h1
    simp only [windows, List.getElem_map, List.getElem_range, List.getElem_reverse,
      List.length_map, List.length_range]
    exact factor_rcSeq c u hi

/-- **No palindrome of odd length.** For a finite alphabet `α` with decidable equality, a letter
map `c : α → α` that fixes no letter, and a natural number `m`, no word of length `2 * m + 1`
equals its reverse complement.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1, proof of
Proposition 1. -/
theorem card_palindromes_odd [Fintype α] [DecidableEq α] {c : α → α} (hf : ∀ a, c a ≠ a)
    (m : ℕ) : (palindromes c (2 * m + 1)).card = 0 := by
  rw [Finset.card_eq_zero, palindromes, Finset.filter_eq_empty_iff]
  intro x _ hx
  have h := congrFun hx ⟨m, by omega⟩
  have hr : (Fin.rev ⟨m, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  simp only [rc, hr] at h
  exact hf _ h

/-- The palindrome of length `2 * m` whose first half is `y`. -/
private def mkPal (c : α → α) {m : ℕ} (y : Fin m → α) : Fin (2 * m) → α := fun j =>
  if h : (j : ℕ) < m then y ⟨j, h⟩ else c (y ⟨2 * m - 1 - j, by have := j.isLt; omega⟩)

/-- **Number of palindromes of even length.** For a finite alphabet `α` with decidable equality,
an involution `c : α → α` and a natural number `m`, there are exactly `|α| ^ m` words of length
`2 * m` that equal their reverse complement: such a word is determined by its first `m` letters.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1, proof of
Proposition 1. -/
theorem card_palindromes_even [Fintype α] [DecidableEq α] {c : α → α}
    (hc : Function.Involutive c) (m : ℕ) :
    (palindromes c (2 * m)).card = Fintype.card α ^ m := by
  have hinj : Function.Injective (mkPal c (m := m)) := by
    intro y y' h
    funext j
    have := congrFun h ⟨j, by omega⟩
    simpa [mkPal, j.isLt] using this
  have himg : palindromes c (2 * m) = Finset.univ.image (mkPal c) := by
    ext x
    simp only [palindromes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨fun j => x ⟨j, by omega⟩, ?_⟩
      funext j
      simp only [mkPal]
      split_ifs with h
      · rfl
      · have := congrFun hx j
        simp only [rc] at this
        rw [← this]
        congr 2
        ext
        simp only [Fin.val_rev]
        omega
    · rintro ⟨y, rfl⟩
      funext j
      have hj := j.isLt
      simp only [rc, mkPal, Fin.val_rev]
      split_ifs with h1 h2 h2 <;>
        first
        | omega
        | exact congrArg (fun i => c (y i)) (Fin.ext (by simp only; omega))
        | (rw [hc]; exact congrArg y (Fin.ext (by simp only; omega)))
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp

private theorem mem_windows {k t : ℕ} {u : ℕ → α} {x : Fin k → α} :
    x ∈ windows k t u ↔ ∃ i < t, factor u k i = x := by
  simp [windows]

private theorem forall_mem_of_isRCComplete {c : α → α} (hc : Function.Involutive c) {k t : ℕ}
    {u : ℕ → α} (h : IsRCComplete c k t u) (x : Fin k → α) :
    x ∈ windows k t u ++ (windows k t u).map (rc c) := by
  obtain ⟨i, hi, hx | hx⟩ := h x
  · exact List.mem_append_left _ (mem_windows.2 ⟨i, hi, hx⟩)
  · refine List.mem_append_right _ (List.mem_map.2 ⟨factor u k i, mem_windows.2 ⟨i, hi, rfl⟩, ?_⟩)
    rw [hx, rc_rc hc]

/-- **Lower bound on the length of an RC complete sequence.** Let `α` be a finite alphabet with
decidable equality, `c : α → α` an involution, `k` and `t` natural numbers and `u : ℕ → α`. If
the sequence with `t` windows of length `k` read off `u` is reverse-complement complete, then
`|α| ^ k + P ≤ 2 * t`, where `P` is the number of palindromes of length `k`: every palindrome is
a window, and of every other word at least one of it and its reverse complement is a window.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1,
Proposition 1, Eq. (1). -/
theorem card_pow_add_card_palindromes_le [Fintype α] [DecidableEq α] {c : α → α}
    (hc : Function.Involutive c) {k t : ℕ} {u : ℕ → α} (h : IsRCComplete c k t u) :
    Fintype.card α ^ k + (palindromes c k).card ≤ 2 * t := by
  set L := windows k t u
  have hU : L.toFinset ∪ (L.map (rc c)).toFinset = Finset.univ := by
    rw [← List.toFinset_append]
    exact Finset.eq_univ_iff_forall.2 fun x =>
      List.mem_toFinset.2 (forall_mem_of_isRCComplete hc h x)
  have hP : palindromes c k ⊆ L.toFinset ∩ (L.map (rc c)).toFinset := by
    intro x hx
    simp only [palindromes, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hxL : x ∈ L := by
      obtain ⟨i, hi, hi' | hi'⟩ := h x
      · exact mem_windows.2 ⟨i, hi, hi'⟩
      · exact mem_windows.2 ⟨i, hi, hi'.trans hx⟩
    simp only [Finset.mem_inter, List.mem_toFinset]
    exact ⟨hxL, List.mem_map.2 ⟨x, hxL, hx⟩⟩
  have h1 := Finset.card_union_add_card_inter L.toFinset (L.map (rc c)).toFinset
  have h2 : L.toFinset.card ≤ t := by simpa [L, windows] using List.toFinset_card_le L
  have h3 : (L.map (rc c)).toFinset.card ≤ t := by
    simpa [L, windows] using List.toFinset_card_le (L.map (rc c))
  have h4 := Finset.card_le_card hP
  rw [hU, Finset.card_univ] at h1
  simp only [Fintype.card_fun, Fintype.card_fin] at h1
  omega

private theorem nodup_of_length_le_card_toFinset [DecidableEq α] (l : List α)
    (h : l.length ≤ l.toFinset.card) : l.Nodup := by
  rw [List.card_toFinset] at h
  have := (List.dedup_sublist l).eq_of_length_le h
  rw [← this]
  exact List.nodup_dedup l

/-- **The sequences that attain the bound are the covering pairs of paths.** Let `α` be a finite
alphabet with decidable equality, `c : α → α` an involution, `k` and `t` natural numbers and
`u : ℕ → α` such that the sequence with `t` windows of length `k` read off `u` is
reverse-complement complete. Then `2 * t = |α| ^ k` exactly when the windows of the sequence and
the windows of its reverse complement, two paths in the de Bruijn graph of order `k - 1`, form
together a list without repetition that contains every word of length `k`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.2,
Theorem 1. -/
theorem two_mul_eq_card_pow_iff [Fintype α] {c : α → α}
    (hc : Function.Involutive c) {k t : ℕ} {u : ℕ → α} (h : IsRCComplete c k t u) :
    2 * t = Fintype.card α ^ k ↔
      (windows k t u ++ windows k t (rcSeq c k t u)).Nodup ∧
        ∀ x, x ∈ windows k t u ++ windows k t (rcSeq c k t u) := by
  classical
  have hcov : ∀ x, x ∈ windows k t u ++ windows k t (rcSeq c k t u) := by
    intro x
    have := forall_mem_of_isRCComplete hc h x
    rw [windows_rcSeq]
    simpa only [List.mem_append, List.mem_reverse] using this
  have hfin : (windows k t u ++ windows k t (rcSeq c k t u)).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (hcov x)
  have hlen : (windows k t u ++ windows k t (rcSeq c k t u)).length = 2 * t := by
    simp [windows]
    omega
  have hcard : (Finset.univ : Finset (Fin k → α)).card = Fintype.card α ^ k := by simp
  constructor
  · intro h2
    refine ⟨nodup_of_length_le_card_toFinset _ ?_, hcov⟩
    rw [hfin, hcard, hlen, h2]
  · rintro ⟨hnd, -⟩
    rw [← hlen, ← List.toFinset_card_of_nodup hnd, hfin, hcard]

/-- **Two covering paths give an RC complete sequence.** Let `c : α → α` be an involution, `k`
and `t` natural numbers and `u : ℕ → α`. If every word of length `k` is a window of the sequence
with `t` windows read off `u` or of its reverse complement, then that sequence is
reverse-complement complete of order `k`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.2, proof of
Theorem 1. -/
theorem isRCComplete_of_forall_mem {c : α → α} (hc : Function.Involutive c) {k t : ℕ}
    {u : ℕ → α} (h : ∀ x, x ∈ windows k t u ++ windows k t (rcSeq c k t u)) :
    IsRCComplete c k t u := by
  intro x
  rcases List.mem_append.1 (h x) with hx | hx
  · obtain ⟨i, hi, hx⟩ := mem_windows.1 hx
    exact ⟨i, hi, Or.inl hx⟩
  · rw [windows_rcSeq, List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨i, hi, rfl⟩ := mem_windows.1 hy
    exact ⟨i, hi, Or.inr (rc_rc hc _).symm⟩

/-- **RC complete sequences exist.** For a nonempty finite alphabet `α`, a letter map
`c : α → α` and a natural number `k`, some sequence is reverse-complement complete of order
`k`: listing all words of length `k` one after another gives one.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (definition
of an RC complete sequence, which does not require minimality). -/
theorem exists_isRCComplete [Finite α] [Nonempty α] (c : α → α) (k : ℕ) :
    ∃ t, ∃ u : ℕ → α, IsRCComplete c k t u := by
  classical
  have := Fintype.ofFinite α
  rcases k with _ | k
  · exact ⟨1, fun _ => Classical.arbitrary α, fun x =>
      ⟨0, Nat.one_pos, Or.inl (Subsingleton.elim _ _)⟩⟩
  · set N := Fintype.card (Fin (k + 1) → α)
    have hN : 0 < N := Fintype.card_pos
    let e := Fintype.equivFin (Fin (k + 1) → α)
    refine ⟨N * (k + 1), fun n => e.symm ⟨(n / (k + 1)) % N, Nat.mod_lt _ hN⟩
      ⟨n % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩, fun x => ⟨e x * (k + 1), ?_, Or.inl ?_⟩⟩
    · exact Nat.mul_lt_mul_of_pos_right (e x).isLt (Nat.succ_pos k)
    · funext j
      simp only [factor_apply]
      have hq : (e x * (k + 1) + j) / (k + 1) = e x := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos k), Nat.div_eq_of_lt j.isLt,
          Nat.zero_add]
      have hr : (e x * (k + 1) + j) % (k + 1) = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hA : (⟨((e x * (k + 1) + j) / (k + 1)) % N, Nat.mod_lt _ hN⟩ : Fin N) = e x :=
        Fin.ext (by dsimp only; rw [hq]; exact Nat.mod_eq_of_lt (e x).isLt)
      have hB : (⟨(e x * (k + 1) + j) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) =
          j := Fin.ext hr
      rw [hA, hB, Equiv.symm_apply_apply]

/-! ### Paired trails and the odd case -/

section Construction

variable {c : α → α}

/-- The windows in `L` and their reverse complements are pairwise distinct. -/
private def Good (c : α → α) {k : ℕ} (L : List (Fin k → α)) : Prop :=
  (L ++ L.map (rc c)).Nodup

private theorem rc_mem_used (hc : Function.Involutive c) {k : ℕ} {L : List (Fin k → α)}
    {x : Fin k → α} (hx : x ∈ L ++ L.map (rc c)) : rc c x ∈ L ++ L.map (rc c) := by
  rcases List.mem_append.1 hx with h | h
  · exact List.mem_append_right _ (List.mem_map.2 ⟨x, h, rfl⟩)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    rw [rc_rc hc]
    exact List.mem_append_left _ hy

private theorem good_append (hc : Function.Involutive c) {k : ℕ} {L : List (Fin k → α)}
    {x : Fin k → α} (hL : Good c L) (hx : x ∉ L ++ L.map (rc c)) (hxx : rc c x ≠ x) :
    Good c (L ++ [x]) := by
  have hp : (L ++ [x]) ++ (L ++ [x]).map (rc c) ~ x :: rc c x :: (L ++ L.map (rc c)) := by
    calc (L ++ [x]) ++ (L ++ [x]).map (rc c)
        = L ++ x :: (L.map (rc c) ++ [rc c x]) := by simp
      _ ~ x :: (L ++ (L.map (rc c) ++ [rc c x])) := List.perm_middle
      _ = x :: ((L ++ L.map (rc c)) ++ [rc c x]) := by simp
      _ ~ x :: rc c x :: (L ++ L.map (rc c)) := (List.perm_append_singleton _ _).cons x
  refine hp.nodup_iff.2 (List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hL⟩⟩)
  · intro h
    rcases List.mem_cons.1 h with h | h
    · exact hxx h.symm
    · exact hx h
  · intro h
    exact hx (by simpa [rc_rc hc] using rc_mem_used hc h)

private theorem good_cons (hc : Function.Involutive c) {k : ℕ} {L : List (Fin k → α)}
    {x : Fin k → α} (hL : Good c L) (hx : x ∉ L ++ L.map (rc c)) (hxx : rc c x ≠ x) :
    Good c (x :: L) := by
  have hp : (x :: L) ++ (x :: L).map (rc c) ~ x :: rc c x :: (L ++ L.map (rc c)) := by
    simp
  refine hp.nodup_iff.2 (List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hL⟩⟩)
  · intro h
    rcases List.mem_cons.1 h with h | h
    · exact hxx h.symm
    · exact hx h
  · intro h
    exact hx (by simpa [rc_rc hc] using rc_mem_used hc h)

private theorem rc_ne_self_odd (hf : ∀ a, c a ≠ a) {m : ℕ} (x : Fin (2 * m + 1) → α) :
    rc c x ≠ x := by
  intro hx
  have h := congrFun hx ⟨m, by omega⟩
  have hr : (Fin.rev ⟨m, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  simp only [rc, hr] at h
  exact hf _ h

private theorem init_factor (u : ℕ → α) (k i : ℕ) :
    Fin.init (factor u (k + 1) i) = factor u k i := rfl

private theorem tail_factor (u : ℕ → α) (k i : ℕ) :
    Fin.tail (factor u (k + 1) i) = factor u k (i + 1) := by
  rw [tail_factor_eq_init_factor, init_factor]

private theorem init_rc {k : ℕ} (x : Fin (k + 1) → α) :
    Fin.init (rc c x) = rc c (Fin.tail x) := by
  funext j
  simp [Fin.init, Fin.tail, rc, Fin.rev_castSucc]

private theorem tail_rc {k : ℕ} (x : Fin (k + 1) → α) :
    Fin.tail (rc c x) = rc c (Fin.init x) := by
  funext j
  simp [Fin.init, Fin.tail, rc, Fin.rev_succ]

private theorem windows_succ (k t : ℕ) (u : ℕ → α) :
    windows k (t + 1) u = windows k t u ++ [factor u k t] := by
  simp [windows, List.range_succ]

private theorem windows_succ' (k t : ℕ) (u : ℕ → α) :
    windows k (t + 1) u = factor u k 0 :: windows k t (fun n => u (n + 1)) := by
  simp only [windows, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq,
    true_and]
  apply List.map_congr_left
  intro i _
  funext j
  simp only [Function.comp_apply, factor_apply]
  congr 1
  omega

private theorem windows_congr {k t : ℕ} {u v : ℕ → α}
    (h : ∀ i < t, factor u k i = factor v k i) : windows k t u = windows k t v :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

/-- Appending the last letter of `x` to the sequence with `t` windows read off `u`. -/
private theorem windows_append_word {k t : ℕ} (u : ℕ → α) (x : Fin (k + 1) → α)
    (hx : Fin.init x = factor u k t) :
    windows (k + 1) (t + 1) (fun n => if n = t + k then x (Fin.last k) else u n) =
      windows (k + 1) t u ++ [x] := by
  rw [windows_succ]
  congr 1
  · apply windows_congr
    intro i hi
    funext j
    have := j.isLt
    simp only [factor_apply]
    split_ifs with h <;> first | omega | rfl
  · congr 1
    funext j
    simp only [factor_apply]
    split_ifs with h
    · exact congrArg x (Fin.ext (by simp; omega))
    · have hj : (j : ℕ) < k := by have := j.isLt; omega
      have := congrFun hx ⟨j, hj⟩
      simp only [Fin.init, factor_apply] at this
      rw [← this]
      rfl

/-- Prepending the first letter of `x` to the sequence with `t` windows read off `u`. -/
private theorem windows_prepend_word {k t : ℕ} (u : ℕ → α) (x : Fin (k + 1) → α)
    (hx : Fin.tail x = factor u k 0) :
    windows (k + 1) (t + 1) (fun n => if n = 0 then x 0 else u (n - 1)) =
      x :: windows (k + 1) t u := by
  rw [windows_succ']
  refine congrArg₂ (· :: ·) ?_ ?_
  · funext j
    simp only [factor_apply, Nat.zero_add]
    split_ifs with h
    · exact congrArg x (Fin.ext (by simp [h]))
    · obtain ⟨j', rfl⟩ : ∃ j', j = Fin.succ j' := ⟨j.pred (by intro e; exact h (by simp [e])),
        by simp⟩
      have := congrFun hx j'
      simp only [Fin.tail, factor_apply] at this
      rw [this]
      congr 1
      simp
  · apply windows_congr
    intro i _
    funext j
    simp [factor_apply]

private theorem card_filter_range_add {β : Type*} [DecidableEq β] (g : ℕ → β) (v : β)
    (t : ℕ) :
    ((Finset.range t).filter fun i => g i = v).card + (if g t = v then 1 else 0) =
      ((Finset.range t).filter fun i => g (i + 1) = v).card + (if g 0 = v then 1 else 0) := by
  simp only [Finset.card_filter]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    omega

private theorem even_card [Fintype α] (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) : ∃ r, Fintype.card α = 2 * r := by
  classical
  suffices h : ∀ n, ∀ s : Finset α, s.card = n → (∀ a ∈ s, c a ∈ s) → ∃ r, s.card = 2 * r from
    h _ Finset.univ rfl fun a _ => Finset.mem_univ _
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hcl
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, by simp⟩
    · have hca : c a ∈ s.erase a := Finset.mem_erase.2 ⟨hf a, hcl a ha⟩
      have h1 := Finset.card_erase_of_mem hca
      have h2 := Finset.card_erase_of_mem ha
      have h3 : 0 < (s.erase a).card := Finset.card_pos.2 ⟨_, hca⟩
      have h4 : 0 < s.card := Finset.card_pos.2 ⟨a, ha⟩
      obtain ⟨r, hr⟩ := ih ((s.erase a).erase (c a)).card (by omega) _ rfl (by
        intro b hb
        simp only [Finset.mem_erase] at hb ⊢
        obtain ⟨hb1, hb2, hb3⟩ := hb
        refine ⟨fun h => hb2 ?_, fun h => hb1 ?_, hcl b hb3⟩
        · have := congrArg c h
          rwa [hc, hc] at this
        · rw [← h, hc])
      exact ⟨r + 1, by omega⟩

private theorem closed_of_deadEnd [Finite α] (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {k t : ℕ} {u : ℕ → α} (hg : Good c (windows (k + 1) t u))
    (hdead : ∀ x : Fin (k + 1) → α, Fin.init x = factor u k t →
      x ∈ windows (k + 1) t u ++ (windows (k + 1) t u).map (rc c)) :
    factor u k t = factor u k 0 := by
  classical
  have := Fintype.ofFinite α
  have hnd := (List.nodup_append.1 hg)
  have hinj : ∀ i < t, ∀ j < t, factor u (k + 1) i = factor u (k + 1) j → i = j :=
    fun i hi j hj h => List.inj_on_of_nodup_map hnd.1 (List.mem_range.2 hi)
      (List.mem_range.2 hj) h
  have hnorc : ∀ i < t, ∀ j < t, factor u (k + 1) i ≠ rc c (factor u (k + 1) j) :=
    fun i hi j hj => hnd.2.2 _ (mem_windows.2 ⟨i, hi, rfl⟩) _
      (List.mem_map.2 ⟨_, mem_windows.2 ⟨j, hj, rfl⟩, rfl⟩)
  set b := factor u k t with hb_def
  have hdc : Fintype.card α ≤
      ((Finset.range t).filter fun i => factor u k i = b).card +
        ((Finset.range t).filter fun i => factor u k (i + 1) = rc c b).card := by
    have hsub : (Finset.univ : Finset α) ⊆
        ((Finset.range t).filter fun i => factor u k i = b).image
            (fun i => factor u (k + 1) i (Fin.last k)) ∪
          ((Finset.range t).filter fun i => factor u k (i + 1) = rc c b).image
            (fun i => rc c (factor u (k + 1) i) (Fin.last k)) := by
      intro a _
      have hx := hdead (Fin.snoc (α := fun _ => α) b a) (Fin.init_snoc _ _)
      rcases List.mem_append.1 hx with h | h
      · obtain ⟨i, hi, he⟩ := mem_windows.1 h
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2
          ⟨Finset.mem_range.2 hi, ?_⟩, ?_⟩)
        · have := congrArg Fin.init he
          rwa [Fin.init_snoc, init_factor] at this
        · rw [he, Fin.snoc_last]
      · obtain ⟨y, hy, he⟩ := List.mem_map.1 h
        obtain ⟨i, hi, rfl⟩ := mem_windows.1 hy
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2
          ⟨Finset.mem_range.2 hi, ?_⟩, ?_⟩)
        · have h1 := congrArg Fin.init he
          rw [init_rc, Fin.init_snoc, tail_factor] at h1
          rw [← h1, rc_rc hc]
        · rw [he, Fin.snoc_last]
    calc Fintype.card α = (Finset.univ : Finset α).card := Finset.card_univ.symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have hic : ((Finset.range t).filter fun i => factor u k (i + 1) = b).card +
      ((Finset.range t).filter fun i => factor u k i = rc c b).card ≤ Fintype.card α := by
    have hcons : ∀ i, Fin.cons (factor u (k + 1) i 0) (factor u k (i + 1)) =
        factor u (k + 1) i := fun i => by
      have := Fin.cons_self_tail (factor u (k + 1) i)
      rwa [tail_factor] at this
    have hcons' : ∀ i, Fin.cons (rc c (factor u (k + 1) i) 0) (rc c (factor u k i)) =
        rc c (factor u (k + 1) i) := fun i => by
      have := Fin.cons_self_tail (rc c (factor u (k + 1) i))
      rwa [tail_rc, init_factor] at this
    have hinj1 : Set.InjOn (fun i => factor u (k + 1) i 0)
        ((Finset.range t).filter fun i => factor u k (i + 1) = b) := by
      intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj hij
      apply hinj i hi.1 j hj.1
      rw [← hcons i, ← hcons j, hi.2, hj.2, hij]
    have hinj2 : Set.InjOn (fun i => rc c (factor u (k + 1) i) 0)
        ((Finset.range t).filter fun i => factor u k i = rc c b) := by
      intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj hij
      apply hinj i hi.1 j hj.1
      apply rc_injective hc
      rw [← hcons' i, ← hcons' j, hi.2, hj.2, hij]
    have hdisj : Disjoint
        (((Finset.range t).filter fun i => factor u k (i + 1) = b).image
          fun i => factor u (k + 1) i 0)
        (((Finset.range t).filter fun i => factor u k i = rc c b).image
          fun i => rc c (factor u (k + 1) i) 0) := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 ha'
      simp only [Finset.mem_filter, Finset.mem_range] at hi hj
      apply hnorc i hi.1 j hj.1
      rw [← hcons i, ← hcons' j, hi.2, hj.2, rc_rc hc, hij]
    have hu := Finset.card_union_add_card_inter
      (((Finset.range t).filter fun i => factor u k (i + 1) = b).image
        fun i => factor u (k + 1) i 0)
      (((Finset.range t).filter fun i => factor u k i = rc c b).image
        fun i => rc c (factor u (k + 1) i) 0)
    rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty, Nat.add_zero,
      Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2] at hu
    rw [← hu]
    exact Finset.card_le_univ _
  by_contra hne
  have e1 := card_filter_range_add (factor u k) b t
  have e2 := card_filter_range_add (factor u k) (rc c b) t
  have h0 : ¬ factor u k 0 = b := fun h => hne h.symm
  simp only [← hb_def, h0, ↓reduceIte] at e1
  obtain ⟨r, hr⟩ := even_card hc hf
  by_cases hrb : rc c b = b
  · rw [hrb] at hdc hic
    omega
  · have h3 : ¬ b = rc c b := fun h => hrb h.symm
    simp only [← hb_def, h3, ↓reduceIte] at e2
    omega

private theorem good_length_le [Fintype α] {k : ℕ} {L : List (Fin k → α)} (hL : Good c L) :
    2 * L.length ≤ Fintype.card α ^ k := by
  have := hL.length_le_card
  simp only [List.length_append, List.length_map, Fintype.card_fun, Fintype.card_fin] at this
  omega

private theorem mem_used_rotate {k : ℕ} {L : List (Fin k → α)} (r : ℕ) {x : Fin k → α} :
    x ∈ L.rotate r ++ (L.rotate r).map (rc c) ↔ x ∈ L ++ L.map (rc c) :=
  ((L.rotate_perm r).append ((L.rotate_perm r).map _)).mem_iff

private theorem good_rotate {k : ℕ} {L : List (Fin k → α)} (hL : Good c L) (r : ℕ) :
    Good c (L.rotate r) :=
  ((L.rotate_perm r).append ((L.rotate_perm r).map _)).nodup_iff.2 hL

/-- A longest sequence uses every edge leaving its last vertex. -/
private theorem deadEnd_append (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a) {m T : ℕ}
    {v : ℕ → α} (hv : Good c (windows (2 * m + 1) T v))
    (hmax : ∀ w : ℕ → α, ¬ Good c (windows (2 * m + 1) (T + 1) w)) (x : Fin (2 * m + 1) → α)
    (hx : Fin.init x = factor v (2 * m) T) :
    x ∈ windows (2 * m + 1) T v ++ (windows (2 * m + 1) T v).map (rc c) := by
  by_contra h
  apply hmax (fun n => if n = T + 2 * m then x (Fin.last (2 * m)) else v n)
  rw [windows_append_word v x hx]
  exact good_append hc hv h (rc_ne_self_odd hf x)

/-- A longest sequence uses every edge entering its first vertex. -/
private theorem deadEnd_prepend (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a) {m T : ℕ}
    {v : ℕ → α} (hv : Good c (windows (2 * m + 1) T v))
    (hmax : ∀ w : ℕ → α, ¬ Good c (windows (2 * m + 1) (T + 1) w)) (x : Fin (2 * m + 1) → α)
    (hx : Fin.tail x = factor v (2 * m) 0) :
    x ∈ windows (2 * m + 1) T v ++ (windows (2 * m + 1) T v).map (rc c) := by
  by_contra h
  apply hmax (fun n => if n = 0 then x 0 else v (n - 1))
  rw [windows_prepend_word v x hx]
  exact good_cons hc hv h (rc_ne_self_odd hf x)

/-- A longest sequence whose windows and their reverse complements are pairwise distinct uses
every word. -/
private theorem full_of_maximal [Finite α] (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a)
    {m T : ℕ} {u : ℕ → α} (hT : 1 ≤ T) (hu : Good c (windows (2 * m + 1) T u))
    (hmax : ∀ w : ℕ → α, ¬ Good c (windows (2 * m + 1) (T + 1) w)) (y : Fin (2 * m + 1) → α) :
    y ∈ windows (2 * m + 1) T u ++ (windows (2 * m + 1) T u).map (rc c) := by
  set L := windows (2 * m + 1) T u with hL_def
  have hclosed : factor u (2 * m) T = factor u (2 * m) 0 :=
    closed_of_deadEnd hc hf hu (deadEnd_append hc hf hu hmax)
  have hcl : ∀ j < 2 * m, u (T + j) = u j := fun j hj => by
    have := congrFun hclosed ⟨j, hj⟩
    simpa using this
  have hper : ∀ n, n < T + 2 * m → u n = u (n % T) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h : n < T
      · rw [Nat.mod_eq_of_lt h]
      · have h1 : n - T < 2 * m := by omega
        have h2 : n = T + (n - T) := by omega
        rw [h2, hcl _ h1, ih (n - T) (by omega) (by omega), Nat.add_mod_left]
  have hlen : L.length = T := by simp [hL_def, windows]
  -- every rotation of the closed sequence is again longest
  have hrot : ∀ r < T, (∀ x : Fin (2 * m + 1) → α, Fin.init x = factor u (2 * m) r →
      x ∈ L ++ L.map (rc c)) ∧ (∀ x : Fin (2 * m + 1) → α, Fin.tail x = factor u (2 * m) r →
      x ∈ L ++ L.map (rc c)) := by
    intro r hr
    have hq : windows (2 * m + 1) T (fun n => u ((n + r) % T)) = L.rotate r := by
      apply List.ext_getElem
      · simp [hL_def, windows]
      · intro i h1 h2
        have hi : i < T := by simpa [windows] using h1
        simp only [windows, List.getElem_map, List.getElem_range, List.getElem_rotate, hL_def,
          List.length_map, List.length_range]
        funext j
        have hj := j.isLt
        simp only [factor_apply]
        rw [hper ((i + r) % T + j) (by have := Nat.mod_lt (i + r) (by omega : 0 < T); omega)]
        congr 1
        rw [Nat.add_mod ((i + r) % T) j T, Nat.mod_mod, ← Nat.add_mod, Nat.add_right_comm]
    have hvert : ∀ s, s = 0 ∨ s = T → factor (fun n => u ((n + r) % T)) (2 * m) s =
        factor u (2 * m) r := by
      intro s hs
      funext j
      have hj := j.isLt
      simp only [factor_apply]
      rw [hper (r + j) (by omega)]
      congr 1
      rcases hs with rfl | rfl
      · rw [Nat.zero_add, Nat.add_comm]
      · rw [Nat.add_assoc, Nat.add_mod_left, Nat.add_comm]
    have hgq : Good c (windows (2 * m + 1) T (fun n => u ((n + r) % T))) := by
      rw [hq]
      exact good_rotate hu r
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := deadEnd_append hc hf hgq hmax x (by rw [hvert T (Or.inr rfl)]; exact hx)
      rwa [hq, mem_used_rotate] at this
    · have := deadEnd_prepend hc hf hgq hmax x (by rw [hvert 0 (Or.inl rfl)]; exact hx)
      rwa [hq, mem_used_rotate] at this
  have hout : ∀ r ≤ T, ∀ x : Fin (2 * m + 1) → α, Fin.init x = factor u (2 * m) r →
      x ∈ L ++ L.map (rc c) := by
    intro r hr x hx
    rcases Nat.lt_or_eq_of_le hr with hr | rfl
    · exact (hrot r hr).1 x hx
    · exact (hrot 0 (by omega)).1 x (hx.trans hclosed)
  -- walk from the first vertex to `y`: every window of the walk is used
  let w : ℕ → α := fun n =>
    if n < 2 * m then u n else if h : n - 2 * m < 2 * m + 1 then y ⟨n - 2 * m, h⟩ else y 0
  have hstep : ∀ i ≤ 2 * m, factor w (2 * m + 1) i ∈ L ++ L.map (rc c) := by
    intro i
    induction i with
    | zero =>
      intro _
      apply hout 0 (Nat.zero_le _)
      rw [init_factor]
      funext j
      simp [w, factor_apply, j.isLt]
    | succ i ih =>
      intro hi
      have he := ih (by omega)
      have hinit : Fin.init (factor w (2 * m + 1) (i + 1)) =
          Fin.tail (factor w (2 * m + 1) i) := by
        rw [tail_factor_eq_init_factor]
      rcases List.mem_append.1 he with h | h
      · obtain ⟨r, hr, hre⟩ := mem_windows.1 h
        apply hout (r + 1) (by omega)
        rw [hinit, ← hre, tail_factor]
      · obtain ⟨z, hz, hze⟩ := List.mem_map.1 h
        obtain ⟨r, hr, rfl⟩ := mem_windows.1 hz
        have hrc := (hrot r hr).2 (rc c (factor w (2 * m + 1) (i + 1))) (by
          rw [tail_rc, hinit, ← hze, tail_rc, init_factor, rc_rc hc])
        simpa [rc_rc hc] using rc_mem_used hc hrc
  have hy : factor w (2 * m + 1) (2 * m) = y := by
    funext j
    simp [w, factor_apply, j.isLt]
  rw [← hy]
  exact hstep _ le_rfl

/-- **Optimal RC complete sequences of odd order.** Let `α` be a nonempty finite alphabet and
`c : α → α` an involution that fixes no letter. For every natural number `m` there is a
reverse-complement-complete sequence of order `2 * m + 1` with `t` windows, where
`2 * t = |α| ^ (2 * m + 1)`; by `card_pow_add_card_palindromes_le` no RC complete sequence of
that order is shorter, and by `two_mul_eq_card_pow_iff` its windows and the windows of its
reverse complement are pairwise distinct and together are all the words of length `2 * m + 1`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.2,
Theorem 2 (Algorithm 1, Lemmas 1–3, Corollary 1). -/
theorem exists_isRCComplete_odd [Fintype α] [Nonempty α] (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) (m : ℕ) :
    ∃ t, ∃ u : ℕ → α, 2 * t = Fintype.card α ^ (2 * m + 1) ∧
      IsRCComplete c (2 * m + 1) t u := by
  classical
  set N := Fintype.card α ^ (2 * m + 1)
  let S : ℕ → Prop := fun t => ∃ u : ℕ → α, Good c (windows (2 * m + 1) t u)
  have hbound : ∀ t, S t → 2 * t ≤ N := by
    rintro t ⟨u, hu⟩
    simpa [windows] using good_length_le hu
  have hS1 : S 1 := by
    refine ⟨fun _ => Classical.arbitrary α, ?_⟩
    have hne := rc_ne_self_odd hf (factor (fun _ => Classical.arbitrary α) (2 * m + 1) 0)
    simp only [Good, windows, List.range_one, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    exact fun h => hne h.symm
  have h1N : 1 ≤ N := by have := hbound 1 hS1; omega
  set T := Nat.findGreatest S N
  have hT : S T := Nat.findGreatest_spec h1N hS1
  have hmax : ∀ t, S t → t ≤ T := fun t ht => Nat.le_findGreatest (by
    have := hbound t ht; omega) ht
  have hT1 : 1 ≤ T := hmax 1 hS1
  obtain ⟨u, hu⟩ := hT
  have hmax' : ∀ w : ℕ → α, ¬ Good c (windows (2 * m + 1) (T + 1) w) := fun w hw => by
    have := hmax (T + 1) ⟨w, hw⟩
    omega
  have hfull := full_of_maximal hc hf hT1 hu hmax'
  refine ⟨T, u, ?_, fun x => ?_⟩
  · have h1 := List.toFinset_card_of_nodup hu
    have h2 : (windows (2 * m + 1) T u ++ (windows (2 * m + 1) T u).map (rc c)).toFinset =
        Finset.univ := Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (hfull x)
    rw [h2, Finset.card_univ] at h1
    simp only [Fintype.card_fun, Fintype.card_fin, List.length_append, List.length_map,
      windows, List.length_range] at h1
    omega
  · rcases List.mem_append.1 (hfull x) with h | h
    · obtain ⟨i, hi, hx⟩ := mem_windows.1 h
      exact ⟨i, hi, Or.inl hx⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      obtain ⟨i, hi, rfl⟩ := mem_windows.1 hz
      exact ⟨i, hi, Or.inr (rc_rc hc _).symm⟩

/-- **Optimal length for odd order.** Let `α` be a nonempty finite alphabet and `c : α → α` an
involution that fixes no letter. For every natural number `m`, the optimal length of the
reverse-complement-complete sequences of order `2 * m + 1` satisfies
`2 * minLength c (2 * m + 1) = |α| ^ (2 * m + 1)`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1
(Proposition 1) and Section 3.2 (Theorem 2). -/
theorem two_mul_minLength_odd [Fintype α] [Nonempty α] (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) (m : ℕ) :
    2 * minLength c (2 * m + 1) = Fintype.card α ^ (2 * m + 1) := by
  classical
  obtain ⟨t, u, ht, hu⟩ := exists_isRCComplete_odd hc hf m
  obtain ⟨u', hu'⟩ : minLength c (2 * m + 1) ∈ {t | ∃ u : ℕ → α, IsRCComplete c (2 * m + 1) t u} :=
    Nat.sInf_mem ⟨t, u, hu⟩
  have h1 := card_pow_add_card_palindromes_le hc hu'
  have h2 : minLength c (2 * m + 1) ≤ t := Nat.sInf_le ⟨u, hu⟩
  omega

/-- **The bound is not attained for even order at least four.** Let `α` be a finite alphabet,
`c : α → α` an involution that fixes no letter, and `x`, `y` letters with `y ≠ x` and
`y ≠ c x`. Let `n ≥ 1` and `t` be natural numbers and `u : ℕ → α`. If the sequence with `t`
windows of length `2 * n + 2` read off `u` is reverse-complement complete, then
`|α| ^ (2 * n + 2) + |α| ^ (n + 1) < 2 * t`: the lower bound of
`card_pow_add_card_palindromes_le`, whose palindrome count is `|α| ^ (n + 1)`, is strict.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1 (remark
after Proposition 1), Section 3.3 (opening) and Section 4 (Table 1). -/
theorem card_pow_add_lt_two_mul_even [Fintype α] (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {x y : α} (hyx : y ≠ x) (hyc : y ≠ c x) {n t : ℕ} (hn : 1 ≤ n)
    {u : ℕ → α} (h : IsRCComplete c (2 * n + 2) t u) :
    Fintype.card α ^ (2 * n + 2) + Fintype.card α ^ (n + 1) < 2 * t := by
  classical
  change IsRCComplete c (2 * n + 1 + 1) t u at h
  have hpow : Fintype.card α ^ (2 * n + 1 + 1) = Fintype.card α ^ (2 * n + 2) := rfl
  by_contra hle
  have hle' := Nat.le_of_not_lt hle
  have hP : (palindromes c (2 * n + 1 + 1)).card = Fintype.card α ^ (n + 1) := by
    have := card_palindromes_even hc (n + 1)
    rwa [show 2 * (n + 1) = 2 * n + 1 + 1 by omega] at this
  set L := windows (2 * n + 1 + 1) t u with hL_def
  have hcov := forall_mem_of_isRCComplete hc h
  have hU : L.toFinset ∪ (L.map (rc c)).toFinset = Finset.univ := by
    rw [← List.toFinset_append]
    exact Finset.eq_univ_iff_forall.2 fun z => List.mem_toFinset.2 (hcov z)
  have hpalL : ∀ p, rc c p = p → p ∈ L := by
    intro p hp
    obtain ⟨i, hi, hi' | hi'⟩ := h p
    · exact mem_windows.2 ⟨i, hi, hi'⟩
    · exact mem_windows.2 ⟨i, hi, hi'.trans hp⟩
  have hPsub : palindromes c (2 * n + 1 + 1) ⊆ L.toFinset ∩ (L.map (rc c)).toFinset := by
    intro p hp
    simp only [palindromes, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_inter, List.mem_toFinset]
    exact ⟨hpalL p hp, List.mem_map.2 ⟨p, hpalL p hp, hp⟩⟩
  have h1 := Finset.card_union_add_card_inter L.toFinset (L.map (rc c)).toFinset
  have h2 : L.toFinset.card ≤ t := by simpa [hL_def, windows] using List.toFinset_card_le L
  have h3 : (L.map (rc c)).toFinset.card ≤ t := by
    simpa [hL_def, windows] using List.toFinset_card_le (L.map (rc c))
  have h4 := Finset.card_le_card hPsub
  rw [hU, Finset.card_univ] at h1
  simp only [Fintype.card_fun, Fintype.card_fin] at h1
  have hLt : L.length = t := by simp [hL_def, windows]
  have hnd : L.Nodup := nodup_of_length_le_card_toFinset L (by omega)
  have hinter : L.toFinset ∩ (L.map (rc c)).toFinset = palindromes c (2 * n + 1 + 1) :=
    (Finset.eq_of_subset_of_card_le hPsub (by omega)).symm
  have hpair : ∀ z, z ∈ L → rc c z ∈ L → rc c z = z := by
    intro z hz hz'
    have : z ∈ L.toFinset ∩ (L.map (rc c)).toFinset := by
      simp only [Finset.mem_inter, List.mem_toFinset]
      exact ⟨hz, List.mem_map.2 ⟨rc c z, hz', rc_rc hc z⟩⟩
    rw [hinter] at this
    simpa [palindromes] using this
  have hinj : ∀ i < t, ∀ j < t,
      factor u (2 * n + 1 + 1) i = factor u (2 * n + 1 + 1) j → i = j :=
    fun i hi j hj hij => List.inj_on_of_nodup_map hnd (List.mem_range.2 hi)
      (List.mem_range.2 hj) hij
  have hcons : ∀ i, Fin.cons (factor u (2 * n + 1 + 1) i 0) (factor u (2 * n + 1) (i + 1)) =
      factor u (2 * n + 1 + 1) i := fun i => by
    have := Fin.cons_self_tail (factor u (2 * n + 1 + 1) i)
    rwa [tail_factor] at this
  have hcons' : ∀ i, Fin.cons (rc c (factor u (2 * n + 1 + 1) i) 0)
      (rc c (factor u (2 * n + 1) i)) = rc c (factor u (2 * n + 1 + 1) i) := fun i => by
    have := Fin.cons_self_tail (rc c (factor u (2 * n + 1 + 1) i))
    rwa [tail_rc, init_factor] at this
  -- a vertex that starts a palindrome but ends none is an end of one of the two paths
  have hsrc : ∀ v : Fin (2 * n + 1) → α, (∃ p, rc c p = p ∧ Fin.init p = v) →
      (∀ q : Fin (2 * n + 1 + 1) → α, rc c q = q → Fin.tail q ≠ v) →
      v ∈ [factor u (2 * n + 1) 0, factor u (2 * n + 1) t, rc c (factor u (2 * n + 1) 0),
        rc c (factor u (2 * n + 1) t)] := by
    rintro v ⟨p, hp, hpv⟩ hnot
    by_contra hv
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    obtain ⟨hv1, hv2, hv3, hv4⟩ := hv
    have e1 := card_filter_range_add (factor u (2 * n + 1)) v t
    have e2 := card_filter_range_add (factor u (2 * n + 1)) (rc c v) t
    have n1 : ¬ factor u (2 * n + 1) t = v := fun e => hv2 e.symm
    have n2 : ¬ factor u (2 * n + 1) 0 = v := fun e => hv1 e.symm
    have n3 : ¬ factor u (2 * n + 1) t = rc c v := fun e => hv4 (by rw [e, rc_rc hc])
    have n4 : ¬ factor u (2 * n + 1) 0 = rc c v := fun e => hv3 (by rw [e, rc_rc hc])
    simp only [n1, n2, n3, n4, ↓reduceIte] at e1 e2
    have hout : Fintype.card α + 1 ≤
        ((Finset.range t).filter fun i => factor u (2 * n + 1) i = v).card +
          ((Finset.range t).filter fun i => factor u (2 * n + 1) (i + 1) = rc c v).card := by
      have hAB : ((Finset.range t).filter fun i => factor u (2 * n + 1) i = v).image
            (fun i => factor u (2 * n + 1 + 1) i (Fin.last _)) ∪
          ((Finset.range t).filter fun i => factor u (2 * n + 1) (i + 1) = rc c v).image
            (fun i => rc c (factor u (2 * n + 1 + 1) i) (Fin.last _)) = Finset.univ := by
        apply Finset.eq_univ_iff_forall.2
        intro a
        rcases List.mem_append.1 (hcov (Fin.snoc (α := fun _ => α) v a)) with h' | h'
        · obtain ⟨i, hi, he⟩ := mem_windows.1 h'
          refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2
            ⟨Finset.mem_range.2 hi, ?_⟩, ?_⟩)
          · have := congrArg Fin.init he
            rwa [Fin.init_snoc, init_factor] at this
          · rw [he, Fin.snoc_last]
        · obtain ⟨z, hz, he⟩ := List.mem_map.1 h'
          obtain ⟨i, hi, rfl⟩ := mem_windows.1 hz
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2
            ⟨Finset.mem_range.2 hi, ?_⟩, ?_⟩)
          · have h1 := congrArg Fin.init he
            rw [init_rc, Fin.init_snoc, tail_factor] at h1
            rw [← h1, rc_rc hc]
          · rw [he, Fin.snoc_last]
      have hpA : p (Fin.last _) ∈
          ((Finset.range t).filter fun i => factor u (2 * n + 1) i = v).image
            (fun i => factor u (2 * n + 1 + 1) i (Fin.last _)) ∩
          ((Finset.range t).filter fun i => factor u (2 * n + 1) (i + 1) = rc c v).image
            (fun i => rc c (factor u (2 * n + 1 + 1) i) (Fin.last _)) := by
        obtain ⟨i, hi, hpi⟩ := mem_windows.1 (hpalL p hp)
        refine Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_filter.2
          ⟨Finset.mem_range.2 hi, ?_⟩, by simp only [hpi]⟩, Finset.mem_image.2 ⟨i,
          Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_⟩, by simp only [hpi, hp]⟩⟩
        · rw [← init_factor, hpi, hpv]
        · rw [← tail_factor, hpi, ← hp, tail_rc, hpv]
      have hc1 := Finset.card_union_add_card_inter
        (((Finset.range t).filter fun i => factor u (2 * n + 1) i = v).image
          (fun i => factor u (2 * n + 1 + 1) i (Fin.last _)))
        (((Finset.range t).filter fun i => factor u (2 * n + 1) (i + 1) = rc c v).image
          (fun i => rc c (factor u (2 * n + 1 + 1) i) (Fin.last _)))
      rw [hAB, Finset.card_univ] at hc1
      have hc2 := Finset.card_pos.2 ⟨_, hpA⟩
      have hc3 := Finset.card_image_le
        (s := (Finset.range t).filter fun i => factor u (2 * n + 1) i = v)
        (f := fun i => factor u (2 * n + 1 + 1) i (Fin.last _))
      have hc4 := Finset.card_image_le
        (s := (Finset.range t).filter fun i => factor u (2 * n + 1) (i + 1) = rc c v)
        (f := fun i => rc c (factor u (2 * n + 1 + 1) i) (Fin.last _))
      omega
    have hin : ((Finset.range t).filter fun i => factor u (2 * n + 1) (i + 1) = v).card +
        ((Finset.range t).filter fun i => factor u (2 * n + 1) i = rc c v).card ≤
          Fintype.card α := by
      have hinj1 : Set.InjOn (fun i => factor u (2 * n + 1 + 1) i 0)
          ((Finset.range t).filter fun i => factor u (2 * n + 1) (i + 1) = v) := by
        intro i hi j hj hij
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj hij
        apply hinj i hi.1 j hj.1
        rw [← hcons i, ← hcons j, hi.2, hj.2, hij]
      have hinj2 : Set.InjOn (fun i => rc c (factor u (2 * n + 1 + 1) i) 0)
          ((Finset.range t).filter fun i => factor u (2 * n + 1) i = rc c v) := by
        intro i hi j hj hij
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj hij
        apply hinj i hi.1 j hj.1
        apply rc_injective hc
        rw [← hcons' i, ← hcons' j, hi.2, hj.2, hij]
      have hdisj : Disjoint
          (((Finset.range t).filter fun i => factor u (2 * n + 1) (i + 1) = v).image
            fun i => factor u (2 * n + 1 + 1) i 0)
          (((Finset.range t).filter fun i => factor u (2 * n + 1) i = rc c v).image
            fun i => rc c (factor u (2 * n + 1 + 1) i) 0) := by
        rw [Finset.disjoint_left]
        intro a ha ha'
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 ha'
        simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        have heq : factor u (2 * n + 1 + 1) i = rc c (factor u (2 * n + 1 + 1) j) := by
          rw [← hcons i, ← hcons' j, hi.2, hj.2, rc_rc hc, hij]
        have hpal : rc c (factor u (2 * n + 1 + 1) i) = factor u (2 * n + 1 + 1) i :=
          hpair _ (mem_windows.2 ⟨i, hi.1, rfl⟩) (by
            rw [heq, rc_rc hc]
            exact mem_windows.2 ⟨j, hj.1, rfl⟩)
        exact hnot _ hpal (by rw [tail_factor]; exact hi.2)
      have hu := Finset.card_union_add_card_inter
        (((Finset.range t).filter fun i => factor u (2 * n + 1) (i + 1) = v).image
          fun i => factor u (2 * n + 1 + 1) i 0)
        (((Finset.range t).filter fun i => factor u (2 * n + 1) i = rc c v).image
          fun i => rc c (factor u (2 * n + 1 + 1) i) 0)
      rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty, Nat.add_zero,
        Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2] at hu
      rw [← hu]
      exact Finset.card_le_univ _
    omega
  -- five such vertices, but at most four ends
  have hpalTail : ∀ (q : Fin (2 * n + 1 + 1) → α) (v : Fin (2 * n + 1) → α), rc c q = q →
      Fin.tail q = v → v ⟨n, by omega⟩ = c (v ⟨n - 1, by omega⟩) := by
    intro q v hq hqv
    have e := congrFun hq ⟨n + 1, by omega⟩
    have ea := congrFun hqv ⟨n, by omega⟩
    have eb := congrFun hqv ⟨n - 1, by omega⟩
    dsimp only [rc, Fin.tail] at e ea eb
    have i1 : (Fin.succ ⟨n, by omega⟩ : Fin (2 * n + 1 + 1)) = ⟨n + 1, by omega⟩ :=
      Fin.ext (by simp)
    have i2 : (Fin.succ ⟨n - 1, by omega⟩ : Fin (2 * n + 1 + 1)) =
        Fin.rev ⟨n + 1, by omega⟩ := Fin.ext (by simp only [Fin.val_succ, Fin.val_rev]; omega)
    rw [← ea, ← eb, i1, i2, e]
  have hs : ∀ z, (fun j : Fin (2 * n + 1) => if (j : ℕ) ≤ n then z else c z) ∈
      [factor u (2 * n + 1) 0, factor u (2 * n + 1) t, rc c (factor u (2 * n + 1) 0),
        rc c (factor u (2 * n + 1) t)] := by
    intro z
    refine hsrc _ ⟨fun j => if (j : ℕ) ≤ n then z else c z, ?_, rfl⟩ fun q hq hqv => ?_
    · funext j
      have := j.isLt
      simp only [rc, Fin.val_rev]
      split_ifs <;> first | omega | rfl | exact hc z
    · have := hpalTail q _ hq hqv
      simp only [le_refl, ↓reduceIte, show n - 1 ≤ n by omega] at this
      exact hf z this.symm
  have h5 : (fun j : Fin (2 * n + 1) => if (j : ℕ) < n then x else if (j : ℕ) = n then y else
      if (j : ℕ) = n + 1 then c y else c x) ∈
      [factor u (2 * n + 1) 0, factor u (2 * n + 1) t, rc c (factor u (2 * n + 1) 0),
        rc c (factor u (2 * n + 1) t)] := by
    refine hsrc _ ⟨fun j => if (j : ℕ) < n then x else if (j : ℕ) = n then y else
      if (j : ℕ) = n + 1 then c y else c x, ?_, rfl⟩ fun q hq hqv => ?_
    · funext j
      have := j.isLt
      simp only [rc, Fin.val_rev]
      split_ifs <;> first | omega | rfl | exact hc _
    · have := hpalTail q _ hq hqv
      simp only [lt_irrefl, ↓reduceIte, show n - 1 < n by omega] at this
      exact hyc this
  have hcx : x ≠ c x := fun e => hf x e.symm
  have hcy : y ≠ c y := fun e => hf y e.symm
  have hxcy : x ≠ c y := fun e => hyc (by rw [e, hc])
  have hcxcy : c x ≠ c y := fun e => hyx (by rw [← hc x, e, hc])
  let l : List (Fin (2 * n + 1) → α) := [fun j => if (j : ℕ) ≤ n then x else c x,
    fun j => if (j : ℕ) ≤ n then c x else c (c x), fun j => if (j : ℕ) ≤ n then y else c y,
    fun j => if (j : ℕ) ≤ n then c y else c (c y), fun j => if (j : ℕ) < n then x else
      if (j : ℕ) = n then y else if (j : ℕ) = n + 1 then c y else c x]
  have hl : (l.map fun v => (v ⟨0, by omega⟩, v ⟨n, by omega⟩)).Nodup := by
    simp only [l, List.map_cons, List.map_nil, Nat.zero_le, le_refl, ↓reduceIte,
      show 0 < n by omega, lt_irrefl]
    simp [hyx, hcx, hcy, hxcy, hcxcy, hyx.symm, hyc.symm, hcx.symm, hcy.symm, hxcy.symm]
  have hsub : l.toFinset ⊆ [factor u (2 * n + 1) 0, factor u (2 * n + 1) t,
      rc c (factor u (2 * n + 1) 0), rc c (factor u (2 * n + 1) t)].toFinset := by
    intro v hv
    rw [List.mem_toFinset] at hv ⊢
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact hs x
    · exact hs (c x)
    · exact hs y
    · exact hs (c y)
    · exact h5
  have hc5 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hl.of_map _)] at hc5
  have hc4 := List.toFinset_card_le [factor u (2 * n + 1) 0, factor u (2 * n + 1) t,
    rc c (factor u (2 * n + 1) 0), rc c (factor u (2 * n + 1) t)]
  simp only [l, List.length_cons, List.length_nil] at hc5 hc4
  omega

end Construction

end MetaMathlibExt.ReverseComplement
