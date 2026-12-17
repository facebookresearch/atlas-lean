/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.SecondNeighborhood
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-!
# Bit budgets for labelled sparse digraphs

A fixed-width word is a function from a finite interval of bit positions to `Bool`.
The upper bound counts padded rows of destinations. For the lower bound, disjoint source
and destination blocks support a directed matching for every permutation. Extra vertices
can remain isolated, so the counting obstruction applies to odd as well as even orders.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The stated bit budgets for labelled sparse
digraphs and the matching obstruction are proved here.
-/

public section

namespace Digraph.SparseEncoding

open SecondNeighborhood

/-- **Labelled digraphs with bounded total degree.** The vertex labels are $\{0,\ldots,n-1\}$.
Loops are
excluded; at each label the number of outgoing arcs plus the number of incoming arcs is at
most $d$. Oppositely oriented arcs between two labels count separately.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The loopless labelled family with a bound on
total degree is defined here. -/
@[expose] def Bounded (n d : ℕ) := {G : Digraph (Fin n) //
  (∀ v, ¬G.Adj v v) ∧ ∀ v, outDegree G v + {u | G.Adj u v}.ncard ≤ d}

private def slot {n d : ℕ} (s : Finset (Fin n)) (j : Fin d) := (s.sort (· ≤ ·))[j.val]?

private theorem mem_iff_slot {n d : ℕ} {s : Finset (Fin n)} (hs : s.card ≤ d) (v : Fin n) :
    v ∈ s ↔ ∃ j : Fin d, slot s j = some v := by
  rw [← Finset.mem_sort (· ≤ ·), List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    have hlt := (List.getElem?_eq_some_iff.mp hi).choose
    rw [Finset.length_sort] at hlt
    exact ⟨⟨i, hlt.trans_le hs⟩, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨j.val, hj⟩

/-- **Padded row encoding.** Any family of labelled digraphs on $n$ vertices with at most $d$
outgoing arcs per vertex embeds into words of $b$ bits whenever $d * n * (⌊log₂ n⌋ + 1) ≤ b$.
No restriction on incoming arcs or loops is needed for this upper bound.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The padded-row encoding bound under the
outgoing-degree hypothesis is proved here. -/
theorem exists_encoding_of_outDegree {n d b : ℕ} (S : Set (Digraph (Fin n)))
    (hs : ∀ G ∈ S, ∀ v, outDegree G v ≤ d) (hb : d * n * (Nat.log 2 n + 1) ≤ b) :
    Nonempty (S ↪ (Fin b → Bool)) := by
  classical
  let row (G : S) (u : Fin n) := (outNeighborhood G.val u).toFinset
  have hrow (G : S) (u : Fin n) : (row G u).card ≤ d := by
    simpa only [outDegree, Set.ncard_eq_toFinset_card', row] using hs G G.property u
  let table (G : S) (u : Fin n) (j : Fin d) := slot (row G u) j
  have inj : Function.Injective table := by
    intro G H h
    apply Subtype.ext
    ext u v
    change v ∈ outNeighborhood G.val u ↔ v ∈ outNeighborhood H.val u
    suffices ht : v ∈ row G u ↔ v ∈ row H u by simpa only [row, Set.mem_toFinset] using ht
    rw [mem_iff_slot (hrow G u), mem_iff_slot (hrow H u)]
    exact exists_congr fun j ↦ Iff.of_eq (congrArg (· = some v) (congrFun (congrFun h u) j))
  refine ⟨(⟨table, inj⟩ : S ↪ (Fin n → Fin d → Option (Fin n))).trans
    (Function.Embedding.nonempty_of_card_le ?_).some⟩
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Fintype.card_bool, ← pow_mul]
  calc
    (n + 1) ^ (d * n) ≤ (2 ^ (Nat.log 2 n + 1)) ^ (d * n) :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) _
    _ = 2 ^ (d * n * (Nat.log 2 n + 1)) := by rw [← pow_mul, Nat.mul_comm (Nat.log 2 n + 1)]
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb

/-- **Degree-ten upper budget.** From $n = 2$ onward, loopless labelled digraphs of total degree
at most ten can be distinguished by fixed-width words of $⌊1000 n log₂ n⌋$ bits.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The degree-ten upper bound with the stated
width is proved here. -/
theorem degreeTen_upper {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (Bounded n 10 ↪ (Fin ⌊1000 * (n : ℝ) * Real.logb 2 n⌋₊ → Bool)) := by
  apply exists_encoding_of_outDegree (d := 10) (S := {G : Digraph (Fin n) |
    (∀ v, ¬G.Adj v v) ∧ ∀ v, outDegree G v + {u | G.Adj u v}.ncard ≤ 10})
  · intro G hG v
    exact (Nat.le_add_right _ _).trans (hG.2 v)
  · apply Nat.le_floor
    have h₁ : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
    have h₂ := Real.natLog_le_logb n 2
    norm_num at h₂
    push_cast
    have hl : (1 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast h₁
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sub_nonneg.mpr h₂),
      mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sub_nonneg.mpr hl)]

-- An arc goes from label i to label m + π(i). No labels outside these blocks are used.
private def matching {m : ℕ} (n : ℕ) (π : Equiv.Perm (Fin m)) : Digraph (Fin n) :=
  ⟨fun u v ↦ ∃ i : Fin m, u.val = i.val ∧ v.val = m + (π i).val⟩

private theorem matching_degree {m n : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin n) :
    outDegree (matching n π) v + {u | (matching n π).Adj u v}.ncard ≤ 1 := by
  let O := outNeighborhood (matching n π) v
  let I : Set (Fin n) := {u | (matching n π).Adj u v}
  change O.ncard + I.ncard ≤ 1
  by_cases hv : v.val < m
  · have he : I = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, h⟩ ↦ by omega
    have hO : O.Subsingleton := by
      rintro a ⟨i, hi, ha⟩ b ⟨j, hj, hb⟩
      have hij : i = j := Fin.ext (hi.symm.trans hj)
      exact Fin.ext (ha.trans (hij ▸ hb.symm))
    simpa [he] using Set.ncard_le_one_iff_subsingleton.mpr hO
  · have he : O = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, h, _⟩ ↦ by
      exact hv (h ▸ i.isLt)
    have hI : I.Subsingleton := by
      rintro a ⟨i, ha, hi⟩ b ⟨j, hb, hj⟩
      have hij : i = j := π.injective (Fin.ext (by omega))
      exact Fin.ext (ha.trans (hij ▸ hb.symm))
    simpa [he] using Set.ncard_le_one_iff_subsingleton.mpr hI

/-- **Permutation matchings on fixed labels.** If $2m ≤ n$ and $d ≥ 1$, the permutations of
$Fin m$ embed into the loopless digraphs on $\{0,\ldots,n-1\}$ of total degree at most $d$. The
construction
uses directed matchings between two disjoint blocks and leaves the other labels isolated.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The embedding by directed permutation
matchings is defined here. -/
def permutationMatching {m n d : ℕ} (hn : 2 * m ≤ n) (hd : 1 ≤ d) :
    Equiv.Perm (Fin m) ↪ Bounded n d where
  toFun π := ⟨matching n π, fun _ ⟨i, h, h'⟩ ↦ by have := i.isLt; omega,
    fun v ↦ (matching_degree π v).trans hd⟩
  inj' := by
    intro π τ heq
    ext i
    let a : Fin n := ⟨i.val, by have := i.isLt; omega⟩
    let b : Fin n := ⟨m + (π i).val, by have := (π i).isLt; omega⟩
    have h : (matching n π).Adj a b := ⟨i, rfl, rfl⟩
    have hg := congrArg Subtype.val heq
    change matching n π = matching n τ at hg
    rw [hg] at h
    obtain ⟨j, hj, hk⟩ := h
    have hij : i = j := Fin.ext hj
    subst j
    exact Nat.add_left_cancel (hk : m + (π i).val = m + (τ i).val)

/-- **Arcs of the permutation code.** There is an arc from $u$ to $v$ exactly when $u$ labels
some source $i < m$ and $v$ has label $m + π(i)$. In particular labels at least $2m$ are isolated.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The adjacency characterization of the
encoded permutation is proved here. -/
theorem permutationMatching_adj_iff {m n d : ℕ} (hn : 2 * m ≤ n) (hd : 1 ≤ d)
    (π : Equiv.Perm (Fin m)) (u v : Fin n) :
    ((permutationMatching hn hd π).1).Adj u v ↔
      ∃ i : Fin m, u.val = i.val ∧ v.val = m + (π i).val := Iff.rfl

/-- **Factorial obstruction to fixed-width coding.** For $2m ≤ n$, even degree-one matchings
force any $b$-bit encoding of the loopless total-degree-$d$ class ($d ≥ 1$) to satisfy
$m! ≤ 2^b$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The factorial lower bound from degree-one
matchings is proved here. -/
theorem factorial_le_pow_of_embedding {m n d b : ℕ} (hn : 2 * m ≤ n) (hd : 1 ≤ d)
    (E : Bounded n d ↪ (Fin b → Bool)) : m.factorial ≤ 2 ^ b := by
  simpa [Fintype.card_perm] using Fintype.card_le_of_embedding ((permutationMatching hn hd).trans E)

/-- **Finite lower bit budget.** For $n ≥ 4$ and total degree bound $d ≥ 1$, an injective
fixed-width encoding on $n$ labels uses at least $r * ⌊log₂ r⌋$ bits, where $r = ⌊n/4⌋$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The explicit finite bit lower bound for
positive degree budgets is proved here. -/
theorem lower_bits {n d b : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) (E : Bounded n d ↪ (Fin b → Bool)) :
    n / 4 * Nat.log 2 (n / 4) ≤ b := by
  let r := n / 4
  have hr : r ≠ 0 := by dsimp [r]; omega
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  calc
    2 ^ (r * Nat.log 2 r) = (2 ^ Nat.log 2 r) ^ r := by rw [Nat.mul_comm r, pow_mul]
    _ ≤ (r + 1) ^ r := Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 hr).trans r.le_succ) _
    _ ≤ r.factorial * (r + 1) ^ r := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ (r + r).factorial := Nat.factorial_mul_pow_le_factorial
    _ ≤ 2 ^ b := factorial_le_pow_of_embedding (by dsimp [r]; omega) hd E

/-- **Insufficient width at degree ten.** For every $n ≥ 4096$, the loopless digraphs of total
degree at most ten on $\{0,\ldots,n-1\}$ do not embed into words of $⌊n log₂ n / 1000⌋ + 1000$ bits.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The degree-ten obstruction at the stated
width and range of orders is proved here. -/
theorem degreeTen_lower {n : ℕ} (hn : 4096 ≤ n) :
    ¬Nonempty (Bounded n 10 ↪ (Fin (⌊(n : ℝ) * Real.logb 2 n / 1000⌋₊ + 1000) → Bool)) := by
  rintro ⟨E⟩
  let r := n / 4
  let q := Nat.log 2 r
  have hr : 1000 ≤ r := by dsimp [r]; omega
  have hnr : n ≤ 5 * r := by dsimp [r]; omega
  have hq : 4 ≤ q := Nat.le_log_of_pow_le (by decide) (by change 16 ≤ r; omega)
  have he : Nat.log 2 n = q + 2 := by
    have h := Nat.log_div_base_pow 2 n 2
    change q = Nat.log 2 n - 2 at h
    omega
  have hlog : Real.logb 2 n ≤ (q : ℝ) + 3 := by
    have h := Nat.lt_floor_add_one (Real.logb 2 n)
    rw [show (2 : ℝ) = ↑(2 : ℕ) by norm_num, Real.natFloor_logb_natCast, he] at h
    push_cast at h
    linarith
  have hlog0 : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hw := Nat.floor_le (show 0 ≤ (n : ℝ) * Real.logb 2 n / 1000 by positivity)
  have hbudget := lower_bits (by omega) (by decide) E
  change r * q ≤ _ at hbudget
  have hb : (r : ℝ) * q ≤ ↑⌊(n : ℝ) * Real.logb 2 n / 1000⌋₊ + 1000 := by exact_mod_cast hbudget
  have hprod := mul_le_mul (show (n : ℝ) ≤ 5 * r by exact_mod_cast hnr) hlog hlog0 (by positivity)
  have h₄ : (4 : ℝ) * r ≤ r * q := by
    exact_mod_cast (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left r hq : 4 * r ≤ r * q)
  have h₅ : (1000 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

end Digraph.SparseEncoding
