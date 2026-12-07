/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.List.Triplewise

/-!
# Exchanging 101 and 110 in inversion sequences

Cut immediately before each new strict record. Keep the leading record of each block
fixed and reverse the rest of the block. Below the record there can be many entries,
but no two distinct values: such a pair would form `201` or `210` with the record.
Reversal interchanges the two possible orders of the lower entries and the extra
copies of the record. Every entry of a later block exceeds every entry of an earlier
block, by avoidance of `010` and `120`.

## References

* Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*,
  INTEGERS 24 (2024), Article A76, Theorem 12, first equivalence (p. 34).
* The offset bound and the passage between words and indexed sequences follow the analogous
  construction in `InversionSequenceWilf201210`; the permutation here acts on a different
  part of each block.
-/

namespace MetaMathlibExt
namespace RecordBlock

/-- The first implication rules out `010` and `120`; the second rules out `201` and
`210`. The final implication rules out `110` or `101`, respectively. -/
private def Allowed (no110 : Bool) (a x y : ℕ) : Prop :=
  (a < x → a < y) ∧ (x < a → y < a → x = y) ∧
    if no110 then x = a → a ≤ y else y = a → a ≤ x

private def patterns (no110 : Bool) : Set (Fin 3 → ℕ) :=
  {![0, 1, 0], if no110 then ![1, 1, 0] else ![1, 0, 1], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]}

private theorem allowed_iff (b : Bool) (x y z : ℕ) :
    Allowed b x y z ↔ ∀ p ∈ patterns b, ¬ InvSeqPatternSameOrder x y z p := by
  cases b <;> simp [Allowed, patterns, invSeqPatternSameOrder_iff] <;> omega

/-- Cut at the next strict record. Once a letter exceeds `a`, all later letters do too. -/
private theorem split_tail {b : Bool} {a : ℕ} {r : List ℕ} (h : r.Pairwise (Allowed b a)) :
    ∃ s w, r = s ++ w ∧ (∀ x ∈ s, x ≤ a) ∧ ∀ y ∈ w, a < y := by
  induction r with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons x r ih =>
    obtain ⟨hx, hr⟩ := List.pairwise_cons.mp h
    by_cases hxa : x ≤ a
    · obtain ⟨s, w, rfl, hs, hw⟩ := ih hr
      exact ⟨x :: s, w, rfl, List.forall_mem_cons.mpr ⟨hxa, hs⟩, hw⟩
    · have hax := lt_of_not_ge hxa
      exact ⟨[], x :: r, rfl, by simp,
        List.forall_mem_cons.mpr ⟨hax, fun y hy => (hx y hy).1 hax⟩⟩

/-- On a record block, reversing the tail exchanges `101` and `110` with that record
as first letter. The common restriction on *two* smaller letters is equality, not
nonexistence. -/
private theorem reverse_pairs {b : Bool} {a : ℕ} {s : List ℕ}
    (hs : ∀ x ∈ s, x ≤ a) (hp : s.Pairwise (Allowed b a)) :
    s.reverse.Pairwise (Allowed (!b) a) := by
  rw [List.pairwise_reverse]
  apply hp.imp_of_mem
  intro x y hx hy h
  have := hs x hx
  have := hs y hy
  cases b <;> simp [Allowed] at h ⊢ <;> omega

/-- The pair restrictions witnessed by the leading record already control all triples
inside its tail: there are at most two values there, in two consecutive runs. -/
private theorem block_triples {b : Bool} {a : ℕ} {s : List ℕ}
    (hs : ∀ x ∈ s, x ≤ a) (hp : s.Pairwise (Allowed b a)) :
    (a :: s).Triplewise (Allowed b) := by
  apply List.Triplewise.cons hp
  rw [List.triplewise_iff_getElem]
  intro i j k hij hjk hk
  have hj : j < s.length := hjk.trans hk
  have hi : i < s.length := hij.trans hj
  have := hs _ (List.getElem_mem hi)
  have := hs _ (List.getElem_mem hj)
  have := hs _ (List.getElem_mem hk)
  have pair := List.pairwise_iff_getElem.mp hp
  have h₁ := pair i j hi hj hij
  have h₂ := pair j k hj hk hjk
  have h₃ := pair i k hi hk (hij.trans hjk)
  cases b <;> simp [Allowed] at h₁ h₂ h₃ ⊢ <;> omega

/-- Different blocks have disjoint, increasing ranges, so a triple crossing their
boundary cannot be one of the five forbidden patterns. -/
private theorem join {b : Bool} {p q : List ℕ} (hp : p.Triplewise (Allowed b))
    (hq : q.Triplewise (Allowed b)) (hlt : ∀ x ∈ p, ∀ y ∈ q, x < y) :
    (p ++ q).Triplewise (Allowed b) := by
  refine List.triplewise_append.mpr ⟨hp, hq, ?_, ?_⟩
  · intro x hx
    apply List.pairwise_of_forall_mem_list
    intro y hy z hz
    have := hlt x hx y hy
    have := hlt x hx z hz
    cases b <;> simp [Allowed] <;> omega
  · intro z hz
    apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    have := hlt x hx z hz
    have := hlt y hy z hz
    cases b <;> simp [Allowed] <;> omega

/-- Fix the first letter, reverse the rest of its record block, and recurse. -/
private def flip : List ℕ → List ℕ
  | [] => []
  | a :: r => a :: ((r.takeWhile (· ≤ a)).reverse ++ flip (r.dropWhile (· ≤ a)))
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

private theorem flip_block {a : ℕ} {s w : List ℕ} (hs : ∀ x ∈ s, x ≤ a)
    (hw : ∀ y ∈ w, a < y) : flip (a :: (s ++ w)) = a :: (s.reverse ++ flip w) := by
  have he : w.takeWhile (· ≤ a) = [] ∧ w.dropWhile (· ≤ a) = w := by
    cases w with
    | nil => simp
    | cons y w => simp [(hw y (by simp)).not_ge]
  rw [flip, List.takeWhile_append_of_pos (fun x hx => decide_eq_true (hs x hx)),
    List.dropWhile_append_of_pos (fun x hx => decide_eq_true (hs x hx)), he.1, he.2,
    List.append_nil]

/-- Inversion bounds for a suffix whose first position has index `m`. -/
private def Bounded (m : ℕ) (l : List ℕ) : Prop :=
  ∀ i (hi : i < l.length), l[i] ≤ m + i

private theorem bounded_append {m : ℕ} {p q : List ℕ} :
    Bounded m (p ++ q) ↔ Bounded m p ∧ Bounded (m + p.length) q := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hb := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at hb
    · intro i hi
      have hb := h (p.length + i) (by simpa using hi)
      rw [List.getElem_append_right (by omega)] at hb
      simpa [Nat.add_assoc] using hb
  · rintro ⟨hp, hq⟩ i hi
    by_cases h : i < p.length
    · simpa [List.getElem_append_left h] using hp i h
    · rw [List.getElem_append_right (by omega)]
      have := hq (i - p.length) (by simp at hi; omega)
      omega

/-- The block reversal preserves lengths and multiplicities, interchanges avoidance,
preserves the positional bounds, and is its own inverse. -/
private theorem flip_spec {b : Bool} {m : ℕ} {l : List ℕ}
    (ht : l.Triplewise (Allowed b)) (hb : Bounded m l) :
    (flip l).Perm l ∧ (flip l).Triplewise (Allowed (!b)) ∧
      Bounded m (flip l) ∧ flip (flip l) = l := by
  cases l with
  | nil => simp [flip, hb]
  | cons a r =>
    obtain ⟨s, w, rfl, hs, hw⟩ := split_tail (List.triplewise_cons.mp ht).1
    let p := a :: s
    let q := a :: s.reverse
    have ht' : (p ++ w).Triplewise (Allowed b) := ht
    have hb' : Bounded m (p ++ w) := hb
    obtain ⟨perm, trip, bound, inv⟩ :=
      flip_spec (List.triplewise_append.mp ht').2.1 (bounded_append.mp hb').2
    have hs' : ∀ x ∈ s.reverse, x ≤ a := fun x hx => hs x (List.mem_reverse.mp hx)
    have hw' : ∀ y ∈ flip w, a < y := fun y hy => hw y (perm.mem_iff.mp hy)
    have hq : ∀ x ∈ q, x ≤ a := List.forall_mem_cons.mpr ⟨le_rfl, hs'⟩
    have hqp : q.Perm p := (List.reverse_perm s).cons a
    have hpairs := (List.pairwise_append.mp (List.triplewise_cons.mp ht).1).1
    rw [flip_block hs hw]
    change (q ++ flip w).Perm (p ++ w) ∧ (q ++ flip w).Triplewise (Allowed (!b)) ∧
      Bounded m (q ++ flip w) ∧ _
    refine ⟨hqp.append perm, join (block_triples hs' (reverse_pairs hs hpairs)) trip
      (fun x hx y hy => (hq x hx).trans_lt (hw' y hy)), bounded_append.mpr ⟨?_, ?_⟩, ?_⟩
    · have ha : a ≤ m := by simpa using hb 0 (by simp)
      intro i hi
      exact (hq _ (List.getElem_mem hi)).trans (by omega)
    · rwa [hqp.length_eq]
    · rw [flip_block hs' hw', List.reverse_reverse, inv]
termination_by l.length
decreasing_by subst_vars; simp

private theorem avoids_iff {n : ℕ} (b : Bool) (e : Fin n → ℕ) :
    (∀ p ∈ patterns b, ¬ InvSeqContainsPattern e p) ↔
      (List.ofFn e).Triplewise (Allowed b) := by
  rw [List.triplewise_iff_getElem]
  constructor
  · intro h i j k hij hjk hk
    have hk' : k < n := by simpa using hk
    simpa using (allowed_iff b (e ⟨i, by omega⟩) (e ⟨j, by omega⟩) (e ⟨k, hk'⟩)).mpr
      (fun p hp hs => h p hp ((invSeqContainsPattern_iff_exists_indices e p).mpr
        ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, hk'⟩, hij, hjk, hs⟩))
  · intro h p hp hc
    obtain ⟨i, j, k, hij, hjk, hs⟩ := (invSeqContainsPattern_iff_exists_indices e p).mp hc
    have ht : Allowed b (e i) (e j) (e k) := by
      simpa using h i.val j.val k.val hij hjk (by simp)
    exact (allowed_iff ..).mp ht p hp hs

private abbrev Words (b : Bool) (n : ℕ) :=
  {l : List ℕ // l.Triplewise (Allowed b) ∧ Bounded 0 l ∧ l.length = n}

private noncomputable def listEquiv (b : Bool) (n : ℕ) :
    {e : Fin n → ℕ // (∀ i, e i ≤ i) ∧ ∀ p ∈ patterns b, ¬ InvSeqContainsPattern e p} ≃
      Words b n := by
  have bound (e : Fin n → ℕ) : Bounded 0 (List.ofFn e) ↔ ∀ i, e i ≤ i := by
    simp [Bounded, Fin.forall_iff]
  refine Equiv.ofBijective (fun e => ⟨List.ofFn e.1, (avoids_iff b e.1).mp e.2.2,
    (bound e.1).mpr e.2.1, List.length_ofFn⟩) ⟨?_, ?_⟩
  · exact fun _ _ h => Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
  · rintro ⟨l, ht, hb, rfl⟩
    refine ⟨⟨l.get, (bound l.get).mp ?_, (avoids_iff b l.get).mpr ?_⟩,
      Subtype.ext (List.ofFn_get l)⟩
    · simpa using hb
    · simpa using ht

private def flipWord {b : Bool} {n : ℕ} (w : Words b n) : Words (!b) n :=
  let h := flip_spec w.2.1 w.2.2.1
  ⟨flip w.1, h.2.1, h.2.2.1, h.1.length_eq.trans w.2.2.2⟩

private def flipEquiv (n : ℕ) : Words false n ≃ Words true n where
  toFun := flipWord
  invFun := flipWord
  left_inv w := Subtype.ext (flip_spec w.2.1 w.2.2.1).2.2.2
  right_inv w := Subtype.ext (flip_spec w.2.1 w.2.2.1).2.2.2

end RecordBlock

open RecordBlock in
/-- **I-Wilf-equivalence of 101 and 110 alongside 010, 120, 201, 210.** Write a length-3 pattern
as the word of its values, so $101$ is the pattern $(1, 0, 1)$, and for a set $B$ of patterns let
$|I_n(B)|$ be the number of inversion sequences of length $n$ that avoid every pattern in $B$.
For every $n \ge 0$,
$$|I_n(\{010, 101, 120, 201, 210\})| = |I_n(\{010, 110, 120, 201, 210\})|.$$

The paper's Theorem 12 also claims this equality for $\{100, 101, 120, 201, 210\}$ and
$\{100, 110, 120, 201, 210\}$; that claim is false, since for $n = 5$ the two counts are $79$
and $81$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 12 (`integers-2024-A76-thm-12`). -/
public theorem invSeq_wilf_010_120_201_210_101_110 :
    invSeqAvoidCount ({![0, 1, 0], ![1, 0, 1], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 1, 0], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) := by
  funext n
  exact Nat.card_congr ((listEquiv false n).trans ((flipEquiv n).trans (listEquiv true n).symm))

end MetaMathlibExt
