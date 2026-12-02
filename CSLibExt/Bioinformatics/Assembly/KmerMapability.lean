/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.Basic
public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import MathlibExt.InformationTheory.HammingBall

/-!
# Mapability and unambiguous read extension

A position records both its sequence index and its zero-based offset. Counting positions, not
just distinct words, retains overlapping matches and distinguishes copies on different strings.
The empty word matches at every boundary, including the end of a string. Words are compared in
the supplied orientation; there is no reverse-complement identification.

Du et al., [*Integrating sequencing technologies in personal genomics: optimal low cost
reconstruction of structural variants*](https://doi.org/10.1371/journal.pcbi.1000432),
Materials and Methods, “The mapability data,” Definitions 1–2 and Lemmas 1–2;
“Simulation of same/similar/misleading-reads in de novo reconstruction.”

For Lemma 1, containment at an unspecified offset characterizes equality when the shorter word
has a unique offset in the longer word. Without uniqueness, the exact condition is containment
at one *fixed* offset. For a prefix this offset is zero.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.KmerMapability

open Cslib.Algorithms.Lean.StringMatching

variable {α ι : Type*}

/-- Over an alphabet with decidable equality, the exact positions of `s` in one string `g`
are all offsets `p ≤ g.length` where `MatchAt s g p` holds, including overlapping matches. -/
def exactPositions [DecidableEq α] (s g : List α) : Finset ℕ :=
  letI (p : ℕ) : Decidable (MatchAt s g p) :=
    inferInstanceAs (Decidable (p ≤ g.length ∧ s <+: g.drop p))
  (Finset.range (g.length + 1)).filter (MatchAt s g)

/-- For any two lists over an alphabet with decidable equality, `p` is an exact position of `s`
in `g` if and only if `s` matches `g` at `p` in the shared string-matching semantics. -/
@[simp] theorem mem_exactPositions [DecidableEq α] {s g : List α} {p : ℕ} :
    p ∈ exactPositions s g ↔ MatchAt s g p := by
  simp only [exactPositions, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

/-- For a finite index type with decidable equality and position sets `P j`, the indexed
positions are the pairs `(j,p)` with `p ∈ P j`. Equal offsets on different strings stay distinct. -/
def indexedPositions [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) : Finset (ι × ℕ) :=
  Finset.univ.biUnion fun j => (P j).image (j, ·)

private theorem mem_indexedPositions [Fintype ι] [DecidableEq ι] {P : ι → Finset ℕ}
    {j : ι} {p : ℕ} : (j, p) ∈ indexedPositions P ↔ p ∈ P j := by
  simp [indexedPositions]

variable [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- For a finite indexed genome `G` with decidable index and letter equality, the exact
occurrences of `s` are all pairs `(j,p)` at which `s` matches string `G j`. -/
def exactOccurrences (s : List α) (G : ι → List α) : Finset (ι × ℕ) :=
  indexedPositions fun j => exactPositions s (G j)

/-- In any finite indexed genome with decidable index and letter equality, `(j,p)` belongs to
the exact occurrences of `s` if and only if `MatchAt s (G j) p`. -/
@[simp] theorem mem_exactOccurrences {s : List α} {G : ι → List α} {j : ι} {p : ℕ} :
    (j, p) ∈ exactOccurrences s G ↔ MatchAt s (G j) p := by
  rw [exactOccurrences, mem_indexedPositions, mem_exactPositions]

/-- For a finite indexed genome with decidable index and letter equality, exact mapability is
the number of matching pairs `(j,p)`, counted once each (Definition 1 at zero mismatches). -/
def exactMapability (s : List α) (G : ι → List α) : ℕ := (exactOccurrences s G).card

/-- For lists `s,t` over an alphabet with decidable equality and a natural tolerance `m`, this
test is true exactly when `t` has the length of `s` and their Hamming distance is at most `m`.
A truncated window fails the length check even for a large tolerance. -/
def withinMismatches (s t : List α) (m : ℕ) : Bool :=
  if h : t.length = s.length then
    decide (hammingDist s.get (fun i : Fin s.length => t[i.val]'(h.symm ▸ i.isLt)) ≤ m)
  else false

private theorem within_ofFn (s : List α) (f : Fin s.length → α) (m : ℕ) :
    withinMismatches s (List.ofFn f) m = true ↔ hammingDist s.get f ≤ m := by
  simp [withinMismatches, List.getElem_ofFn]

private theorem within_iff {s t : List α} {m : ℕ} :
    withinMismatches s t m = true ↔
      ∃ f : Fin s.length → α, hammingDist s.get f ≤ m ∧ List.ofFn f = t := by
  constructor
  · intro h
    unfold withinMismatches at h
    split at h
    · rename_i hl
      refine ⟨_, of_decide_eq_true h, List.ext_getElem (by simp [hl]) ?_⟩
      intro i hi ht
      simp [List.getElem_ofFn]
    · contradiction
  · rintro ⟨f, hf, rfl⟩
    exact (within_ofFn s f m).2 hf

/-- For a finite alphabet with decidable equality, the radius-`m` Hamming ball about `s` is
the finite set of lists representing words of length `s.length` at Hamming distance at most `m`.
This is the list representation of `Hamming.ball`, the set in Definition 1. -/
def hammingBall [Fintype α] (s : List α) (m : ℕ) : Finset (List α) :=
  (Hamming.ball s.get m).image List.ofFn

/-- For a finite alphabet with decidable equality, `t` belongs to the Hamming ball about `s` of
radius `m` if and only if it passes the same-length, at-most-`m` mismatch test. -/
@[simp] theorem mem_hammingBall [Fintype α] {s t : List α} {m : ℕ} :
    t ∈ hammingBall s m ↔ withinMismatches s t m = true := by
  simp only [hammingBall, Finset.mem_image, Hamming.mem_ball, within_iff]

/-- For a finite indexed genome with decidable index and letter equality, the `m`-tolerant
occurrences of `s` are exactly the pairs `(j,p)`, `p ≤ (G j).length`, whose window of length
`s.length` is full and differs from `s` in at most `m` letters. -/
def mismatchOccurrences (s : List α) (G : ι → List α) (m : ℕ) : Finset (ι × ℕ) :=
  indexedPositions fun j => (Finset.range ((G j).length + 1)).filter fun p =>
    withinMismatches s (((G j).drop p).take s.length) m

/-- For a finite indexed genome with decidable index and letter equality, `(j,p)` is a tolerant
occurrence iff `p ≤ (G j).length` and its window passes the full-length `m`-mismatch test. -/
theorem mem_mismatchOccurrences {s : List α} {G : ι → List α} {m : ℕ} {j : ι} {p : ℕ} :
    (j, p) ∈ mismatchOccurrences s G m ↔
      p ≤ (G j).length ∧ withinMismatches s (((G j).drop p).take s.length) m = true := by
  simp [mismatchOccurrences, mem_indexedPositions]

/-- For any finite indexed genome with decidable index and letter equality, `mapability s G m`
counts the full-length genomic windows within `m` mismatches of `s`, with position multiplicity. -/
def mapability (s : List α) (G : ι → List α) (m : ℕ) : ℕ := (mismatchOccurrences s G m).card

private theorem within_zero {s t : List α} : withinMismatches s t 0 = true ↔ s = t := by
  rw [within_iff]
  simp only [Nat.le_zero, hammingDist_eq_zero]
  constructor
  · rintro ⟨_, rfl, h⟩
    simpa using h
  · rintro rfl
    exact ⟨_, rfl, List.ofFn_get _⟩

/-- At tolerance zero, for every query `s` and finite indexed genome `G` with decidable letter
and index equality, the mismatch-tolerant count equals the exact positional count. -/
@[simp] theorem mapability_zero (s : List α) (G : ι → List α) :
    mapability s G 0 = exactMapability s G := by
  apply congrArg Finset.card
  ext ⟨j, p⟩
  simp only [mem_mismatchOccurrences, within_zero, mem_exactOccurrences, matchAt_iff,
    List.prefix_iff_eq_take]

/-- Over a finite alphabet with decidable equality, for every word `s`, finite indexed genome `G`
with decidable index equality, and tolerance `m`, the tolerant count equals the sum of the exact
counts of all words in the radius-`m` Hamming ball about `s` (Definition 1). -/
theorem mapability_eq_sum_exactMapability [Fintype α] (s : List α) (G : ι → List α) (m : ℕ) :
    mapability s G m = ∑ t ∈ hammingBall s m, exactMapability t G := by
  let window (x : ι × ℕ) := ((G x.1).drop x.2).take s.length
  have maps : Set.MapsTo window ↑(mismatchOccurrences s G m) ↑(hammingBall s m) := by
    rintro ⟨j, p⟩ hx
    exact mem_hammingBall.mpr (mem_mismatchOccurrences.mp hx).2
  refine (Finset.card_eq_sum_card_fiberwise maps).trans (Finset.sum_congr rfl ?_)
  intro t ht
  have htol := mem_hammingBall.mp ht
  obtain ⟨f, _, hf⟩ := within_iff.mp htol
  have hlen : t.length = s.length := by rw [← hf, List.length_ofFn]
  apply congrArg Finset.card
  ext ⟨j, p⟩
  simp only [Finset.mem_filter, mem_mismatchOccurrences, mem_exactOccurrences, matchAt_iff,
    List.prefix_iff_eq_take, hlen, window]
  constructor
  · exact fun ⟨⟨hp, _⟩, he⟩ => ⟨hp, he.symm⟩
  · rintro ⟨hp, he⟩
    exact ⟨⟨hp, he ▸ htol⟩, he.symm⟩

/-- For every finite indexed genome with decidable index and letter equality, query `s` and
natural tolerances `m' ≤ m`, the count at `m'` is at most the count at `m` (Lemma 2, including
equality of tolerances). -/
theorem mapability_mono {m' m : ℕ} (hm : m' ≤ m) (s : List α) (G : ι → List α) :
    mapability s G m' ≤ mapability s G m := by
  apply Finset.card_le_card
  rintro ⟨j, p⟩ hx
  obtain ⟨hp, ht⟩ := mem_mismatchOccurrences.mp hx
  obtain ⟨f, hf, he⟩ := within_iff.mp ht
  exact mem_mismatchOccurrences.mpr ⟨hp, within_iff.mpr ⟨f, hf.trans hm, he⟩⟩

/-- For a finite indexed genome with decidable index and letter equality, the `k`-mapability map
of `s` at tolerance `m` lists the counts of its full `k`-letter windows in start order (Definition
2 for `1 ≤ k ≤ s.length`). It is empty for `k > s.length`; `k = 0` lists all boundary windows. -/
def mapabilityMap (s : List α) (G : ι → List α) (k m : ℕ) : List ℕ :=
  (DeBruijn.kmers k s).map fun t => mapability t G m

/-- For any finite indexed genome with decidable index and letter equality and any natural
`k,m`, the map has `s.length + 1 - k` entries (natural subtraction). -/
@[simp] theorem length_mapabilityMap (s : List α) (G : ι → List α) (k m : ℕ) :
    (mapabilityMap s G k m).length = s.length + 1 - k := by
  simp [mapabilityMap, DeBruijn.kmers]

/-- For any finite indexed genome with decidable index and letter equality, if `i < |s| + 1 - k`,
entry `i` of the `k`-map at tolerance `m` equals the mapability of `(s.drop i).take k` at `m`. -/
theorem getElem_mapabilityMap (s : List α) (G : ι → List α) (k m i : ℕ)
    (hi : i < s.length + 1 - k) :
    (mapabilityMap s G k m)[i]'(by simpa using hi) = mapability ((s.drop i).take k) G m := by
  simp [mapabilityMap, DeBruijn.kmers]

omit [DecidableEq α] in
private theorem compose_match {t s g : List α} {a q : ℕ} (ht : MatchAt t s a)
    (hs : MatchAt s g q) : MatchAt t g (q + a) := by
  have hlen := hs.2.length_le
  rw [List.length_drop] at hlen
  exact ⟨by have := ht.1; have := hs.1; omega,
    by simpa only [List.drop_drop] using ht.2.trans (hs.2.drop a)⟩

private def shift (ι : Type*) (a : ℕ) : (ι × ℕ) ↪ (ι × ℕ) where
  toFun x := (x.1, x.2 + a)
  inj' := by
    rintro ⟨j, p⟩ ⟨l, q⟩ h
    change (j, p + a) = (l, q + a) at h
    simpa using h

private theorem mem_shift {s : List α} {G : ι → List α} {a p : ℕ} {j : ι} :
    (j, p) ∈ (exactOccurrences s G).map (shift ι a) ↔
      ∃ q, MatchAt s (G j) q ∧ q + a = p := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨i, q⟩, hm, h⟩
    change (i, q + a) = (j, p) at h
    obtain ⟨rfl, hp⟩ := Prod.mk.inj h
    exact ⟨q, mem_exactOccurrences.mp hm, hp⟩
  · rintro ⟨q, hm, rfl⟩
    exact ⟨(j, q), mem_exactOccurrences.mpr hm, rfl⟩

private theorem shift_subset {s t : List α} {a : ℕ} (ha : MatchAt t s a) (G : ι → List α) :
    (exactOccurrences s G).map (shift ι a) ⊆ exactOccurrences t G := by
  rintro ⟨j, p⟩ hp
  obtain ⟨q, hs, rfl⟩ := mem_shift.mp hp
  exact mem_exactOccurrences.mpr (compose_match ha hs)

/-- If `t` matches `s` at some offset, then in every finite indexed genome with decidable index
and letter equality `s` has at most as many exact occurrences as `t` (Lemma 1). This holds for
nonempty `t` and also for the empty word under the boundary convention. -/
theorem exactMapability_le_of_substring {s t : List α} (h : ∃ a, MatchAt t s a)
    (G : ι → List α) : exactMapability s G ≤ exactMapability t G := by
  obtain ⟨a, ha⟩ := h
  simpa only [exactMapability, Finset.card_map] using Finset.card_le_card (shift_subset ha G)

/-- If `t` matches `s` at the fixed offset `a`, then in any finite indexed genome with decidable
index and letter equality the exact counts agree iff each match of `t` at `(j,p)` is the match
at offset `a` of some copy of `s` starting at `(j,q)`, i.e. `q + a = p`. No uniqueness or
nonemptiness assumption is needed for this fixed-offset characterization. -/
theorem exactMapability_eq_iff_fixedOffset {s t : List α} {a : ℕ} (ha : MatchAt t s a)
    (G : ι → List α) : exactMapability s G = exactMapability t G ↔
      ∀ j p, MatchAt t (G j) p → ∃ q, MatchAt s (G j) q ∧ q + a = p := by
  have hsub := shift_subset ha G
  constructor
  · intro he j p hp
    have hsets := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_map]; exact he.ge)
    exact mem_shift.mp (hsets ▸ mem_exactOccurrences.mpr hp)
  · intro hall
    have hsets := hsub.antisymm (by
      rintro ⟨j, p⟩ hp
      exact mem_shift.mpr (hall j p (mem_exactOccurrences.mp hp)))
    simpa only [exactMapability, Finset.card_map] using congrArg Finset.card hsets

omit [DecidableEq α] in
private theorem match_inside {s t g : List α} {p q : ℕ} (hs : MatchAt s g q)
    (ht : MatchAt t g p) (hstart : q ≤ p) (hend : p + t.length ≤ q + s.length) :
    MatchAt t s (p - q) := by
  have hadd : q + (p - q) = p := by omega
  have hdrop : s.drop (p - q) <+: g.drop p := by
    simpa only [List.drop_drop, hadd] using hs.2.drop (p - q)
  exact ⟨by omega, List.prefix_of_prefix_length_le ht.2 hdrop (by rw [List.length_drop]; omega)⟩

/-- If `t` matches `s` at exactly one offset, then in every finite indexed genome with decidable
index and letter equality their exact counts agree iff every matching interval for `t` lies
inside a matching interval for `s` on the same string (Lemma 1 with the uniqueness condition).
Containment means both endpoints are included in the indicated order, not merely that the two
intervals overlap. The statement includes nonempty `t` and also applies to empty intervals. -/
theorem exactMapability_eq_iff_contained {s t : List α} (h : ∃! a, MatchAt t s a)
    (G : ι → List α) : exactMapability s G = exactMapability t G ↔
      ∀ j p, MatchAt t (G j) p →
        ∃ q, MatchAt s (G j) q ∧ q ≤ p ∧ p + t.length ≤ q + s.length := by
  obtain ⟨a, ha, hu⟩ := h
  rw [exactMapability_eq_iff_fixedOffset ha G]
  constructor
  · intro hall j p hp
    obtain ⟨q, hq, rfl⟩ := hall j p hp
    have hl := ha.2.length_le
    rw [List.length_drop] at hl
    have := ha.1
    exact ⟨q, hq, by omega, by omega⟩
  · intro hall j p hp
    obtain ⟨q, hq, hstart, hend⟩ := hall j p hp
    have he := hu (p - q) (match_inside hq hp hstart hend)
    exact ⟨q, hq, by omega⟩

/-- If `s` is a prefix of `r`, in every finite indexed genome with decidable index and letter
equality their exact counts agree iff every match of `s` extends to a match of `r` at the same
position on the same string. This applies to nonempty prefixes without requiring that the prefix
occur only once in the read; it also holds for the empty prefix under the boundary convention. -/
theorem unambiguous_extension_iff {s r : List α} (h : s <+: r) (G : ι → List α) :
    exactMapability s G = exactMapability r G ↔ ∀ j p, MatchAt s (G j) p → MatchAt r (G j) p := by
  have hz : MatchAt s r 0 := ⟨Nat.zero_le _, by simpa using h⟩
  rw [eq_comm (a := exactMapability s G)]
  simpa using exactMapability_eq_iff_fixedOffset hz G

/-- If `s` is a prefix of `r`, then in every finite indexed genome with decidable index and letter
equality, the exact count of `s` minus that of `r` equals the number of matching positions of
`s` that are not matching positions of `r`. This needs neither nonemptiness nor uniqueness. -/
theorem extension_surplus {s r : List α} (h : s <+: r) (G : ι → List α) :
    exactMapability s G - exactMapability r G =
      ((exactOccurrences s G).filter fun x => x ∉ exactOccurrences r G).card := by
  rw [← Finset.sdiff_eq_filter]
  apply (Finset.card_sdiff_of_subset _).symm
  rintro ⟨j, p⟩ hp
  have hr := mem_exactOccurrences.mp hp
  exact mem_exactOccurrences.mpr ⟨hr.1, h.trans hr.2⟩

end Cslib.Bioinformatics.Assembly.KmerMapability
