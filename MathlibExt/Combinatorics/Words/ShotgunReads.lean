/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Defs
public import MathlibExt.Combinatorics.Words.UniversalSet
import Mathlib.Data.Fintype.Perm

/-!
# Reconstructing a collection of words from its reads

A collection of $M$ words of length $N$ over an alphabet `α` is a map `X : Fin M → Fin N → α`.
Its length-$L$ reads are the factors $x^m_i \cdots x^m_{i+L-1}$ of all its words at all starts
$i$ with $i + L \le N$, collected with multiplicity in the multiset `reads L X`. The collection is
identifiable when every collection with the same read multiset is a relabelling of it. Long
repeated factors decide identifiability. For $1 \le L \le N$, if the length-$(L-1)$ factor
occurrences are pairwise distinct, the reads determine the collection; if two different words
share a length-$L$ factor at the same start and differ both before and after it, exchanging their
tails gives a different collection with the same reads.

Positions are 0-based: a read starts at `i : Fin (N + 1 - L)` and covers positions
$i, \dots, i + L - 1$. The read of a word `w` at `i` is the factor
`MetaMathlibExt.Words.factorAt w L i _` of `MathlibExt/Combinatorics/Words/UniversalSet.lean`.

## Main definitions

* `reads L X`: the multiset of all length-$L$ reads of the collection `X`.
* `IsIdentifiable L X`: every collection with the same read multiset is `X ∘ σ` for a permutation
  `σ`.
* `HasDistinctFactors ℓ X`: no two different occurrences in `X` carry the same length-$\ell$
  factor.

## Main results

* `isIdentifiable_of_hasDistinctFactors`: for $1 \le L \le N$, distinct length-$(L-1)$ factors
  make the collection identifiable from its length-$L$ reads.
* `not_isIdentifiable_of_swap`: a common length-$L$ factor at the same start of two different
  words, with different prefixes and different suffixes, makes the collection non-identifiable.

## References

* Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
  arXiv:2201.05029 (2022), Section 2.1 and Lemmas 3.1 and 3.4.
-/

namespace MetaMathlibExt.ShotgunReads

open MetaMathlibExt.Words (factorAt)

variable {α : Type*} {M N : ℕ}

@[expose] public section

/-- **Read multiset of a collection of words.** For a collection `X : Fin M → Fin N → α` and a
read length $L$, `reads L X` is the multiset of the reads of `X`, one element per pair
`(m, i) : Fin M × Fin (N + 1 - L)`. The read of `(m, i)` is the length-$L$ factor
`MetaMathlibExt.Words.factorAt (X m) L i _` of the word `X m` that starts at position `i`, the
map `t ↦ X m (i + t)` on `Fin L`. Positions are 0-based, and the starts are the $N + 1 - L$
positions $i$ with $i + L \le N$; when $L > N$ there is none. So
$\mathcal R(X) = \{x^m_i \cdots x^m_{i+L-1}\}$ counted with multiplicity.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Section 2.1, equation (2.1) (the reads $x^m_n \cdots x^m_{n+L-1}$,
$1 \le n \le N - L + 1$). -/
def reads (L : ℕ) (X : Fin M → Fin N → α) : Multiset (Fin L → α) :=
  (Finset.univ : Finset (Fin M × Fin (N + 1 - L))).val.map fun p =>
    factorAt (X p.1) L p.2.val (by omega)

/-- **Identifiable collection of words.** A collection `X : Fin M → Fin N → α` is identifiable
from its length-$L$ reads if every collection `Y : Fin M → Fin N → α` with
`reads L Y = reads L X` is a relabelling of `X`, that is `Y = X ∘ σ` for some permutation `σ` of
`Fin M`.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Section 2.1 ($X$ is identifiable if $\mathcal R(X) = \mathcal R(X')$
implies $X' \in [X]$). -/
def IsIdentifiable (L : ℕ) (X : Fin M → Fin N → α) : Prop :=
  ∀ Y : Fin M → Fin N → α, reads L Y = reads L X → ∃ σ : Equiv.Perm (Fin M), Y = X ∘ σ

/-- **Distinct factors of a collection of words.** The length-$\ell$ factors of a collection
`X : Fin M → Fin N → α` are distinct if the map sending `(m, i)` to the factor
`MetaMathlibExt.Words.factorAt (X m) ℓ i _` on `Fin M × Fin (N + 1 - ℓ)` is injective: two
different occurrences, a word and a start, never carry the same factor, so `X` has no repeat of
length $\ell$.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Section 3 (repeats $(m, i), (m', i')$ of length $\ell$ and "all
$\ell$-segments are distinct"). -/
def HasDistinctFactors (ℓ : ℕ) (X : Fin M → Fin N → α) : Prop :=
  Function.Injective fun p : Fin M × Fin (N + 1 - ℓ) => factorAt (X p.1) ℓ p.2.val (by omega)

end

/-- Two consecutive reads of `Y k` that are reads of `X` come from consecutive starts of one word
of `X`, when the length-`ℓ` factors of `X` are distinct. -/
private lemma consecutive_source {ℓ : ℕ} {X Y : Fin M → Fin N → α}
    (hX : HasDistinctFactors ℓ X) {k m m' : Fin M} {i i' j j' : Fin (N + 1 - (ℓ + 1))}
    (hi : i'.val = i.val + 1)
    (h : factorAt (X m) (ℓ + 1) j.val (by omega) = factorAt (Y k) (ℓ + 1) i.val (by omega))
    (h' : factorAt (X m') (ℓ + 1) j'.val (by omega) = factorAt (Y k) (ℓ + 1) i'.val (by omega)) :
    m' = m ∧ j'.val = j.val + 1 := by
  have hj := j.isLt
  have hj' := j'.isLt
  have key : (fun p : Fin M × Fin (N + 1 - ℓ) => factorAt (X p.1) ℓ p.2.val (by omega))
        (m', ⟨j'.val, by omega⟩) =
      (fun p : Fin M × Fin (N + 1 - ℓ) => factorAt (X p.1) ℓ p.2.val (by omega))
        (m, ⟨j.val + 1, by omega⟩) := by
    funext t
    have e1 := congrFun h' (Fin.castSucc t)
    have e2 := congrFun h (Fin.succ t)
    simp only [factorAt, Fin.val_castSucc, Fin.val_succ] at e1 e2 ⊢
    rw [e1]
    have e3 : (⟨i'.val + t.val, by have := i'.isLt; omega⟩ : Fin N) =
        ⟨i.val + (t.val + 1), by have := i.isLt; omega⟩ := Fin.ext (by simp only; omega)
    rw [e3, ← e2]
    exact congrArg (X m) (Fin.ext (by simp only; omega))
  have := hX key
  simp only [Prod.mk.injEq, Fin.mk.injEq] at this
  exact this

/-- Every word of a collection with the same reads as `X` is a word of `X`, when
`1 ≤ ℓ + 1 ≤ N` and the length-`ℓ` factors of `X` are distinct. -/
private lemma exists_eq_word {ℓ : ℕ} {X Y : Fin M → Fin N → α} (hLN : ℓ + 1 ≤ N)
    (hX : HasDistinctFactors ℓ X) (h : reads (ℓ + 1) Y = reads (ℓ + 1) X) (k : Fin M) :
    ∃ m, Y k = X m := by
  have hmem : ∀ i : Fin (N + 1 - (ℓ + 1)), ∃ q : Fin M × Fin (N + 1 - (ℓ + 1)),
      factorAt (X q.1) (ℓ + 1) q.2.val (by omega) = factorAt (Y k) (ℓ + 1) i.val (by omega) := by
    intro i
    have hi : factorAt (Y k) (ℓ + 1) i.val (by omega) ∈ reads (ℓ + 1) Y :=
      Multiset.mem_map.2 ⟨(k, i), Finset.mem_univ _, rfl⟩
    rw [h] at hi
    obtain ⟨q, -, hq⟩ := Multiset.mem_map.1 hi
    exact ⟨q, hq⟩
  obtain ⟨⟨m, j₀⟩, hq₀⟩ := hmem ⟨0, by omega⟩
  have chain : ∀ i : ℕ, ∀ hi : i < N + 1 - (ℓ + 1), ∃ hj : j₀.val + i < N + 1 - (ℓ + 1),
      factorAt (X m) (ℓ + 1) (j₀.val + i) (by omega) = factorAt (Y k) (ℓ + 1) i (by omega) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨by simpa using j₀.isLt, by simpa using hq₀⟩
    | succ i ih =>
      intro hi
      obtain ⟨hj, hij⟩ := ih (by omega)
      obtain ⟨⟨m', j'⟩, hq⟩ := hmem ⟨i + 1, hi⟩
      obtain ⟨rfl, hj'⟩ := consecutive_source (j := ⟨j₀.val + i, hj⟩) (i := ⟨i, by omega⟩)
        (i' := ⟨i + 1, hi⟩) hX rfl hij hq
      have hlt := j'.isLt
      refine ⟨by simp only at hj'; omega, ?_⟩
      rw [← hq]
      congr 1
      simp only at hj' ⊢
      omega
  have hj₀ : j₀.val = 0 := by
    obtain ⟨hj, -⟩ := chain (N - (ℓ + 1)) (by omega)
    omega
  refine ⟨m, funext fun p => ?_⟩
  have hp := p.isLt
  obtain ⟨hj, he⟩ := chain (min p.val (N - (ℓ + 1))) (by omega)
  have e := congrFun he ⟨p.val - min p.val (N - (ℓ + 1)), by omega⟩
  simp only [factorAt] at e
  have e1 : (⟨min p.val (N - (ℓ + 1)) + (p.val - min p.val (N - (ℓ + 1))), by omega⟩ : Fin N) =
      p := Fin.ext (by simp only; omega)
  have e2 : (⟨j₀.val + min p.val (N - (ℓ + 1)) + (p.val - min p.val (N - (ℓ + 1))),
      by omega⟩ : Fin N) = p := Fin.ext (by simp only; omega)
  rw [e1, e2] at e
  exact e.symm

public section

/-- **Distinct factors determine a collection from its reads.** Let `X : Fin M → Fin N → α` be a
collection of $M$ words of length $N$ and let $L$ be a read length with $1 \le L \le N$. If the
length-$(L-1)$ factors of `X` are distinct (no two different occurrences carry the same factor),
then `X` is identifiable from its length-$L$ reads: every collection with the same read multiset
is `X ∘ σ` for a permutation `σ`.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Lemma 3.1. -/
theorem isIdentifiable_of_hasDistinctFactors {L : ℕ} {X : Fin M → Fin N → α} (hL : 1 ≤ L)
    (hLN : L ≤ N) (hX : HasDistinctFactors (L - 1) X) : IsIdentifiable L X := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, L = ℓ + 1 := ⟨L - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hX
  intro Y h
  choose f hf using exists_eq_word hLN hX h
  -- the reads of `X` are pairwise distinct, hence so are the reads of `Y`
  have hinjX : Function.Injective fun p : Fin M × Fin (N + 1 - (ℓ + 1)) =>
      factorAt (X p.1) (ℓ + 1) p.2.val (by omega) := by
    rintro ⟨a, i⟩ ⟨b, i'⟩ hab
    have hi := i.isLt
    have hi' := i'.isLt
    have key : (fun p : Fin M × Fin (N + 1 - ℓ) => factorAt (X p.1) ℓ p.2.val (by omega))
          (a, ⟨i.val, by omega⟩) =
        (fun p : Fin M × Fin (N + 1 - ℓ) => factorAt (X p.1) ℓ p.2.val (by omega))
          (b, ⟨i'.val, by omega⟩) := by
      funext t
      have e := congrFun hab (Fin.castSucc t)
      simpa only [factorAt, Fin.val_castSucc] using e
    have := hX key
    simp only [Prod.mk.injEq, Fin.mk.injEq] at this
    obtain ⟨rfl, hii⟩ := this
    exact Prod.ext rfl (Fin.ext hii)
  have hnodup : (reads (ℓ + 1) Y).Nodup := by
    rw [h]
    exact Multiset.Nodup.map hinjX Finset.univ.nodup
  have hinjY := (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1 hnodup
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hk
    have e : factorAt (Y k₁) (ℓ + 1) 0 (by omega) = factorAt (Y k₂) (ℓ + 1) 0 (by omega) := by
      rw [hf k₁, hf k₂, hk]
    have := hinjY (k₁, ⟨0, by omega⟩) (Finset.mem_univ _) (k₂, ⟨0, by omega⟩)
      (Finset.mem_univ _) e
    exact (Prod.mk.inj this).1
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj), ?_⟩
  funext k
  exact hf k

/-- **Exchanging tails around a shared factor breaks identifiability.** Let
`X : Fin M → Fin N → α` be a collection of words, let $m \ne m'$ be two of its words, let $L$ be a
read length and let $j$ be a start. Suppose that `X m` and `X m'` agree at every position $t$ with
$j \le t < j + L$ (so $X^m = a w b$ and $X^{m'} = c w d$ with $|a| = |c| = j$ and $|w| = L$), that
they differ at some position $t < j$ ($a \ne c$), and that they differ at some position
$t \ge j + L$ ($b \ne d$). Then `X` is not identifiable from its length-$L$ reads.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Lemma 3.4 and Figure 2. -/
theorem not_isIdentifiable_of_swap {L : ℕ} {X : Fin M → Fin N → α} {m m' : Fin M}
    (hmm : m ≠ m') (j : ℕ) (hw : ∀ t : Fin N, j ≤ t.val → t.val < j + L → X m t = X m' t)
    (ha : ∃ t : Fin N, t.val < j ∧ X m t ≠ X m' t)
    (hb : ∃ t : Fin N, j + L ≤ t.val ∧ X m t ≠ X m' t) : ¬ IsIdentifiable L X := by
  classical
  obtain ⟨ta, hta, hXa⟩ := ha
  obtain ⟨tb, htb, hXb⟩ := hb
  -- the collection with the tails after position `j + L` exchanged
  set Y : Fin M → Fin N → α := fun k t =>
    if j + L ≤ t.val then X (Equiv.swap m m' k) t else X k t with hY
  have hwk : ∀ k (t : Fin N), j ≤ t.val → t.val < j + L → X (Equiv.swap m m' k) t = X k t := by
    intro k t h1 h2
    by_cases hk : k = m
    · subst hk
      rw [Equiv.swap_apply_left]
      exact (hw t h1 h2).symm
    · by_cases hk' : k = m'
      · subst hk'
        rw [Equiv.swap_apply_right]
        exact hw t h1 h2
      · rw [Equiv.swap_apply_of_ne_of_ne hk hk']
  -- the reads of `Y` are those of `X`, through an involution of the occurrences
  let φ : Fin M × Fin (N + 1 - L) → Fin M × Fin (N + 1 - L) := fun p =>
    if j < p.2.val then (Equiv.swap m m' p.1, p.2) else p
  have hφ : Function.Involutive φ := by
    rintro ⟨k, i⟩
    by_cases hi : j < i.val
    · simp [φ, hi]
    · simp [φ, hi]
  have hread : ∀ p, factorAt (Y p.1) L p.2.val (by omega) =
      factorAt (X (φ p).1) L (φ p).2.val (by omega) := by
    rintro ⟨k, i⟩
    have hi := i.isLt
    funext t
    have ht := t.isLt
    by_cases hji : j < i.val
    · have hφp : φ (k, i) = (Equiv.swap m m' k, i) := by simp [φ, hji]
      simp only [hφp, factorAt, hY]
      split_ifs with h
      · rfl
      · exact (hwk k ⟨i.val + t.val, by omega⟩ (show j ≤ i.val + t.val by omega)
          (show i.val + t.val < j + L by omega)).symm
    · have hφp : φ (k, i) = (k, i) := by simp [φ, hji]
      simp only [hφp, factorAt, hY]
      split_ifs with h
      · exfalso
        omega
      · rfl
  have hreads : reads L Y = reads L X := by
    have e : (fun p : Fin M × Fin (N + 1 - L) => factorAt (Y p.1) L p.2.val (by omega)) =
        (fun p => factorAt (X p.1) L p.2.val (by omega)) ∘ (Function.Involutive.toPerm φ hφ) := by
      funext p
      exact hread p
    simp only [reads]
    rw [e, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  intro hI
  obtain ⟨σ, hσ⟩ := hI Y hreads
  -- count the words equal to `Y m` in `Y` and in `X`
  have hYm : Y m ≠ X m := by
    intro e
    have := congrFun e tb
    simp only [hY, htb, ↓reduceIte, Equiv.swap_apply_left] at this
    exact hXb this.symm
  have hYm' : Y m ≠ X m' := by
    intro e
    have := congrFun e ta
    have hlt : ¬ j + L ≤ ta.val := by omega
    simp only [hY, hlt, ↓reduceIte] at this
    exact hXa this
  have hcount : (Finset.univ.filter fun k => X k = Y m).card =
      (Finset.univ.filter fun k => Y k = Y m).card := by
    rw [hσ]
    exact (Finset.card_equiv σ (by intro k; simp)).symm
  have hsub : (Finset.univ.filter fun k => X k = Y m) ⊂
      (Finset.univ.filter fun k => Y k = Y m) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨m, by simp, by simpa using fun e => hYm e.symm⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hkm : k ≠ m := by rintro rfl; exact hYm hk.symm
      have hkm' : k ≠ m' := by rintro rfl; exact hYm' hk.symm
      rw [← hk]
      funext t
      simp only [hY, Equiv.swap_apply_of_ne_of_ne hkm hkm', ite_self]
  exact absurd hcount (Finset.card_lt_card hsub).ne

end

end MetaMathlibExt.ShotgunReads
