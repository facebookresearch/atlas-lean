/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.List.DropRight
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Nat.Find

/-!
# Transitive suffix–prefix matches and left contexts

Reads are lists over a type `α` (for DNA, the alphabet `{A, C, G, T}`), and a read set is a set
`R : Set (List α)`. A suffix–prefix match (SPM) `⟨r, t, ℓ⟩` of `R` consists of reads `r, t ∈ R` and
a length `1 ≤ ℓ < min |r| |t|` such that the length-`ℓ` suffix of `r` equals the length-`ℓ` prefix
of `t` (`IsSPM`, with Mathlib's `List.rtake` for the suffix). The SPM `⟨r, t, ℓ''⟩` is transitive
if there are SPMs `⟨r, s, ℓ⟩` and `⟨s, t, ℓ'⟩` with `ℓ + ℓ' = |s| + ℓ''` (`IsTransitiveSPM`), and
irreducible otherwise (`IsIrreducibleSPM`). The left context `LC(s, ℓ') = s[1 … |s| - ℓ']` of a
read `s`, for `1 ≤ ℓ' < |s|`, is Mathlib's `s.rdrop ℓ'`, and `<:+` is `List.IsSuffix`.

Gonnella and Kurtz use these notions in the Readjoiner assembler to discard transitive SPMs while
the SPMs ending at each read are enumerated from the longest to the shortest: such an SPM is
transitive exactly when it is derived from one earlier irreducible SPM, which a suffix test on the
stored left contexts decides.

## Main results

* `exists_isIrreducibleSPM_of_isTransitiveSPM`: a transitive SPM `⟨r, t, ℓ''⟩` has an irreducible
  SPM `⟨s, t, ℓ'⟩` with `ℓ'' < ℓ'` and `LC(s, ℓ') <:+ LC(r, ℓ'')`, for any read set.
* `isTransitiveSPM_of_rdrop_suffix`: conversely, if no read is a proper prefix of another, an SPM
  `⟨s, t, ℓ'⟩` with `ℓ'' < ℓ'` and `LC(s, ℓ') <:+ LC(r, ℓ'')` makes the SPM `⟨r, t, ℓ''⟩`
  transitive.
* `rdrop_suffix_iff`: `LC(s, ℓ') <:+ LC(r, ℓ'')` exactly when `|s| - ℓ' ≤ |r| - ℓ''` and
  `s[1 … |s| - ℓ'] = r[|r| - ℓ'' - (|s| - ℓ') + 1 … |r| - ℓ'']`.
* `isIrreducibleSPM_of_sorted`: in a list of all the SPMs ending at `t` in which no SPM is followed
  by a longer one, the first SPM is irreducible, for any read set;
  `isTransitiveSPM_iff_of_sorted`: if no read is a prefix or a suffix of another and the list has
  no repetitions, an SPM of the list is transitive exactly when the left context of an earlier
  irreducible SPM of the list is a suffix of its own.
* `exists_sorted`: for a finite read set, such a list exists for every `t`.
* `transitiveSPM_leftContext`: Theorem 1 of Gonnella and Kurtz, the restatement of its last two
  conditions as a suffix test on left contexts, and the classification of the SPMs ending at `t`,
  for a read set in which no read is a prefix or a suffix of another.

## Implementation notes

The alphabet is any type: the page's `{A, C, G, T}` is one instance. A read set need not be
finite; the classification of the SPMs ending at `t` takes a list of all of them, which exists
once there are finitely many, as for a finite read set (`exists_sorted`). The source defines an
SPM `⟨r, t, ℓ⟩` by factorizations `r = uv`, `t = vw` with `|v| = ℓ ≥ ℓmin`; here, as on the page,
`ℓmin = 1` and the bound `ℓ < min |r| |t|`, which the source derives for distinct reads from
prefix- and suffix-freeness, is part of the definition, so the whole read `r` is no SPM
`⟨r, r, |r|⟩` of itself.

Prefix-freeness is used only by the converse of Theorem 1: if `|r| - ℓ'' = |s| - ℓ'`, the suffix
condition makes `r` a proper prefix of `s`; so `|r| - ℓ'' > |s| - ℓ'`, and `⟨r, s, |s| - ℓ' + ℓ''⟩`
is an SPM. Suffix-freeness is used only by the classification, for SPMs of equal length: if
`⟨s, t, ℓ⟩` and `⟨r, t, ℓ⟩` are distinct and `LC(s, ℓ) <:+ LC(r, ℓ)`, then `s` is a proper suffix
of `r`. The forward direction of Theorem 1, and the irreducibility of a longest SPM ending at `t`,
hold for every read set. The proof of the forward direction takes the witness with the longest
match into `t`, as the source's proof does; that length is less than `|t|`, so no finiteness of
`R` is needed.

## References

* G. Gonnella and S. Kurtz, *Readjoiner: a fast and memory efficient string graph-based sequence
  assembler*, BMC Bioinformatics 13 (2012), 82, Methods: section "Computing suffix-prefix
  matches" (SPMs) and section "Recognition of transitive and irreducible suffix-prefix matches"
  (transitive and irreducible SPMs, Theorem 1, left contexts, and the classification of the SPMs
  found on a whole-read path); the proof of Theorem 1, through its Lemma 1, is in Section 6 of
  its Additional file 1.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.SuffixPrefixMatch

variable {α : Type*}

-- `⟨r, t, ℓ⟩` is a suffix–prefix match of the read set `R`: `r, t ∈ R`, `1 ≤ ℓ < min |r| |t|`,
-- and the length-`ℓ` suffix of `r` equals the length-`ℓ` prefix of `t`.
def IsSPM (R : Set (List α)) (r t : List α) (ℓ : ℕ) : Prop :=
  r ∈ R ∧ t ∈ R ∧ 1 ≤ ℓ ∧ ℓ < min r.length t.length ∧ r.rtake ℓ = t.take ℓ

-- The SPM `⟨r, t, ℓ''⟩` is transitive: there are SPMs `⟨r, s, ℓ⟩` and `⟨s, t, ℓ'⟩` with
-- `ℓ + ℓ' = |s| + ℓ''`.
def IsTransitiveSPM (R : Set (List α)) (r t : List α) (ℓ'' : ℕ) : Prop :=
  IsSPM R r t ℓ'' ∧ ∃ s ℓ ℓ', IsSPM R r s ℓ ∧ IsSPM R s t ℓ' ∧ ℓ + ℓ' = s.length + ℓ''

-- The SPM `⟨r, t, ℓ⟩` is irreducible: it is not transitive.
def IsIrreducibleSPM (R : Set (List α)) (r t : List α) (ℓ : ℕ) : Prop :=
  IsSPM R r t ℓ ∧ ¬IsTransitiveSPM R r t ℓ

variable {R : Set (List α)} {r s t : List α} {ℓ ℓ' ℓ'' : ℕ}

namespace IsSPM

theorem left_mem (h : IsSPM R r t ℓ) : r ∈ R := h.1

theorem lt_length_left (h : IsSPM R r t ℓ) : ℓ < r.length :=
  h.2.2.2.1.trans_le (min_le_left _ _)

theorem lt_length_right (h : IsSPM R r t ℓ) : ℓ < t.length :=
  h.2.2.2.1.trans_le (min_le_right _ _)

theorem rtake_eq (h : IsSPM R r t ℓ) : r.rtake ℓ = t.take ℓ := h.2.2.2.2

-- A read is its left context followed by the matched prefix of the right read.
theorem rdrop_append_take (h : IsSPM R r t ℓ) : r.rdrop ℓ ++ t.take ℓ = r := by
  rw [← h.rtake_eq, List.rdrop, List.rtake, List.take_append_drop]

end IsSPM

theorem length_rdrop (l : List α) (n : ℕ) : (l.rdrop n).length = l.length - n := by
  simp [List.rdrop]

-- Two SPMs `⟨r, s, ℓ⟩` and `⟨s, t, ℓ'⟩` with `ℓ + ℓ' = |s| + ℓ''` have `ℓ'' < ℓ'`, and the left
-- context `LC(s, ℓ')` is a suffix of `LC(r, ℓ'')`.
theorem lt_and_rdrop_suffix_of_isSPM (h₁ : IsSPM R r s ℓ) (h₂ : IsSPM R s t ℓ')
    (h : ℓ + ℓ' = s.length + ℓ'') : ℓ'' < ℓ' ∧ s.rdrop ℓ' <:+ r.rdrop ℓ'' := by
  have hr := h₁.lt_length_left
  have hs := h₁.lt_length_right
  have hs' := h₂.lt_length_left
  refine ⟨by omega, ?_⟩
  have e₁ : s.rdrop ℓ' = (r.rtake ℓ).take (ℓ - ℓ'') := by
    rw [h₁.rtake_eq, List.take_take, List.rdrop]
    congr 1
    omega
  have e₂ : r.rdrop ℓ'' = r.take (r.length - ℓ) ++ (r.rtake ℓ).take (ℓ - ℓ'') := by
    rw [List.rtake, ← List.take_add, List.rdrop]
    congr 1
    omega
  rw [e₁, e₂]
  exact List.suffix_append _ _

-- If no read is a proper prefix of another, an SPM `⟨s, t, ℓ'⟩` with `ℓ'' < ℓ'` whose left
-- context is a suffix of `LC(r, ℓ'')` makes the SPM `⟨r, t, ℓ''⟩` transitive.
theorem isTransitiveSPM_of_rdrop_suffix (hR : ∀ r ∈ R, ∀ s ∈ R, r <+: s → r = s)
    (h : IsSPM R r t ℓ'') (h' : IsSPM R s t ℓ') (hlt : ℓ'' < ℓ')
    (hsuf : s.rdrop ℓ' <:+ r.rdrop ℓ'') : IsTransitiveSPM R r t ℓ'' := by
  have hr := h.lt_length_left
  have ht := h.lt_length_right
  have hs := h'.lt_length_left
  have hle : s.length - ℓ' ≤ r.length - ℓ'' := by
    simpa [length_rdrop] using hsuf.length_le
  -- `|r| - ℓ'' = |s| - ℓ'` would make `r = LC(s, ℓ') ++ t[1 … ℓ'']` a proper prefix of `s`.
  have hlt' : s.length - ℓ' < r.length - ℓ'' := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have hLC : s.rdrop ℓ' = r.rdrop ℓ'' := hsuf.eq_of_length (by simp [length_rdrop, heq])
    have hpre : r <+: s := by
      rw [← h.rdrop_append_take, ← h'.rdrop_append_take, hLC, List.prefix_append_right_inj]
      exact List.take_prefix_take_left hlt.le
    have := hR r h.left_mem s h'.left_mem hpre
    subst this
    omega
  obtain ⟨u, hu⟩ := hsuf
  refine ⟨h, s, s.length - ℓ' + ℓ'', ℓ', ⟨h.left_mem, h'.left_mem, by omega,
    lt_min (by omega) (by omega), ?_⟩, h', by omega⟩
  -- `r = u ++ (LC(s, ℓ') ++ t[1 … ℓ''])` and `s = LC(s, ℓ') ++ t[1 … ℓ']`.
  have hr' : r = u ++ (s.rdrop ℓ' ++ t.take ℓ'') := by
    rw [← List.append_assoc, hu, h.rdrop_append_take]
  have hlen : (s.rdrop ℓ' ++ t.take ℓ'').length = s.length - ℓ' + ℓ'' := by
    rw [List.length_append, length_rdrop, List.length_take, min_eq_left ht.le]
  calc r.rtake (s.length - ℓ' + ℓ'') = s.rdrop ℓ' ++ t.take ℓ'' := by
        rw [hr', List.rtake, List.length_append, hlen, Nat.add_sub_cancel, List.drop_left]
    _ = (s.rdrop ℓ' ++ t.take ℓ').take (s.length - ℓ' + ℓ'') := by
        rw [List.take_append, List.take_of_length_le (l := s.rdrop ℓ')
          (i := s.length - ℓ' + ℓ'') (by simp [length_rdrop]), length_rdrop,
          Nat.add_sub_cancel_left, List.take_take, min_eq_left hlt.le]
    _ = s.take (s.length - ℓ' + ℓ'') := by rw [h'.rdrop_append_take]

-- A transitive SPM `⟨r, t, ℓ''⟩` has an irreducible SPM `⟨s, t, ℓ'⟩` with `ℓ'' < ℓ'` whose left
-- context is a suffix of `LC(r, ℓ'')`: the witness with the longest match into `t`.
theorem exists_isIrreducibleSPM_of_isTransitiveSPM (h : IsTransitiveSPM R r t ℓ'') :
    ∃ s ℓ', IsIrreducibleSPM R s t ℓ' ∧ ℓ'' < ℓ' ∧ s.rdrop ℓ' <:+ r.rdrop ℓ'' := by
  classical
  obtain ⟨-, s₀, ℓ₀, ℓ₀', h₁, h₂, he⟩ := h
  let P : ℕ → Prop := fun m => ∃ s, IsSPM R s t m ∧ ℓ'' < m ∧ s.rdrop m <:+ r.rdrop ℓ''
  have hbdd : ∀ m, P m → m ≤ t.length := fun m ⟨_, hs, _⟩ => hs.lt_length_right.le
  have hP₀ : P ℓ₀' := ⟨s₀, h₂, lt_and_rdrop_suffix_of_isSPM h₁ h₂ he⟩
  obtain ⟨s, hs, hlt, hsuf⟩ := Nat.findGreatest_spec (hbdd ℓ₀' hP₀) hP₀
  refine ⟨s, _, ⟨hs, ?_⟩, hlt, hsuf⟩
  rintro ⟨-, q, m, m', hq₁, hq₂, hqe⟩
  obtain ⟨hlt', hsuf'⟩ := lt_and_rdrop_suffix_of_isSPM hq₁ hq₂ hqe
  have hPm : P m' := ⟨q, hq₂, hlt.trans hlt', hsuf'.trans hsuf⟩
  have := Nat.le_findGreatest (hbdd m' hPm) hPm
  omega

-- Theorem 1 of Gonnella and Kurtz, with its last two conditions as a suffix test on left contexts.
theorem isTransitiveSPM_iff_exists_isIrreducibleSPM (hR : ∀ r ∈ R, ∀ s ∈ R, r <+: s → r = s)
    (h : IsSPM R r t ℓ'') :
    IsTransitiveSPM R r t ℓ'' ↔
      ∃ s ℓ', IsIrreducibleSPM R s t ℓ' ∧ ℓ'' < ℓ' ∧ s.rdrop ℓ' <:+ r.rdrop ℓ'' :=
  ⟨exists_isIrreducibleSPM_of_isTransitiveSPM, fun ⟨_, _, hs, hlt, hsuf⟩ =>
    isTransitiveSPM_of_rdrop_suffix hR h hs.1 hlt hsuf⟩

-- `LC(s, ℓ')` is a suffix of `LC(r, ℓ'')` exactly when `|s| - ℓ' ≤ |r| - ℓ''` and
-- `s[1 … |s| - ℓ'] = r[|r| - ℓ'' - (|s| - ℓ') + 1 … |r| - ℓ'']`.
theorem rdrop_suffix_iff (r s : List α) (ℓ'' ℓ' : ℕ) :
    s.rdrop ℓ' <:+ r.rdrop ℓ'' ↔ s.length - ℓ' ≤ r.length - ℓ'' ∧
      s.take (s.length - ℓ') =
        (r.take (r.length - ℓ'')).drop (r.length - ℓ'' - (s.length - ℓ')) := by
  rw [List.suffix_iff_eq_drop, length_rdrop, length_rdrop]
  constructor
  · intro h
    refine ⟨?_, h⟩
    have := congrArg List.length h
    simp only [length_rdrop, List.length_drop] at this
    omega
  · exact fun h => h.2

-- An SPM into `t` at least as long as every SPM into `t` is irreducible.
theorem isIrreducibleSPM_of_forall_le (h : IsSPM R s t ℓ')
    (hmax : ∀ q m, IsSPM R q t m → m ≤ ℓ') : IsIrreducibleSPM R s t ℓ' := by
  refine ⟨h, ?_⟩
  rintro ⟨-, q, m, m', h₁, h₂, he⟩
  have := (lt_and_rdrop_suffix_of_isSPM h₁ h₂ he).1
  have := hmax q m' h₂
  omega

-- In a list without repetitions of all the SPMs `⟨r, t, ℓ⟩` ending at `t`, as pairs `(r, ℓ)`,
-- ordered by non-increasing length, an SPM is transitive exactly when the left context of an
-- earlier irreducible SPM is a suffix of its own, if no read is a prefix or a suffix of another.
theorem isTransitiveSPM_iff_of_sorted (hR : ∀ r ∈ R, ∀ s ∈ R, r <+: s ∨ r <:+ s → r = s)
    {t : List α} {L : List (List α × ℕ)} (hnd : L.Nodup)
    (hmem : ∀ p, p ∈ L ↔ IsSPM R p.1 t p.2) (hsort : L.Pairwise fun p q => q.2 ≤ p.2)
    {l₁ l₂ : List (List α × ℕ)} {p : List α × ℕ} (hL : L = l₁ ++ p :: l₂) :
    IsTransitiveSPM R p.1 t p.2 ↔
      ∃ q ∈ l₁, IsIrreducibleSPM R q.1 t q.2 ∧ q.1.rdrop q.2 <:+ p.1.rdrop p.2 := by
  subst hL
  have hp : IsSPM R p.1 t p.2 := (hmem p).1 (by simp)
  rw [List.pairwise_append, List.pairwise_cons] at hsort
  have hbefore : ∀ q ∈ l₁, p.2 ≤ q.2 := fun q hq => hsort.2.2 q hq p (by simp)
  have hafter : ∀ q ∈ l₂, q.2 ≤ p.2 := hsort.2.1.1
  have hnotin : p ∉ l₁ := fun hin =>
    (List.nodup_append.1 hnd).2.2 p hin p (by simp) rfl
  rw [isTransitiveSPM_iff_exists_isIrreducibleSPM (fun r hr s hs h => hR r hr s hs (.inl h)) hp]
  constructor
  · rintro ⟨s, ℓ', hs, hlt, hsuf⟩
    have hmemL : (s, ℓ') ∈ l₁ ++ p :: l₂ := (hmem (s, ℓ')).2 hs.1
    simp only [List.mem_append, List.mem_cons] at hmemL
    rcases hmemL with hin | rfl | hin
    · exact ⟨(s, ℓ'), hin, hs, hsuf⟩
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (hafter _ hin) (not_le.2 hlt)
  · rintro ⟨q, hq, hirr, hsuf⟩
    rcases (hbefore q hq).lt_or_eq with hlt | heq
    · exact ⟨q.1, q.2, hirr, hlt, hsuf⟩
    · -- Equal lengths: `q.1` would be a proper suffix of `p.1`.
      exfalso
      have hqsuf : q.1 <:+ p.1 := by
        have hq := hirr.1.rdrop_append_take
        rw [← heq] at hq hsuf
        have := (List.suffix_append_self_iff (l₃ := t.take p.2)).2 hsuf
        rwa [hq, hp.rdrop_append_take] at this
      have hq₁ := hR q.1 hirr.1.left_mem p.1 hp.left_mem (.inr hqsuf)
      exact hnotin (by rwa [show p = q from Prod.ext hq₁.symm heq])

-- The first SPM of a list of all the SPMs ending at `t`, ordered by non-increasing length, is
-- irreducible.
theorem isIrreducibleSPM_of_sorted {t : List α} {L : List (List α × ℕ)}
    (hmem : ∀ p, p ∈ L ↔ IsSPM R p.1 t p.2) (hsort : L.Pairwise fun p q => q.2 ≤ p.2)
    {p : List α × ℕ} {l : List (List α × ℕ)} (hL : L = p :: l) :
    IsIrreducibleSPM R p.1 t p.2 := by
  subst hL
  rw [List.pairwise_cons] at hsort
  refine isIrreducibleSPM_of_forall_le ((hmem p).1 (by simp)) fun q m hq => ?_
  rcases List.mem_cons.1 ((hmem (q, m)).2 hq) with h | h
  · exact (congrArg Prod.snd h).le
  · exact hsort.1 _ h

-- A finite read set has, for every `t`, a list without repetitions of all the SPMs ending at `t`,
-- ordered by non-increasing length.
theorem exists_sorted (hR : R.Finite) (t : List α) :
    ∃ L : List (List α × ℕ), L.Nodup ∧ (∀ p, p ∈ L ↔ IsSPM R p.1 t p.2) ∧
      L.Pairwise fun p q => q.2 ≤ p.2 := by
  classical
  have hfin : {p : List α × ℕ | IsSPM R p.1 t p.2}.Finite :=
    (hR.prod (Set.finite_lt_nat t.length)).subset fun p hp => ⟨hp.left_mem, hp.lt_length_right⟩
  let le : List α × ℕ → List α × ℕ → Bool := fun p q => decide (q.2 ≤ p.2)
  have hperm := List.mergeSort_perm hfin.toFinset.toList le
  refine ⟨hfin.toFinset.toList.mergeSort le, hperm.nodup_iff.2 (Finset.nodup_toList _),
    fun p => ?_, ?_⟩
  · rw [hperm.mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset]
    rfl
  · have := List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => by simp only [le, decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega)
      hfin.toFinset.toList
    simpa [le] using this

-- For a finite read set, given as a `Finset`, the three predicates are decidable.
instance [DecidableEq α] (R : Finset (List α)) (r t : List α) (ℓ : ℕ) :
    Decidable (IsSPM (R : Set (List α)) r t ℓ) :=
  inferInstanceAs
    (Decidable (r ∈ R ∧ t ∈ R ∧ 1 ≤ ℓ ∧ ℓ < min r.length t.length ∧ r.rtake ℓ = t.take ℓ))

theorem isTransitiveSPM_iff_bounded (R : Finset (List α)) (r t : List α) (ℓ'' : ℕ) :
    IsTransitiveSPM (R : Set (List α)) r t ℓ'' ↔ IsSPM (R : Set (List α)) r t ℓ'' ∧
      ∃ s ∈ R, ∃ ℓ < r.length, ∃ ℓ' < t.length, IsSPM (R : Set (List α)) r s ℓ ∧
        IsSPM (R : Set (List α)) s t ℓ' ∧ ℓ + ℓ' = s.length + ℓ'' := by
  constructor
  · rintro ⟨h, s, ℓ, ℓ', h₁, h₂, he⟩
    exact ⟨h, s, h₂.left_mem, ℓ, h₁.lt_length_left, ℓ', h₂.lt_length_right, h₁, h₂, he⟩
  · rintro ⟨h, s, -, ℓ, -, ℓ', -, h₁, h₂, he⟩
    exact ⟨h, s, ℓ, ℓ', h₁, h₂, he⟩

instance [DecidableEq α] (R : Finset (List α)) (r t : List α) (ℓ'' : ℕ) :
    Decidable (IsTransitiveSPM (R : Set (List α)) r t ℓ'') :=
  decidable_of_iff _ (isTransitiveSPM_iff_bounded R r t ℓ'').symm

instance [DecidableEq α] (R : Finset (List α)) (r t : List α) (ℓ : ℕ) :
    Decidable (IsIrreducibleSPM (R : Set (List α)) r t ℓ) :=
  inferInstanceAs (Decidable (_ ∧ ¬_))

/-- **Transitive suffix–prefix matches and left contexts.** Let $R$ be a set of reads, lists over a
type $\alpha$ (for DNA, over $\{A, C, G, T\}$), in which no read is a prefix or a suffix of another
read. A suffix–prefix match (SPM) $\langle r, t, \ell \rangle$ consists of reads $r, t \in R$, not
necessarily distinct, and a natural number $\ell$ with $1 \le \ell < \min(|r|, |t|)$ such that the
length-$\ell$ suffix of $r$ equals the length-$\ell$ prefix of $t$. An SPM
$\langle r, t, \ell'' \rangle$ is transitive if there are SPMs $\langle r, s, \ell \rangle$ and
$\langle s, t, \ell' \rangle$ with $\ell + \ell' = |s| + \ell''$, and irreducible otherwise. For a
read $s$ and $1 \le \ell' < |s|$, the left context of $s$ is
$\mathrm{LC}(s, \ell') = s[1 \dots |s| - \ell']$. Then:

1. an SPM $\langle r, t, \ell'' \rangle$ is transitive if and only if there are a read $s$ and an
   irreducible SPM $\langle s, t, \ell' \rangle$ with $\ell' > \ell''$,
   $|r| - \ell'' \ge |s| - \ell'$ and
   $s[1 \dots |s| - \ell'] = r[|r| - \ell'' - (|s| - \ell') + 1 \dots |r| - \ell'']$;
2. for SPMs $\langle r, t, \ell'' \rangle$ and $\langle s, t, \ell' \rangle$, the last two
   conditions hold together if and only if $\mathrm{LC}(s, \ell')$ is a suffix of
   $\mathrm{LC}(r, \ell'')$;
3. for every $t$ and every list without repetitions whose entries are exactly the SPMs
   $\langle r, t, \ell \rangle$ ending at $t$, written as pairs $(r, \ell)$, in which no SPM is
   followed by a longer one (equal lengths may come in any order), the first SPM is irreducible,
   and each later SPM is transitive if and only if the left context of some earlier irreducible
   SPM in the list is a suffix of its own left context.

Source: G. Gonnella and S. Kurtz, *Readjoiner: a fast and memory efficient string graph-based
sequence assembler*, BMC Bioinformatics 13 (2012), 82, Methods, sections "Computing suffix-prefix
matches" and "Recognition of transitive and irreducible suffix-prefix matches": Theorem 1, the left
contexts and the classification of the SPMs on a whole-read path, with the proof of Theorem 1 in
Section 6 of its Additional file 1. -/
theorem transitiveSPM_leftContext (hR : ∀ r ∈ R, ∀ s ∈ R, r <+: s ∨ r <:+ s → r = s) :
    (∀ r t ℓ'', IsSPM R r t ℓ'' →
      (IsTransitiveSPM R r t ℓ'' ↔ ∃ s ℓ', IsIrreducibleSPM R s t ℓ' ∧ ℓ'' < ℓ' ∧
        s.length - ℓ' ≤ r.length - ℓ'' ∧
        s.take (s.length - ℓ') =
          (r.take (r.length - ℓ'')).drop (r.length - ℓ'' - (s.length - ℓ')))) ∧
    (∀ r s t ℓ'' ℓ', IsSPM R r t ℓ'' → IsSPM R s t ℓ' →
      (s.length - ℓ' ≤ r.length - ℓ'' ∧
        s.take (s.length - ℓ') =
          (r.take (r.length - ℓ'')).drop (r.length - ℓ'' - (s.length - ℓ')) ↔
        s.rdrop ℓ' <:+ r.rdrop ℓ'')) ∧
    ∀ (t : List α) (L : List (List α × ℕ)), L.Nodup → (∀ p, p ∈ L ↔ IsSPM R p.1 t p.2) →
      (L.Pairwise fun p q => q.2 ≤ p.2) →
      (∀ p l, L = p :: l → IsIrreducibleSPM R p.1 t p.2) ∧
      ∀ l₁ p l₂, L = l₁ ++ p :: l₂ → l₁ ≠ [] →
        (IsTransitiveSPM R p.1 t p.2 ↔
          ∃ q ∈ l₁, IsIrreducibleSPM R q.1 t q.2 ∧ q.1.rdrop q.2 <:+ p.1.rdrop p.2) := by
  refine ⟨fun r t ℓ'' h => ?_, fun r s _ ℓ'' ℓ' _ _ => (rdrop_suffix_iff r s ℓ'' ℓ').symm,
    fun t L hnd hmem hsort => ⟨fun p l hL => isIrreducibleSPM_of_sorted hmem hsort hL,
      fun l₁ p l₂ hL _ => isTransitiveSPM_iff_of_sorted hR hnd hmem hsort hL⟩⟩
  rw [isTransitiveSPM_iff_exists_isIrreducibleSPM (fun r hr s hs h => hR r hr s hs (.inl h)) h]
  simp only [rdrop_suffix_iff]

end Cslib.Bioinformatics.Assembly.SuffixPrefixMatch
