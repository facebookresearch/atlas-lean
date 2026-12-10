/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.StringGraphConstruction
public import CSLibExt.Bioinformatics.Indexing.BWT
public import CSLibExt.Algorithms.Lean.StringMatching.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# FM-index construction of the string graph (FSG)

Bonizzoni, Della Vedova, Pirola, Previtali and Rizzi build the string graph of a set of reads
directly from the FM-index of the reads, with the FSG algorithm. Reads are lists over a type `σ`
(for DNA, the alphabet `{A, C, G, T}`) and a read set is `R : Set (List σ)`. An arc `(r, t, ℓ)` of
the overlap graph is a suffix–prefix match `IsSPM R r t ℓ`
(`CSLibExt.Bioinformatics.Assembly.SuffixPrefixMatch`): reads `r, t ∈ R` whose length-`ℓ` suffix
and prefix (the overlap) agree, with `1 ≤ ℓ < min |r| |t|`; its left extension is `r.rdrop ℓ` and
its right extension `t.drop ℓ`. An arc is transitive (`IsTransitiveArc`) when another arc entering
the same read has a left extension that is a suffix of its own, and irreducible
(`IsIrreducibleArc`) otherwise; the string graph keeps the irreducible arcs. Arc-sets
`ARC(α, αβ, X)` (`arcSet`), correct arc-sets (`IsCorrectArcSet`) and potential overlaps
(`IsPotentialOverlap`) are as in the source.

The algorithm reads its input only through four string queries (`Queries`): the numbers of reads
with a given suffix and with a given prefix, the number of occurrences of a string, and the
identifiers of the reads with a given prefix. Algorithm 1 (`potentialOverlaps`) lists the potential
overlaps by prepending letters; Algorithm 2 (`fsg`, with its processed clusters `fsgClusters`)
removes the transitive arcs cluster by cluster. `fmQueries` answers the queries by backward search
on the Burrows–Wheeler transform of the reads (`collectionText`), with rows of the Burrows–Wheeler
matrix as read identifiers.

## Main results

* `isTransitiveArc_iff`: for a substring-free read set, the transitive arcs are exactly the
  reducible arcs (`IsReducible`) and the transitive suffix–prefix matches, so the irreducible arcs
  are the arcs `IsStringArc` of the string graph.
* `isSPM_and_assembly_eq_of_suffix`: for a substring-free read set, an arc that makes another arc
  transitive gives a two-arc path spelling the same assembly; `setOf_assembly_isIrreducibleArc_eq`:
  the string graph and the overlap graph spell the same assemblies.
* `isPotentialOverlap_of_suffix`: every nonempty suffix of an overlap is a potential overlap
  (Proposition 1).
* `isTransitiveArc_iff_exists_irreducible`: the transitivity test for a substring-free read set
  (Lemma 2).
* `fsg_spec`: for faithful queries (`IsFaithful`) on a list of reads without repetitions forming a
  substring-free set, an alphabet list without repetitions containing every letter of the reads,
  and a bound `m` on the read lengths, the FSG algorithm outputs exactly the arcs of the string
  graph, each once (Theorem 7); `fsgClusters_perm_tails`: under the same hypotheses, each arc of
  the string graph with left extension `α` lies in exactly the `|α| + 1` processed clusters
  `C(α), C(α[2:]), …, C(ε)` (Lemma 3).
* `potentialOverlaps_spec'`: under the same hypotheses, Algorithm 1 processes each potential
  overlap once and there are at most `n (m - 1)` of them for `n` reads;
  `sum_length_fsgClusters_le`: the processed clusters hold at most `n m²` arc-sets.
* `fmQueries_isFaithful`: the queries computed by backward search on the FM-index
  `bwt (collectionText rs)` of a list `rs` of reads without repetitions are faithful, with row
  identifiers decoded by `rowRead`; `fsg_fmQueries_spec`: given only the FM-index, FSG outputs
  exactly the arcs of the string graph, each once.

## Implementation notes

* Two reads with several overlaps give one arc per overlap length. For a substring-free set, the
  arcs `IsSPM` are all the nonempty overlaps except the overlap of a read with itself along the
  whole read (`StringGraphConstruction.isSPM_iff_overlapMatch`).
* The transitivity test's "irreducible arc of a nonempty correct arc-set `ARC(α, αβδ, X)` for
  every `X ∋ r₂`" is stated as: `(r₃, r₂)` is irreducible, lies in `ARC(α, αβδ, X)` whenever
  `r₂ ∈ X`, and every correct `ARC(α, αβδ, X)` with `X ⊆ R_P(βδ)` contains `r₂`.
* The algorithm keeps the strings `α` and `β` of each arc-set; the source represents them by their
  intervals in the FM-index. Read identifiers are rows of the Burrows–Wheeler matrix: the rows of
  the `⊥ω`-interval identify the reads with prefix `ω`, and `rowRead` decodes a row to its read
  only in the statements. The stack of clusters of Algorithm 2 is a recursion of depth at most `m`.
* Complexity is stated as counts: one step of `2 |Γ| + 1` queries per potential overlap, at most
  `n (m - 1)` potential overlaps, at most `n m²` arc-sets, and one backward-search step per query
  on `cω` given the interval of `ω`. The total-time bounds `O(nm d(n))`, for union and difference
  of destination sets costing `d(n)`, and `O(nm(n + m))` with `n`-bit vectors are not stated, nor
  is the comparison with `k`-mer de Bruijn graphs.

## References

* P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, *FSG: Fast String Graph
  Construction for De Novo Assembly of Reads Data*, arXiv:1604.03587v2 (2017), Section 2
  (definitions, irreducible arcs, FM-index), Section 3 (potential overlaps, Proposition 1,
  Definitions 1–3 and correct arc-sets, Lemmas 2–3, Theorem 7, Algorithms 1 and 2) and Section 4
  (complexity and data representation).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.FMIndexStringGraph

open Cslib.Bioinformatics.Assembly.SuffixPrefixMatch
open Cslib.Bioinformatics.Assembly.StringGraphConstruction
open Cslib.Algorithms.Lean.StringMatching (occurrences)

variable {σ : Type*}

/-- **Reads with a given suffix.** `readsWithSuffix R ω` is the set `R_S(ω)` of the reads of `R`
that have `ω` as a suffix.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3
(the sets `R^S(ω)` and `R^P(ω)`). -/
def readsWithSuffix (R : Set (List σ)) (ω : List σ) : Set (List σ) := {r | r ∈ R ∧ ω <:+ r}

/-- **Reads with a given prefix.** `readsWithPrefix R ω` is the set `R_P(ω)` of the reads of `R`
that have `ω` as a prefix.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3
(the sets `R^S(ω)` and `R^P(ω)`). -/
def readsWithPrefix (R : Set (List σ)) (ω : List σ) : Set (List σ) := {r | r ∈ R ∧ ω <+: r}

/-- **Transitive arc.** An arc `(r, t, ℓ)` of the overlap graph of `R` (`IsSPM R r t ℓ`: reads
`r, t ∈ R` whose length-`ℓ` suffix and prefix agree, `1 ≤ ℓ < min |r| |t|`) is transitive when
another arc `(s, t, ℓ')` entering `t`, with `(s, ℓ') ≠ (r, ℓ)`, has a left extension
`lx(s, t, ℓ') = s.rdrop ℓ'` that is a suffix of the left extension `r.rdrop ℓ` of `(r, t, ℓ)`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2
(transitive arcs) and Section 3, Definition 2. -/
def IsTransitiveArc (R : Set (List σ)) (r t : List σ) (ℓ : ℕ) : Prop :=
  IsSPM R r t ℓ ∧ ∃ s ℓ', IsSPM R s t ℓ' ∧ (s, ℓ') ≠ (r, ℓ) ∧ s.rdrop ℓ' <:+ r.rdrop ℓ

/-- **Irreducible arc.** An arc `(r, t, ℓ)` of the overlap graph of `R` is irreducible when it is
not transitive (`IsTransitiveArc`); the string graph of `R` consists of the irreducible arcs.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2
(irreducible arcs and the string graph). -/
def IsIrreducibleArc (R : Set (List σ)) (r t : List σ) (ℓ : ℕ) : Prop :=
  IsSPM R r t ℓ ∧ ¬IsTransitiveArc R r t ℓ

/-- **Arc-set.** For strings `α`, `β` and a set `X` of reads, `arcSet R α β X` is the arc-set
`ARC(α, αβ, X)`: the pairs `(r₁, r₂)` with `r₁ ∈ R`, `αβ` a suffix of `r₁`, `β` a prefix of `r₂`
and `r₂ ∈ X`. The source requires `β ≠ []` and `X ⊆ R_P(β)`; `α` is the extension, `β` the
overlap and `X` the destination set of the arc-set.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Definition 1. -/
def arcSet (R : Set (List σ)) (α β : List σ) (X : Set (List σ)) : Set (List σ × List σ) :=
  {p | p.1 ∈ R ∧ α ++ β <:+ p.1 ∧ β <+: p.2 ∧ p.2 ∈ X}

/-- **Correct arc-set.** The arc-set `ARC(α, αβ, X)` is correct when
`X ⊇ {r₂ ∈ R_P(β) : (r₁, r₂, |β|) is irreducible for some r₁ ∈ R_S(αβ)}`: every irreducible arc
with overlap `β` whose left extension has suffix `α` ends in a read of `X`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3
(correct arc-sets, after Definition 1). -/
def IsCorrectArcSet (R : Set (List σ)) (α β : List σ) (X : Set (List σ)) : Prop :=
  ∀ r₂ ∈ readsWithPrefix R β,
    (∃ r₁ ∈ readsWithSuffix R (α ++ β), IsIrreducibleArc R r₁ r₂ β.length) → r₂ ∈ X

/-- **Potential overlap.** A potential overlap of `R` is a nonempty string `β` that is a proper
suffix of a read `r = aβ` of `R` (`a ≠ []`) and occurs in a read `r' = gβd` of `R` with `d ≠ []`,
that is, as a substring that is not a suffix.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3
(potential overlaps). -/
def IsPotentialOverlap (R : Set (List σ)) (β : List σ) : Prop :=
  β ≠ [] ∧ (∃ r ∈ R, ∃ a, a ≠ [] ∧ r = a ++ β) ∧ ∃ r ∈ R, ∃ g d, d ≠ [] ∧ r = g ++ β ++ d

variable {R : Set (List σ)} {r s t : List σ} {ℓ ℓ' : ℕ}

-- A finite read set bounds the witnesses of a transitive arc.
theorem isTransitiveArc_iff_bounded (R : Finset (List σ)) (r t : List σ)
    (ℓ : ℕ) : IsTransitiveArc (R : Set (List σ)) r t ℓ ↔ IsSPM (R : Set (List σ)) r t ℓ ∧
      ∃ s ∈ R, ∃ ℓ' < t.length, IsSPM (R : Set (List σ)) s t ℓ' ∧ (s, ℓ') ≠ (r, ℓ) ∧
        s.rdrop ℓ' <:+ r.rdrop ℓ := by
  constructor
  · rintro ⟨h, s, ℓ', h', hne, hsuf⟩
    exact ⟨h, s, h'.left_mem, ℓ', h'.lt_length_right, h', hne, hsuf⟩
  · rintro ⟨h, s, -, ℓ', -, h', hne, hsuf⟩
    exact ⟨h, s, ℓ', h', hne, hsuf⟩

instance [DecidableEq σ] (R : Finset (List σ)) (r t : List σ) (ℓ : ℕ) :
    Decidable (IsTransitiveArc (R : Set (List σ)) r t ℓ) :=
  decidable_of_iff _ (isTransitiveArc_iff_bounded R r t ℓ).symm

instance [DecidableEq σ] (R : Finset (List σ)) (r t : List σ) (ℓ : ℕ) :
    Decidable (IsIrreducibleArc (R : Set (List σ)) r t ℓ) :=
  inferInstanceAs (Decidable (_ ∧ ¬_))

instance [DecidableEq σ] (R X : Finset (List σ)) (α β : List σ) (p : List σ × List σ) :
    Decidable (p ∈ arcSet (R : Set (List σ)) α β (X : Set (List σ))) :=
  inferInstanceAs (Decidable (p.1 ∈ R ∧ α ++ β <:+ p.1 ∧ β <+: p.2 ∧ p.2 ∈ X))

-- For finite sets, correctness only involves the reads of `R`.
theorem isCorrectArcSet_iff_bounded (R X : Finset (List σ)) (α β : List σ) :
    IsCorrectArcSet (R : Set (List σ)) α β (X : Set (List σ)) ↔
      ∀ r₂ ∈ R, β <+: r₂ → (∃ r₁ ∈ R, α ++ β <:+ r₁ ∧
        IsIrreducibleArc (R : Set (List σ)) r₁ r₂ β.length) → r₂ ∈ X := by
  constructor
  · intro h r₂ hr₂ hpre ⟨r₁, hr₁, hsuf, hirr⟩
    exact h r₂ ⟨hr₂, hpre⟩ ⟨r₁, ⟨hr₁, hsuf⟩, hirr⟩
  · intro h r₂ ⟨hr₂, hpre⟩ ⟨r₁, ⟨hr₁, hsuf⟩, hirr⟩
    exact h r₂ hr₂ hpre ⟨r₁, hr₁, hsuf, hirr⟩

instance [DecidableEq σ] (R X : Finset (List σ)) (α β : List σ) :
    Decidable (IsCorrectArcSet (R : Set (List σ)) α β (X : Set (List σ))) :=
  decidable_of_iff _ (isCorrectArcSet_iff_bounded R X α β).symm

-- A potential overlap is a nonempty proper suffix of a read that occurs in a read without its
-- last letter.
theorem isPotentialOverlap_iff (R : Set (List σ)) (β : List σ) :
    IsPotentialOverlap R β ↔
      β ≠ [] ∧ (∃ r ∈ R, β <:+ r ∧ β ≠ r) ∧ ∃ r ∈ R, β <:+: r.dropLast := by
  constructor
  · rintro ⟨hβ, ⟨r, hr, a, ha, rfl⟩, ⟨r', hr', g, d, hd, rfl⟩⟩
    refine ⟨hβ, ⟨_, hr, List.suffix_append _ _, fun he => ha ?_⟩, ⟨_, hr', ?_⟩⟩
    · have := congrArg List.length he
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    · rw [List.dropLast_append_of_ne_nil hd]
      exact ⟨g, d.dropLast, by simp⟩
  · rintro ⟨hβ, ⟨r, hr, ⟨a, rfl⟩, hne⟩, ⟨r', hr', ⟨g, d, hgd⟩⟩⟩
    refine ⟨hβ, ⟨_, hr, a, fun ha => hne (by simp [ha]), rfl⟩, ⟨r', hr', g, d ++ [r'.getLast ?_],
      by simp, ?_⟩⟩
    · rintro rfl
      simp only [List.dropLast_nil, List.append_eq_nil_iff] at hgd
      exact hβ hgd.1.2
    · conv_lhs => rw [← List.dropLast_append_getLast (l := r') (by
        rintro rfl
        simp only [List.dropLast_nil, List.append_eq_nil_iff] at hgd
        exact hβ hgd.1.2), ← hgd]
      simp

instance [DecidableEq σ] (R : Finset (List σ)) (β : List σ) :
    Decidable (IsPotentialOverlap (R : Set (List σ)) β) :=
  decidable_of_iff _ (isPotentialOverlap_iff (R : Set (List σ)) β).symm

private theorem length_rdrop' (l : List σ) (n : ℕ) : (l.rdrop n).length = l.length - n := by
  simp [List.rdrop]

private theorem rdrop_append_length (u v : List σ) : (u ++ v).rdrop v.length = u := by
  simp [List.rdrop]

-- Two arcs entering `t` with equal left extensions are equal, for a substring-free read set.
private theorem eq_of_rdrop_eq (hR : SubstringFree R) (h : IsSPM R r t ℓ) (h' : IsSPM R s t ℓ')
    (he : s.rdrop ℓ' = r.rdrop ℓ) : (s, ℓ') = (r, ℓ) := by
  have hr := h.lt_length_left
  have hs := h'.lt_length_left
  have hrs : s = r := by
    rcases le_total ℓ ℓ' with hle | hle
    · have hpre : r <+: s := by
        rw [← h.rdrop_append_take, ← h'.rdrop_append_take, he, List.prefix_append_right_inj]
        exact List.take_prefix_take_left hle
      exact (hR r h.left_mem s h'.left_mem hpre.isInfix).symm
    · have hpre : s <+: r := by
        rw [← h.rdrop_append_take, ← h'.rdrop_append_take, he, List.prefix_append_right_inj]
        exact List.take_prefix_take_left hle
      exact hR s h'.left_mem r h.left_mem hpre.isInfix
  subst hrs
  have := congrArg List.length he
  rw [length_rdrop', length_rdrop'] at this
  rw [show ℓ' = ℓ by omega]

-- A proper suffix relation between left extensions forces a longer overlap.
private theorem lt_of_rdrop_suffix (hR : SubstringFree R) (h : IsSPM R r t ℓ)
    (h' : IsSPM R s t ℓ') (hsuf : s.rdrop ℓ' <:+ r.rdrop ℓ) (hne : s.rdrop ℓ' ≠ r.rdrop ℓ) :
    ℓ < ℓ' := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨u, hu⟩ := hsuf
  have hu0 : u ≠ [] := by rintro rfl; exact hne (by simpa using hu)
  have htk : t.take ℓ = t.take ℓ' ++ (t.drop ℓ').take (ℓ - ℓ') := by
    rw [← List.take_add]
    congr 1
    omega
  have hr : u ++ s ++ (t.drop ℓ').take (ℓ - ℓ') = r := by
    conv_rhs => rw [← h.rdrop_append_take, ← hu, htk]
    conv_lhs => rw [← h'.rdrop_append_take]
    simp only [List.append_assoc]
  have hsr := hR s h'.left_mem r h.left_mem ⟨u, _, hr⟩
  have hl := congrArg List.length hr
  rw [hsr] at hl
  simp only [List.length_append] at hl
  have := List.length_pos_iff.2 hu0
  omega

/-- **Transitive arcs are the reducible arcs.** For a substring-free read set, an arc is transitive
(another arc entering the same read has a left extension that is a suffix of its own) exactly
when it is reducible (another path of the overlap graph between the same reads has the same
assembly) and exactly when it is a transitive suffix–prefix match; so the irreducible arcs are the
arcs of the string graph `IsStringArc`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2 (the
characterization of string graphs by left extensions, after Myers). -/
theorem isTransitiveArc_iff (hR : SubstringFree R) :
    (IsTransitiveArc R r t ℓ ↔ IsReducible R r t ℓ) ∧
      (IsTransitiveArc R r t ℓ ↔ IsTransitiveSPM R r t ℓ) ∧
      (IsIrreducibleArc R r t ℓ ↔ IsStringArc R r t ℓ) := by
  have key : IsTransitiveArc R r t ℓ ↔ IsReducible R r t ℓ := by
    constructor
    · rintro ⟨h, s, ℓ', h', hne, hsuf⟩
      refine (isReducible_iff hR h).2 ⟨s, ℓ', h', List.reverse_prefix.2 hsuf, fun he => ?_⟩
      exact hne (eq_of_rdrop_eq hR h h' (List.reverse_inj.1 he))
    · intro hred
      obtain ⟨s, ℓ', h', hpre, hne⟩ := (isReducible_iff hR hred.1).1 hred
      refine ⟨hred.1, s, ℓ', h', fun he => hne ?_, List.reverse_prefix.1 hpre⟩
      simp only [Prod.mk.injEq] at he
      rw [he.1, he.2]
  refine ⟨key, key.trans (isReducible_iff_isTransitiveSPM hR), ?_⟩
  unfold IsIrreducibleArc IsStringArc
  rw [key]

private theorem isIrreducibleArc_iff_isStringArc (hR : SubstringFree R) :
    IsIrreducibleArc R r t ℓ ↔ IsStringArc R r t ℓ :=
  (isTransitiveArc_iff hR).2.2

private theorem isTransitiveArc_iff_isReducible (hR : SubstringFree R) :
    IsTransitiveArc R r t ℓ ↔ IsReducible R r t ℓ :=
  (isTransitiveArc_iff hR).1

private theorem isPath_mono {A B : List σ → List σ → ℕ → Prop} (hAB : ∀ r t ℓ, A r t ℓ → B r t ℓ)
    {x y : List σ} {p : List (Arc σ)} (h : IsPath A x y p) : IsPath B x y p := by
  induction h with
  | single h => exact .single (hAB _ _ _ h)
  | cons h _ ih => exact .cons (hAB _ _ _ h) ih

/-- **The transitive arc's detour spells the same string.** For a substring-free read set, if the
arc `(r₂, r₃, ℓ')` makes the arc `(r₁, r₃, ℓ)` transitive (`(r₂, ℓ') ≠ (r₁, ℓ)` and the left
extension of `(r₂, r₃, ℓ')` is a suffix of that of `(r₁, r₃, ℓ)`), then `(r₁, r₂, |r₂| - ℓ' + ℓ)`
is an arc and the path `r₁ → r₂ → r₃` spells the assembly `r₁ rx₁₂ rx₂₃` (with right extensions
`rx = t.drop ℓ`) equal to the assembly `r₁ rx₁₃` of the arc.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2
(assembly strings of paths and redundant arcs). -/
theorem isSPM_and_assembly_eq_of_suffix (hR : SubstringFree R) {r₁ r₂ r₃ : List σ}
    (h : IsSPM R r₁ r₃ ℓ) (h' : IsSPM R r₂ r₃ ℓ') (hne : (r₂, ℓ') ≠ (r₁, ℓ))
    (hsuf : r₂.rdrop ℓ' <:+ r₁.rdrop ℓ) :
    IsSPM R r₁ r₂ (r₂.length - ℓ' + ℓ) ∧
      r₁ ++ r₂.drop (r₂.length - ℓ' + ℓ) ++ r₃.drop ℓ' = r₁ ++ r₃.drop ℓ := by
  have hne' : r₂.rdrop ℓ' ≠ r₁.rdrop ℓ := fun he => hne (eq_of_rdrop_eq hR h h' he)
  have hlt := lt_of_rdrop_suffix hR h h' hsuf hne'
  have hr := h.lt_length_left
  have ht := h.lt_length_right
  have hs := h'.lt_length_left
  have hle : r₂.length - ℓ' ≤ r₁.length - ℓ := by
    simpa [length_rdrop'] using hsuf.length_le
  have hlt' : r₂.length - ℓ' < r₁.length - ℓ := by
    refine lt_of_le_of_ne hle fun heq => hne' ?_
    exact hsuf.eq_of_length (by simp [length_rdrop', heq])
  obtain ⟨u, hu⟩ := hsuf
  have hr' : r₁ = u ++ (r₂.rdrop ℓ' ++ r₃.take ℓ) := by
    rw [← List.append_assoc, hu, h.rdrop_append_take]
  have hlen : (r₂.rdrop ℓ' ++ r₃.take ℓ).length = r₂.length - ℓ' + ℓ := by
    rw [List.length_append, length_rdrop', List.length_take, min_eq_left ht.le]
  have hd : r₂.drop (r₂.length - ℓ' + ℓ) = (r₃.take ℓ').drop ℓ := by
    calc r₂.drop (r₂.length - ℓ' + ℓ)
        = (r₂.rdrop ℓ' ++ r₃.take ℓ').drop ((r₂.rdrop ℓ').length + ℓ) := by
          rw [h'.rdrop_append_take, length_rdrop']
      _ = (r₃.take ℓ').drop ℓ := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
            Nat.add_sub_cancel_left]
  refine ⟨⟨h.left_mem, h'.left_mem, by omega, lt_min (by omega) (by omega), ?_⟩, ?_⟩
  · calc r₁.rtake (r₂.length - ℓ' + ℓ) = r₂.rdrop ℓ' ++ r₃.take ℓ := by
          rw [hr', List.rtake, List.length_append, hlen, Nat.add_sub_cancel, List.drop_left]
      _ = (r₂.rdrop ℓ' ++ r₃.take ℓ').take (r₂.length - ℓ' + ℓ) := by
          rw [List.take_append, List.take_of_length_le (l := r₂.rdrop ℓ')
            (i := r₂.length - ℓ' + ℓ) (by simp [length_rdrop']), length_rdrop',
            Nat.add_sub_cancel_left, List.take_take, min_eq_left hlt.le]
      _ = r₂.take (r₂.length - ℓ' + ℓ) := by rw [h'.rdrop_append_take]
  · rw [hd, List.append_assoc]
    congr 1
    conv_rhs => rw [← List.take_append_drop ℓ' r₃]
    rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]

/-- **The string graph keeps every assembly.** For a substring-free read set, the paths of the
string graph (irreducible arcs) and the paths of the overlap graph spell the same set of
assemblies `x rx₁ ⋯ rxₖ`, where `x` is the first read of the path and `rx₁, …, rxₖ` are the right
extensions of its arcs.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2
(removing redundant arcs keeps every path resulting in a valid assembly). -/
theorem setOf_assembly_isIrreducibleArc_eq (hR : SubstringFree R) :
    {w | ∃ x y p, IsPath (IsIrreducibleArc R) x y p ∧ w = x ++ (p.map rightExtension).flatten} =
      {w | ∃ x y p, IsPath (IsSPM R) x y p ∧ w = x ++ (p.map rightExtension).flatten} := by
  have e : IsIrreducibleArc R = IsStringArc R := by
    funext r t ℓ
    exact propext (isIrreducibleArc_iff_isStringArc hR)
  rw [e]
  ext w
  constructor
  · rintro ⟨x, y, p, hp, rfl⟩
    exact ⟨x, y, p, isPath_mono (fun _ _ _ h => h.1) hp, rfl⟩
  · rintro ⟨x, y, p, hp, rfl⟩
    obtain ⟨q, hq, hql⟩ := exists_isPath_isStringArc hp
    refine ⟨x, y, q, hq, ?_⟩
    rw [← (isPath_mono (fun _ _ _ h => h.1) hq).labels_append_eq, hql, hp.labels_append_eq]

/-- **Suffixes of overlaps are potential overlaps.** For every arc `(r, t, ℓ)` of the overlap
graph, every nonempty suffix of its overlap `t.take ℓ` is a potential overlap.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Proposition 1. -/
theorem isPotentialOverlap_of_suffix (h : IsSPM R r t ℓ) {β : List σ} (hβ : β ≠ [])
    (hsuf : β <:+ t.take ℓ) : IsPotentialOverlap R β := by
  obtain ⟨u, hu⟩ := hsuf
  have hr := h.lt_length_left
  have ht := h.lt_length_right
  refine ⟨hβ, ⟨r, h.left_mem, r.rdrop ℓ ++ u, ?_, ?_⟩, ⟨t, h.2.1, u, t.drop ℓ, ?_, ?_⟩⟩
  · intro he
    have := congrArg List.length he
    simp [length_rdrop'] at this
    omega
  · rw [List.append_assoc, hu, h.rdrop_append_take]
  · intro he
    have := congrArg List.length he
    simp at this
    omega
  · rw [hu, List.take_append_drop]

/-- **Transitivity test.** For a substring-free read set `R` and an arc `(r₁, r₂, |β|)` with
overlap `β` (`β` a prefix of `r₂`), the arc is transitive if and only if `r₁ = γαβ` and
`r₂ = βδη` for nonempty strings `α`, `γ`, `δ`, `η`, and the read `r₃ = αβδ` of `R` makes
`(r₃, r₂, |βδ|)` an irreducible arc with: for every `X ⊆ R_P(βδ)` containing `r₂`, `(r₃, r₂)`
lies in the arc-set `ARC(α, αβδ, X)` (which is then nonempty), and every correct arc-set
`ARC(α, αβδ, X)` with `X ⊆ R_P(βδ)` has `r₂ ∈ X`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Lemma 2. -/
theorem isTransitiveArc_iff_exists_irreducible (hR : SubstringFree R) {r₁ r₂ β : List σ}
    (h : IsSPM R r₁ r₂ β.length) (hβ : β <+: r₂) :
    IsTransitiveArc R r₁ r₂ β.length ↔
      ∃ α γ δ η : List σ, α ≠ [] ∧ γ ≠ [] ∧ δ ≠ [] ∧ η ≠ [] ∧
        r₁ = γ ++ α ++ β ∧ r₂ = β ++ δ ++ η ∧ α ++ β ++ δ ∈ R ∧
        IsIrreducibleArc R (α ++ β ++ δ) r₂ (β ++ δ).length ∧
        ∀ X ⊆ readsWithPrefix R (β ++ δ),
          (r₂ ∈ X → (α ++ β ++ δ, r₂) ∈ arcSet R α (β ++ δ) X) ∧
          (IsCorrectArcSet R α (β ++ δ) X → r₂ ∈ X) := by
  have hβt : r₂.take β.length = β := (List.prefix_iff_eq_take.1 hβ).symm
  constructor
  · intro htr
    obtain ⟨s, ℓ', hs, hpre, hne⟩ :=
      exists_isStringArc_of_isReducible ((isTransitiveArc_iff_isReducible hR).1 htr)
    rw [List.reverse_prefix] at hpre
    have hne' : s.rdrop ℓ' ≠ r₁.rdrop β.length := fun he => hne (by rw [he])
    have hlt := lt_of_rdrop_suffix hR h hs.1 hpre hne'
    have hs1 := hs.1.lt_length_left
    have hs2 := hs.1.lt_length_right
    have hr1 := h.lt_length_left
    obtain ⟨γ, hγ⟩ := hpre
    set α := s.rdrop ℓ' with hα
    set δ := (r₂.take ℓ').drop β.length with hδ
    set η := r₂.drop ℓ' with hη
    have hγ0 : γ ≠ [] := by rintro rfl; exact hne' (by simpa using hγ)
    have htake : r₂.take ℓ' = β ++ δ := by
      rw [hδ]
      conv_lhs => rw [← List.take_append_drop β.length (r₂.take ℓ')]
      rw [List.take_take, min_eq_left hlt.le, hβt]
    have hsd : s = α ++ β ++ δ := by
      rw [List.append_assoc, ← htake, hα, hs.1.rdrop_append_take]
    have hlen : (β ++ δ).length = ℓ' := by
      rw [← htake, List.length_take, min_eq_left hs2.le]
    refine ⟨α, γ, δ, η, ?_, hγ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro he
      have := congrArg List.length he
      simp [hα, length_rdrop'] at this
      omega
    · intro he
      have h1 := congrArg List.length htake
      rw [he, List.append_nil, List.length_take, min_eq_left hs2.le] at h1
      omega
    · intro he
      have := congrArg List.length he
      simp [hη] at this
      omega
    · rw [← h.rdrop_append_take, hβt, ← hγ]
    · rw [← htake, hη, List.take_append_drop]
    · rw [← hsd]; exact hs.1.left_mem
    · rw [← hsd, hlen]; exact (isIrreducibleArc_iff_isStringArc hR).2 hs
    · intro X _
      refine ⟨fun hX => ⟨?_, ?_, ?_, hX⟩, fun hc => hc r₂ ⟨h.2.1, ?_⟩ ⟨s, ⟨hs.1.left_mem, ?_⟩, ?_⟩⟩
      · rw [← hsd]; exact hs.1.left_mem
      · exact ⟨[], by simp⟩
      · rw [← htake]; exact List.take_prefix _ _
      · rw [← htake]; exact List.take_prefix _ _
      · exact ⟨[], by simp [hsd]⟩
      · rw [hlen]; exact (isIrreducibleArc_iff_isStringArc hR).2 hs
  · rintro ⟨α, γ, δ, η, hα, -, hδ, -, hr₁, -, -, hirr, -⟩
    refine ⟨h, α ++ β ++ δ, (β ++ δ).length, hirr.1, fun he => ?_, ?_⟩
    · simp only [Prod.mk.injEq, List.length_append] at he
      exact hδ (List.eq_nil_of_length_eq_zero (by omega))
    · rw [List.append_assoc, rdrop_append_length, hr₁, rdrop_append_length]
      exact List.suffix_append _ _

/-! ### The FSG algorithm on string queries -/

/-- **String queries of the FSG algorithm.** The FSG algorithm reads its input only through four
queries on a string `ω`: the number `suff ω` of reads with suffix `ω`, the number `pref ω` of
reads with prefix `ω`, the number `substr ω` of occurrences of `ω` in the reads, and the list
`listpref ω` of identifiers (of any type `ι`) of the reads with prefix `ω`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3 (the
queries `suff(ω)`, `pref(ω)`, `substr(ω)` and `listpref(ω)`). -/
structure Queries (σ ι : Type*) where
  /-- The number of reads with suffix `ω`. -/
  suff : List σ → ℕ
  /-- The number of reads with prefix `ω`. -/
  pref : List σ → ℕ
  /-- The number of occurrences of `ω` in the reads. -/
  substr : List σ → ℕ
  /-- Identifiers of the reads with prefix `ω`. -/
  listpref : List σ → List ι

variable {ι : Type*}

-- The strings `c :: b`, for the letters `c` of `Γ`, that pass the potential-overlap test
-- `suff(cb) > 0` and `substr(cb) > suff(cb)` of Algorithm 1.
def extendPotential (Q : Queries σ ι) (Γ b : List σ) : List (List σ) :=
  (Γ.filter fun c => decide (0 < Q.suff (c :: b) ∧ Q.suff (c :: b) < Q.substr (c :: b))).map
    (· :: b)

-- `k` iterations of the outer loop of Algorithm 1 from the list `last`: `last` itself, then the
-- strings obtained from it by prepending a letter, and so on.
def potentialLevels (Q : Queries σ ι) (Γ : List σ) : ℕ → List (List σ) → List (List σ)
  | 0, _ => []
  | k + 1, last => last ++ potentialLevels Q Γ k (last.flatMap (extendPotential Q Γ))

/-- **Potential overlaps found by Algorithm 1.** The strings that the first phase of the FSG
algorithm (Algorithm 1) processes in `m` iterations, starting from the letters `c` of the alphabet
`Γ` with `suff(c) > 0` and `substr(c) > suff(c)`, and extending each processed string `β` to `cβ`
when `suff(cβ) > 0` and `substr(cβ) > suff(cβ)`. Each processed string costs one step of
`2 |Γ| + 1` queries: `pref(β)` and, for each letter `c`, `suff(cβ)` and `substr(cβ)`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Algorithm 1. -/
def potentialOverlaps (Q : Queries σ ι) (Γ : List σ) (m : ℕ) : List (List σ) :=
  potentialLevels Q Γ m (extendPotential Q Γ [])

-- The basic arc-sets `ARC(ε, β, listpref β)` output by Algorithm 1, one for each processed
-- string `β` with `pref(β) > 0`, encoded as pairs `(β, X)`.
def basicArcSets (Q : Queries σ ι) (Γ : List σ) (m : ℕ) : List (List σ × List ι) :=
  ((potentialOverlaps Q Γ m).filter fun b => decide (0 < Q.pref b)).map fun b => (b, Q.listpref b)

-- The terminal test of Algorithm 2: `substr(w) = pref(w) = suff(w) > 0`.
def isTerminal (Q : Queries σ ι) (w : List σ) : Bool :=
  decide (Q.substr w = Q.pref w ∧ Q.pref w = Q.suff w ∧ 0 < Q.suff w)

-- The arcs output for the terminal arc-sets `(α, αβ, X)` of the cluster `C` of extension `α`:
-- `(o, x, |β|)` for the identifier `o` of the read `αβ` and every `x ∈ X`.
def terminalArcs (Q : Queries σ ι) (α : List σ) (C : List (List σ × List ι)) :
    List (ι × ι × ℕ) :=
  (C.filter fun a => isTerminal Q (α ++ a.1)).flatMap fun a =>
    (Q.listpref (α ++ a.1)).flatMap fun o => a.2.map fun x => (o, x, a.1.length)

-- The set `D` of Algorithm 2: the destinations of the terminal arc-sets of the cluster.
def terminalDestinations (Q : Queries σ ι) (α : List σ) (C : List (List σ × List ι)) : List ι :=
  (C.filter fun a => isTerminal Q (α ++ a.1)).flatMap Prod.snd

-- The extended cluster `C(cα)` built from the non-terminal arc-sets `(α, αβ, X)` of `C` with
-- `suff(cαβ) > 0`: the arc-sets `(cα, cαβ, X \ D)`.
def extendCluster [DecidableEq ι] (Q : Queries σ ι) (α : List σ) (C : List (List σ × List ι))
    (c : σ) : List (List σ × List ι) :=
  (C.filter fun a => !isTerminal Q (α ++ a.1) && decide (0 < Q.suff (c :: (α ++ a.1)))).map
    fun a => (a.1, a.2.filter fun x => decide (x ∉ terminalDestinations Q α C))

-- Algorithm 2 from the cluster `C` of extension `α`, with `k` levels of fuel: output the arcs of
-- the terminal arc-sets, then process the extended clusters `C(cα)` for the letters `c` of `Γ`.
def reduceClusters [DecidableEq ι] (Q : Queries σ ι) (Γ : List σ) :
    ℕ → List σ → List (List σ × List ι) → List (ι × ι × ℕ)
  | 0, _, _ => []
  | k + 1, α, C => terminalArcs Q α C ++
      Γ.flatMap fun c => reduceClusters Q Γ k (c :: α) (extendCluster Q α C c)

-- The nonempty clusters `(α, C(α))` that Algorithm 2 processes from the cluster `C` of extension
-- `α`, in processing order.
def clusterTrace [DecidableEq ι] (Q : Queries σ ι) (Γ : List σ) :
    ℕ → List σ → List (List σ × List ι) → List (List σ × List (List σ × List ι))
  | 0, _, _ => []
  | k + 1, α, C => (if C.isEmpty then [] else [(α, C)]) ++
      Γ.flatMap fun c => clusterTrace Q Γ k (c :: α) (extendCluster Q α C c)

/-- **The FSG algorithm.** `fsg Q Γ m` runs Algorithm 1 and then Algorithm 2 of the source on the
string queries `Q`, the alphabet `Γ` and the read-length bound `m`: Algorithm 1 lists the potential
overlaps `β` and the basic arc-sets `ARC(ε, β, listpref β)` of those with `pref(β) > 0`; Algorithm
2 processes clusters `C(α)` of arc-sets `(α, αβ, X)` with a common extension `α`, starting from
`C(ε)`. In a cluster, each arc-set with `substr(αβ) = pref(αβ) = suff(αβ) > 0` (terminal) outputs
the arcs `(o, x, |β|)` from the identifier `o` of the read `αβ` to each `x ∈ X`, and `D` collects
their destinations; every other arc-set with `suff(cαβ) > 0` goes to the cluster `C(cα)` as
`(cα, cαβ, X \ D)`. The output is a list of arcs `(origin, destination, overlap length)` of read
identifiers; the stack of clusters of the source is the recursion.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Algorithms 1 and 2. -/
def fsg [DecidableEq ι] (Q : Queries σ ι) (Γ : List σ) (m : ℕ) : List (ι × ι × ℕ) :=
  reduceClusters Q Γ m [] (basicArcSets Q Γ m)

/-- **Clusters processed by the FSG algorithm.** The nonempty clusters `(α, C(α))` that the FSG
algorithm `fsg Q Γ m` processes, in processing order; each arc-set `(α, αβ, X)` of `C(α)` is
stored as the pair `(β, X)`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3
(clusters `C(α)` of Algorithm 2). -/
def fsgClusters [DecidableEq ι] (Q : Queries σ ι) (Γ : List σ) (m : ℕ) :
    List (List σ × List (List σ × List ι)) :=
  clusterTrace Q Γ m [] (basicArcSets Q Γ m)

/-- **Faithful string queries.** The queries `Q` answer for the list of reads `rs`, with read
identifiers decoded by `dec`: on every nonempty string `ω`, `suff`, `pref` and `substr` count the
reads with suffix `ω`, the reads with prefix `ω` and the occurrences of `ω` in the reads (the
offsets `StringMatching.occurrences ω r` of each read `r`), the
identifiers in `listpref ω` decode, without repetition, to the reads with prefix `ω`, and
identifiers returned by two queries that decode to the same read are equal.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3 (the
queries `suff(ω)`, `pref(ω)`, `substr(ω)` and `listpref(ω)`). -/
structure IsFaithful [DecidableEq σ] (Q : Queries σ ι) (rs : List (List σ)) (dec : ι → List σ) :
    Prop where
  suff : ∀ ω : List σ, ω ≠ [] → Q.suff ω = rs.countP fun r => decide (ω <:+ r)
  pref : ∀ ω : List σ, ω ≠ [] → Q.pref ω = rs.countP fun r => decide (ω <+: r)
  substr : ∀ ω : List σ, ω ≠ [] → Q.substr ω = (rs.map fun r => (occurrences ω r).length).sum
  listpref : ∀ ω : List σ, ω ≠ [] →
    ((Q.listpref ω).map dec).Perm (rs.filter fun r => decide (ω <+: r))
  inj : ∀ (ω ω' : List σ) (i j : ι), ω ≠ [] → ω' ≠ [] → i ∈ Q.listpref ω → j ∈ Q.listpref ω' →
    dec i = dec j → i = j

section Correctness

variable [DecidableEq σ] {Q : Queries σ ι} {rs : List (List σ)}
  {dec : ι → List σ} {Γ : List σ}

private structure Hyp (Q : Queries σ ι) (rs : List (List σ)) (dec : ι → List σ)
    (R : Set (List σ)) : Prop where
  faithful : IsFaithful Q rs dec
  mem : ∀ r, r ∈ R ↔ r ∈ rs
  free : SubstringFree R
  nodup : rs.Nodup

private theorem countP_eq_one {β : Type*} [DecidableEq β] {l : List β} {k : β} (hl : l.Nodup)
    (hk : k ∈ l) : l.countP (fun x => decide (x = k)) = 1 := by
  induction l with
  | nil => simp at hk
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons]
    by_cases hak : a = k
    · subst hak
      rw [List.countP_eq_zero.2 fun x hx h => hl.1 (by simpa using (of_decide_eq_true h) ▸ hx)]
      simp
    · have hk' : k ∈ l := by
        rcases List.mem_cons.1 hk with h | h
        · exact absurd h.symm hak
        · exact h
      rw [ih hl.2 hk']
      simp [hak]

private theorem sum_pos_iff (l : List ℕ) : 0 < l.sum ↔ ∃ x ∈ l, 0 < x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.mem_cons, exists_eq_or_imp, ← ih]
    constructor
    · intro h
      by_cases ha : 0 < a
      · exact .inl ha
      · exact .inr (by omega)
    · rintro (h | h) <;> omega

-- The occurrences of `ω` in `r` that end before the end of `r`.
private def innerOcc (ω r : List σ) : ℕ :=
  (List.range (r.length + 1)).countP fun i => decide (ω <+: r.drop i ∧ i + ω.length ≠ r.length)

-- The number of occurrences of `ω` in `r` counts the positions `i ≤ |r|` at which `ω` occurs.
private theorem length_occurrences (ω r : List σ) :
    (occurrences ω r).length =
      (List.range (r.length + 1)).countP fun i => decide (ω <+: r.drop i) := by
  rw [List.countP_eq_length_filter]
  unfold occurrences
  congr 1
  refine List.filter_congr fun i hi => ?_
  have hi' : i ≤ r.length := Nat.lt_succ_iff.1 (List.mem_range.1 hi)
  simp [Cslib.Algorithms.Lean.StringMatching.matchAt_iff, hi']

private theorem occurrences_eq (ω r : List σ) :
    (occurrences ω r).length = (if ω <:+ r then 1 else 0) + innerOcc ω r := by
  rw [length_occurrences]
  unfold innerOcc
  rw [List.countP_eq_length_filter, List.length_eq_countP_add_countP
    (fun i => decide (i + ω.length = r.length)), List.countP_filter, List.countP_filter]
  congr 1
  · have hiff : ∀ i ∈ List.range (r.length + 1),
        (decide (i + ω.length = r.length) && decide (ω <+: r.drop i)) =
          (decide (i = r.length - ω.length) && decide (ω <:+ r)) := by
      intro i hi
      have hi' := List.mem_range.1 hi
      apply Bool.eq_iff_iff.2
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨he, hp⟩
        refine ⟨by omega, ?_⟩
        have hl : ω.length = (r.drop i).length := by simp; omega
        rw [hp.eq_of_length hl]
        exact List.drop_suffix _ _
      · rintro ⟨he, hs⟩
        have hle := hs.length_le
        refine ⟨by omega, ?_⟩
        rw [he, ← List.suffix_iff_eq_drop.1 hs]
    rw [List.countP_congr (q := fun i => decide (i = r.length - ω.length) && decide (ω <:+ r))
      (fun i hi => by rw [hiff i hi])]
    by_cases hs : ω <:+ r
    · have hle := hs.length_le
      simp only [hs, decide_true, Bool.and_true, ite_true]
      exact countP_eq_one List.nodup_range (List.mem_range.2 (by omega))
    · simp [hs]
  · apply List.countP_congr
    intro i _
    simp [and_comm]

private theorem innerOcc_pos (ω r : List σ) :
    0 < innerOcc ω r ↔ ∃ g d, d ≠ [] ∧ r = g ++ ω ++ d := by
  unfold innerOcc
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [decide_eq_true_eq] at h
    obtain ⟨⟨d, hd⟩, hne⟩ := h
    have hi' := List.mem_range.1 hi
    have hl := congrArg List.length hd
    simp only [List.length_append, List.length_drop] at hl
    refine ⟨r.take i, d, fun h0 => ?_, ?_⟩
    · subst h0
      simp at hl
      omega
    · rw [List.append_assoc, hd, List.take_append_drop]
  · rintro ⟨g, d, hd, rfl⟩
    refine ⟨g.length, List.mem_range.2 ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · simp only [decide_eq_true_eq, List.append_assoc, List.drop_left, List.length_append]
      refine ⟨List.prefix_append _ _, fun h => hd (List.eq_nil_of_length_eq_zero (by omega))⟩

private theorem substr_eq (hQ : IsFaithful Q rs dec) {ω : List σ} (hω : ω ≠ []) :
    Q.substr ω = Q.suff ω + (rs.map (innerOcc ω)).sum := by
  rw [hQ.substr ω hω, hQ.suff ω hω]
  clear hQ
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, occurrences_eq ω r]
    by_cases h : ω <:+ r <;> simp [h] <;> omega

variable {R : Set (List σ)}

private theorem suff_pos (H : Hyp Q rs dec R) {ω : List σ} (hω : ω ≠ []) :
    0 < Q.suff ω ↔ ∃ r ∈ R, ω <:+ r := by
  rw [H.faithful.suff ω hω, List.countP_pos_iff]
  simp only [decide_eq_true_eq, H.mem]

private theorem pref_pos (H : Hyp Q rs dec R) {ω : List σ} (hω : ω ≠ []) :
    0 < Q.pref ω ↔ ∃ r ∈ R, ω <+: r := by
  rw [H.faithful.pref ω hω, List.countP_pos_iff]
  simp only [decide_eq_true_eq, H.mem]

private theorem suff_lt_substr (H : Hyp Q rs dec R) {ω : List σ} (hω : ω ≠ []) :
    Q.suff ω < Q.substr ω ↔ ∃ r ∈ R, ∃ g d, d ≠ [] ∧ r = g ++ ω ++ d := by
  rw [substr_eq H.faithful hω]
  have : Q.suff ω < Q.suff ω + (rs.map (innerOcc ω)).sum ↔ 0 < (rs.map (innerOcc ω)).sum := by
    omega
  rw [this, sum_pos_iff]
  simp only [List.mem_map, exists_exists_and_eq_and, innerOcc_pos, H.mem]

private theorem isTerminal_iff (H : Hyp Q rs dec R) {w : List σ} (hw : w ≠ []) :
    isTerminal Q w = true ↔ w ∈ rs := by
  unfold isTerminal
  rw [decide_eq_true_iff, substr_eq H.faithful hw]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨r, hr, hpre⟩ := (pref_pos H hw).1 (by omega)
    have h0 : (rs.map (innerOcc w)).sum = 0 := by omega
    by_contra hnot
    have hlt : w.length < r.length := by
      refine lt_of_le_of_ne hpre.length_le fun he => hnot ?_
      rw [hpre.eq_of_length he]
      exact (H.mem r).1 hr
    obtain ⟨d, hd⟩ := hpre
    have hpos : 0 < innerOcc w r := (innerOcc_pos w r).2 ⟨[], d, fun h => by
      subst h; rw [List.append_nil] at hd; subst hd; omega, by rw [List.nil_append, hd]⟩
    have := (sum_pos_iff _).2 ⟨_, List.mem_map.2 ⟨r, (H.mem r).1 hr, rfl⟩, hpos⟩
    omega
  · intro hw'
    have hwR := (H.mem w).2 hw'
    have hsuff : Q.suff w = 1 := by
      rw [H.faithful.suff w hw, List.countP_congr (q := fun r => decide (r = w)) ?_]
      · exact countP_eq_one H.nodup hw'
      · intro r hr
        simp only [decide_eq_true_eq]
        exact ⟨fun h => (H.free w hwR r ((H.mem r).2 hr) h.isInfix).symm,
          fun h => h ▸ List.suffix_refl _⟩
    have hpref : Q.pref w = 1 := by
      rw [H.faithful.pref w hw, List.countP_congr (q := fun r => decide (r = w)) ?_]
      · exact countP_eq_one H.nodup hw'
      · intro r hr
        simp only [decide_eq_true_eq]
        exact ⟨fun h => (H.free w hwR r ((H.mem r).2 hr) h.isInfix).symm,
          fun h => h ▸ List.prefix_refl _⟩
    have hinner : (rs.map (innerOcc w)).sum = 0 := by
      by_contra hne
      obtain ⟨_, hx, hpos⟩ := (sum_pos_iff _).1 (Nat.pos_of_ne_zero hne)
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      obtain ⟨g, d, hd, rfl⟩ := (innerOcc_pos w _).1 hpos
      have := H.free w hwR _ ((H.mem _).2 hr) ⟨g, d, rfl⟩
      have hl := congrArg List.length this
      simp only [List.length_append] at hl
      exact hd (List.eq_nil_of_length_eq_zero (by omega))
    omega

private theorem mem_of_mem_listpref (H : Hyp Q rs dec R) {ω : List σ} (hω : ω ≠ []) {i : ι}
    (hi : i ∈ Q.listpref ω) : dec i ∈ rs ∧ ω <+: dec i := by
  have := (H.faithful.listpref ω hω).subset (List.mem_map_of_mem hi)
  simpa using this

private theorem exists_mem_listpref (H : Hyp Q rs dec R) {ω r : List σ} (hω : ω ≠ [])
    (hr : r ∈ rs) (hpre : ω <+: r) : ∃ i ∈ Q.listpref ω, dec i = r := by
  have := (H.faithful.listpref ω hω).symm.subset (List.mem_filter.2 ⟨hr, by simpa using hpre⟩)
  simpa using this

private theorem nodup_listpref (H : Hyp Q rs dec R) {ω : List σ} (hω : ω ≠ []) :
    (Q.listpref ω).Nodup :=
  List.Nodup.of_map dec ((H.faithful.listpref ω hω).nodup_iff.2 (H.nodup.filter _))

private theorem listpref_read (H : Hyp Q rs dec R) {w : List σ} (hw : w ≠ []) (hw' : w ∈ rs) :
    ∃ o, Q.listpref w = [o] ∧ dec o = w := by
  have hwR := (H.mem w).2 hw'
  have hf : (rs.filter fun r => decide (w <+: r)).Perm [w] := by
    refine (List.perm_ext_iff_of_nodup (H.nodup.filter _) (List.nodup_singleton w)).2 fun r => ?_
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
    exact ⟨fun ⟨hr, h⟩ => (H.free w hwR r ((H.mem r).2 hr) h.isInfix).symm,
      fun h => by subst h; exact ⟨hw', List.prefix_refl _⟩⟩
  have hp := (H.faithful.listpref w hw).trans hf
  have hl := hp.length_eq
  rw [List.length_map, List.length_singleton] at hl
  obtain ⟨o, ho⟩ := List.length_eq_one_iff.1 hl
  rw [ho] at hp
  exact ⟨o, ho, by simpa using hp⟩

/-! ### Potential overlaps -/

private theorem test_iff (H : Hyp Q rs dec R) {ω : List σ} (hω : ω ≠ []) :
    (0 < Q.suff ω ∧ Q.suff ω < Q.substr ω) ↔ IsPotentialOverlap R ω := by
  rw [suff_pos H hω, suff_lt_substr H hω]
  constructor
  · rintro ⟨⟨r, hr, a, rfl⟩, ⟨r', hr', g, d, hd, rfl⟩⟩
    refine ⟨hω, ⟨a ++ ω, hr, a, fun ha => ?_, rfl⟩, ⟨_, hr', g, d, hd, rfl⟩⟩
    subst ha
    have := H.free ω (by simpa using hr) _ hr' ⟨g, d, by simp⟩
    have hl := congrArg List.length this
    simp only [List.length_append] at hl
    exact hd (List.eq_nil_of_length_eq_zero (by omega))
  · rintro ⟨-, ⟨r, hr, a, -, rfl⟩, ⟨r', hr', g, d, hd, rfl⟩⟩
    exact ⟨⟨_, hr, a, rfl⟩, ⟨_, hr', g, d, hd, rfl⟩⟩

omit [DecidableEq σ] in
private theorem isPotentialOverlap_tail {c : σ} {b : List σ} (h : IsPotentialOverlap R (c :: b))
    (hb : b ≠ []) : IsPotentialOverlap R b := by
  obtain ⟨-, ⟨r, hr, a, -, rfl⟩, ⟨r', hr', g, d, hd, rfl⟩⟩ := h
  exact ⟨hb, ⟨_, hr, a ++ [c], by simp, by simp⟩, ⟨_, hr', g ++ [c], d, hd, by simp⟩⟩

private theorem isPotentialOverlap_length (H : Hyp Q rs dec R) {m : ℕ}
    (hm : ∀ r ∈ rs, r.length ≤ m) {β : List σ} (h : IsPotentialOverlap R β) :
    1 ≤ β.length ∧ β.length < m := by
  obtain ⟨hβ, ⟨r, hr, a, ha, rfl⟩, -⟩ := h
  have h1 := hm _ ((H.mem _).1 hr)
  have h2 := List.length_pos_iff.2 ha
  have h3 := List.length_pos_iff.2 hβ
  simp only [List.length_append] at h1
  omega

private theorem mem_alphabet {Γ : List σ} (H : Hyp Q rs dec R) (hΓ : ∀ r ∈ rs, ∀ c ∈ r, c ∈ Γ)
    {β : List σ} (h : IsPotentialOverlap R β) : ∀ c ∈ β, c ∈ Γ := by
  obtain ⟨-, ⟨r, hr, a, -, rfl⟩, -⟩ := h
  exact fun c hc => hΓ _ ((H.mem _).1 hr) c (List.mem_append_right _ hc)

omit [DecidableEq σ] in
private theorem not_mem_of_isPotentialOverlap (hR : SubstringFree R) {β : List σ}
    (h : IsPotentialOverlap R β) : β ∉ R := by
  obtain ⟨-, ⟨r, hr, a, ha, rfl⟩, -⟩ := h
  intro hβ
  have := hR β hβ _ hr (List.suffix_append _ _).isInfix
  have hl := congrArg List.length this
  simp only [List.length_append] at hl
  exact ha (List.eq_nil_of_length_eq_zero (by omega))

private theorem extendPotential_spec (H : Hyp Q rs dec R) (hΓ : ∀ r ∈ rs, ∀ c ∈ r, c ∈ Γ)
    (hΓnd : Γ.Nodup) (b : List σ) :
    (extendPotential Q Γ b).Nodup ∧
      ∀ x, x ∈ extendPotential Q Γ b ↔ IsPotentialOverlap R x ∧ ∃ c, x = c :: b := by
  refine ⟨(hΓnd.filter _).map fun c c' h => by simpa using h, fun x => ?_⟩
  unfold extendPotential
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨-, ht⟩, rfl⟩
    exact ⟨(test_iff H (List.cons_ne_nil c b)).1 ht, c, rfl⟩
  · rintro ⟨hx, c, rfl⟩
    exact ⟨c, ⟨mem_alphabet H hΓ hx c (List.mem_cons_self ..),
      (test_iff H (List.cons_ne_nil c b)).2 hx⟩, rfl⟩

private theorem potentialLevels_spec (H : Hyp Q rs dec R) (hΓ : ∀ r ∈ rs, ∀ c ∈ r, c ∈ Γ)
    (hΓnd : Γ.Nodup) (k : ℕ) {j : ℕ} (hj : 1 ≤ j) {last : List (List σ)} (hnd : last.Nodup)
    (hlast : ∀ b, b ∈ last ↔ IsPotentialOverlap R b ∧ b.length = j) :
    (potentialLevels Q Γ k last).Nodup ∧ ∀ x, x ∈ potentialLevels Q Γ k last ↔
      IsPotentialOverlap R x ∧ j ≤ x.length ∧ x.length < j + k := by
  induction k generalizing j last with
  | zero => simp [potentialLevels]
  | succ k ih =>
    have hnext : (last.flatMap (extendPotential Q Γ)).Nodup ∧
        ∀ x, x ∈ last.flatMap (extendPotential Q Γ) ↔
          IsPotentialOverlap R x ∧ x.length = j + 1 := by
      have hspec : ∀ b ∈ last, (extendPotential Q Γ b).Nodup ∧ ∀ x,
          x ∈ extendPotential Q Γ b ↔ IsPotentialOverlap R x ∧ ∃ c, x = c :: b :=
        fun b _ => extendPotential_spec H hΓ hΓnd b
      refine ⟨List.nodup_flatMap.2 ⟨fun b hb => (hspec b hb).1, ?_⟩, fun x => ?_⟩
      · refine hnd.pairwise_of_forall_ne fun b hb b' hb' hne => ?_
        refine List.disjoint_left.2 fun x hx hx' => hne ?_
        obtain ⟨-, c, rfl⟩ := ((hspec b hb).2 x).1 hx
        obtain ⟨-, c', he⟩ := ((hspec b' hb').2 _).1 hx'
        exact (List.cons_eq_cons.1 he).2
      · rw [List.mem_flatMap]
        constructor
        · rintro ⟨b, hb, hx⟩
          obtain ⟨hx, c, rfl⟩ := ((hspec b hb).2 x).1 hx
          exact ⟨hx, by simp [((hlast b).1 hb).2]⟩
        · rintro ⟨hx, hl⟩
          obtain ⟨c, b, rfl⟩ := List.exists_cons_of_ne_nil hx.1
          have hb : b ≠ [] := by
            rintro rfl
            simp at hl
            omega
          have hbl : b ∈ last := (hlast b).2 ⟨isPotentialOverlap_tail hx hb, by simpa using hl⟩
          exact ⟨b, hbl, ((hspec b hbl).2 _).2 ⟨hx, c, rfl⟩⟩
    obtain ⟨hnd', hmem'⟩ := ih (by omega) hnext.1 hnext.2
    refine ⟨List.nodup_append.2 ⟨hnd, hnd', fun a ha b hb hab => ?_⟩, fun x => ?_⟩
    · subst hab
      have := ((hlast a).1 ha).2
      have := ((hmem' a).1 hb).2.1
      omega
    · simp only [potentialLevels, List.mem_append, hlast, hmem']
      constructor
      · rintro (⟨hx, hl⟩ | ⟨hx, hl, hl'⟩) <;> exact ⟨hx, by omega, by omega⟩
      · rintro ⟨hx, hl, hl'⟩
        by_cases h : x.length = j
        · exact .inl ⟨hx, h⟩
        · exact .inr ⟨hx, by omega, by omega⟩

private theorem potentialOverlaps_spec (H : Hyp Q rs dec R) (hΓ : ∀ r ∈ rs, ∀ c ∈ r, c ∈ Γ)
    (hΓnd : Γ.Nodup) {m : ℕ} (hm : ∀ r ∈ rs, r.length ≤ m) :
    (potentialOverlaps Q Γ m).Nodup ∧
      ∀ x, x ∈ potentialOverlaps Q Γ m ↔ IsPotentialOverlap R x := by
  obtain ⟨h1, h2⟩ := extendPotential_spec H hΓ hΓnd []
  have hone : ∀ b, b ∈ extendPotential Q Γ [] ↔ IsPotentialOverlap R b ∧ b.length = 1 := by
    intro b
    rw [h2]
    constructor
    · rintro ⟨hb, c, rfl⟩
      exact ⟨hb, rfl⟩
    · rintro ⟨hb, hl⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hl
      exact ⟨hb, c, rfl⟩
  obtain ⟨hnd, hmem⟩ := potentialLevels_spec H hΓ hΓnd m le_rfl h1 hone
  refine ⟨hnd, fun x => (hmem x).trans ⟨fun h => h.1, fun h => ?_⟩⟩
  have := isPotentialOverlap_length H hm h
  exact ⟨h, this.1, by omega⟩

end Correctness

-- The reads that receive an irreducible arc whose left extension is exactly `α`.
private def recv (R : Set (List σ)) (α : List σ) : Set (List σ) :=
  {t | ∃ β, α ++ β ∈ R ∧ IsIrreducibleArc R (α ++ β) t β.length}

-- An arc is transitive exactly when its destination receives an irreducible arc whose left
-- extension is a proper suffix of the arc's left extension.
private theorem isTransitiveArc_iff_recv {R : Set (List σ)} (hR : SubstringFree R)
    {r t : List σ} {ℓ : ℕ} (h : IsSPM R r t ℓ) :
    IsTransitiveArc R r t ℓ ↔ ∃ α', α' <:+ r.rdrop ℓ ∧ α' ≠ r.rdrop ℓ ∧ t ∈ recv R α' := by
  constructor
  · intro htr
    obtain ⟨s, ℓ', hs, hpre, hne⟩ :=
      exists_isStringArc_of_isReducible ((isTransitiveArc_iff_isReducible hR).1 htr)
    rw [List.reverse_prefix] at hpre
    refine ⟨s.rdrop ℓ', hpre, fun he => hne (by rw [he]), t.take ℓ', ?_, ?_⟩
    · rw [hs.1.rdrop_append_take]
      exact hs.1.left_mem
    · rw [hs.1.rdrop_append_take, List.length_take, min_eq_left hs.1.lt_length_right.le]
      exact (isIrreducibleArc_iff_isStringArc hR).2 hs
  · rintro ⟨α', hsuf, hne, β, -, hirr⟩
    refine ⟨h, α' ++ β, β.length, hirr.1, fun he => hne ?_, ?_⟩
    · simp only [Prod.mk.injEq] at he
      rw [← rdrop_append_length α' β, he.1, he.2]
    · rw [rdrop_append_length]
      exact hsuf

private theorem not_mem_recv_of_isIrreducibleArc {R : Set (List σ)} (hR : SubstringFree R)
    {r t : List σ} {ℓ : ℕ} (h : IsIrreducibleArc R r t ℓ) {α' : List σ}
    (hsuf : α' <:+ r.rdrop ℓ) (hne : α' ≠ r.rdrop ℓ) : t ∉ recv R α' :=
  fun ht => h.2 ((isTransitiveArc_iff_recv hR h.1).2 ⟨α', hsuf, hne, ht⟩)

private theorem exists_cons_suffix {α l : List σ} (h : α <:+ l) (hne : α ≠ l) :
    ∃ c, c :: α <:+ l := by
  obtain ⟨u, rfl⟩ := h
  have hu : u ≠ [] := by rintro rfl; exact hne rfl
  refine ⟨u.getLast hu, u.dropLast, ?_⟩
  conv_rhs => rw [← List.dropLast_append_getLast hu]
  simp

private theorem eq_of_cons_suffix {α l : List σ} {c c' : σ} (h : c :: α <:+ l)
    (h' : c' :: α <:+ l) : c = c' := by
  rw [List.suffix_iff_eq_drop] at h h'
  simp only [List.length_cons] at h h'
  exact (List.cons_eq_cons.1 (h.trans h'.symm)).1

/-- **Arc in a cluster.** `arcInCluster dec r t ℓ (α, C)` holds when the arc `(r, t, ℓ)` belongs to
an arc-set `(α, αβ, X)` of the cluster `C` of extension `α`, stored as the pair `(β, X)`: the
overlap `β` has length `ℓ` and is a prefix of `t`, the string `αβ` is a suffix of `r`, and an
identifier of `X` decodes to `t` under `dec`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Definition 1 (arcs of an arc-set) and the clusters `C(α)` of Algorithm 2. -/
def arcInCluster [DecidableEq σ] (dec : ι → List σ) (r t : List σ) (ℓ : ℕ)
    (p : List σ × List (List σ × List ι)) : Bool :=
  p.2.any fun a => decide (a.1.length = ℓ ∧ a.1 <+: t ∧ p.1 ++ a.1 <:+ r) &&
    a.2.any fun i => decide (dec i = t)

section Reduction

variable [DecidableEq σ] [DecidableEq ι] {Q : Queries σ ι} {rs : List (List σ)}
  {dec : ι → List σ} {Γ : List σ} {R : Set (List σ)}

-- The invariant of a cluster `C` of extension `α` processed by Algorithm 2.
private def Good (Q : Queries σ ι) (dec : ι → List σ) (R : Set (List σ)) (α : List σ)
    (C : List (List σ × List ι)) : Prop :=
  (C.map Prod.fst).Nodup ∧
  (∀ a ∈ C, IsPotentialOverlap R a.1 ∧ (∃ t ∈ R, a.1 <+: t) ∧ ∃ r ∈ R, α ++ a.1 <:+ r) ∧
  (∀ β, IsPotentialOverlap R β → (∃ t ∈ R, β <+: t) → (∃ r ∈ R, α ++ β <:+ r) →
    ∃ X, (β, X) ∈ C) ∧
  (∀ a ∈ C, a.2.Nodup ∧ ∀ i, i ∈ a.2 ↔
    i ∈ Q.listpref a.1 ∧ ∀ α', α' <:+ α → α' ≠ α → dec i ∉ recv R α')

omit [DecidableEq ι] in
private theorem isIrreducibleArc_of_cond (H : Hyp Q rs dec R) {α β t : List σ}
    (hβ : IsPotentialOverlap R β) (hw : α ++ β ∈ rs) (ht : t ∈ rs) (hpre : β <+: t)
    (hcond : ∀ α', α' <:+ α → α' ≠ α → t ∉ recv R α') :
    IsIrreducibleArc R (α ++ β) t β.length := by
  have hα : α ≠ [] := by
    rintro rfl
    exact not_mem_of_isPotentialOverlap H.free hβ ((H.mem _).2 (by simpa using hw))
  have h1 := List.length_pos_iff.2 hβ.1
  have h2 := List.length_pos_iff.2 hα
  have h3 : β.length < t.length := by
    refine lt_of_le_of_ne hpre.length_le fun he => ?_
    exact not_mem_of_isPotentialOverlap H.free hβ ((H.mem _).2 (hpre.eq_of_length he ▸ ht))
  have hspm : IsSPM R (α ++ β) t β.length := by
    refine ⟨(H.mem _).2 hw, (H.mem _).2 ht, h1, lt_min (by simp; omega) h3, ?_⟩
    rw [List.rtake, List.length_append, Nat.add_sub_cancel, List.drop_left,
      ← List.prefix_iff_eq_take.1 hpre]
  refine ⟨hspm, fun htr => ?_⟩
  obtain ⟨α', hsuf, hne, hrecv⟩ := (isTransitiveArc_iff_recv H.free hspm).1 htr
  rw [rdrop_append_length] at hsuf hne
  exact hcond α' hsuf hne hrecv

omit [DecidableEq ι] in
private theorem good_root (H : Hyp Q rs dec R) (hΓ : ∀ r ∈ rs, ∀ c ∈ r, c ∈ Γ)
    (hΓnd : Γ.Nodup) {m : ℕ} (hm : ∀ r ∈ rs, r.length ≤ m) :
    Good Q dec R [] (basicArcSets Q Γ m) := by
  obtain ⟨hnd, hmem⟩ := potentialOverlaps_spec H hΓ hΓnd hm
  unfold basicArcSets
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def] using hnd.filter _
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hb, hp⟩ := List.mem_filter.1 hb
    have hpo := (hmem b).1 hb
    refine ⟨hpo, (pref_pos H hpo.1).1 (by simpa using hp), ?_⟩
    obtain ⟨-, ⟨r, hr, a, -, rfl⟩, -⟩ := hpo
    exact ⟨_, hr, by simp⟩
  · intro β hβ ht _
    refine ⟨Q.listpref β, List.mem_map.2 ⟨β, List.mem_filter.2 ⟨(hmem β).2 hβ, ?_⟩, rfl⟩⟩
    simpa using (pref_pos H hβ.1).2 ht
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hb, -⟩ := List.mem_filter.1 hb
    refine ⟨nodup_listpref H ((hmem b).1 hb).1, fun i => ⟨fun hi => ⟨hi, ?_⟩, fun h => h.1⟩⟩
    intro α' h1 h2
    exact absurd (List.suffix_nil.1 h1) h2

omit [DecidableEq ι] in
private theorem mem_terminalDestinations_iff (H : Hyp Q rs dec R) {α : List σ}
    {C : List (List σ × List ι)} (hg : Good Q dec R α C) {ω : List σ} (hω : ω ≠ []) {i : ι}
    (hi : i ∈ Q.listpref ω) : i ∈ terminalDestinations Q α C ↔ dec i ∈ recv R α := by
  unfold terminalDestinations
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hia⟩
    obtain ⟨haC, hterm⟩ := List.mem_filter.1 ha
    obtain ⟨hpo, -, -⟩ := hg.2.1 a haC
    have hw : α ++ a.1 ∈ rs := (isTerminal_iff H (by simp [hpo.1])).1 hterm
    obtain ⟨hil, hcond⟩ := ((hg.2.2.2 a haC).2 i).1 hia
    obtain ⟨hdr, hpre⟩ := mem_of_mem_listpref H hpo.1 hil
    exact ⟨a.1, (H.mem _).2 hw, isIrreducibleArc_of_cond H hpo hw hdr hpre hcond⟩
  · rintro ⟨β, hmem, hirr⟩
    have hspm := hirr.1
    have hℓ := hspm.lt_length_right
    have hβt : β = (dec i).take β.length := by
      rw [← hspm.rtake_eq, List.rtake, List.length_append, Nat.add_sub_cancel, List.drop_left]
    have hβne : β ≠ [] := List.length_pos_iff.1 hspm.2.2.1
    have hpo : IsPotentialOverlap R β :=
      isPotentialOverlap_of_suffix hspm hβne (hβt ▸ List.suffix_refl _)
    have hpre : β <+: dec i := by rw [hβt]; exact List.take_prefix _ _
    obtain ⟨X, hX⟩ := hg.2.2.1 β hpo ⟨_, hspm.2.1, hpre⟩ ⟨_, hmem, List.suffix_refl _⟩
    have hdr : dec i ∈ rs := (H.mem _).1 hspm.2.1
    refine ⟨(β, X), List.mem_filter.2 ⟨hX, (isTerminal_iff H (by simp [hβne])).2
      ((H.mem _).1 hmem)⟩, ?_⟩
    obtain ⟨j, hj, hji⟩ := exists_mem_listpref H hβne hdr hpre
    have hij : j = i := H.faithful.inj β ω j i hβne hω hj hi hji
    subst hij
    refine ((hg.2.2.2 _ hX).2 j).2 ⟨hj, fun α' h1 h2 => ?_⟩
    rw [← hji]
    exact not_mem_recv_of_isIrreducibleArc H.free hirr (by rwa [rdrop_append_length])
      (by rwa [rdrop_append_length])

private theorem good_child (H : Hyp Q rs dec R) {α : List σ} {C : List (List σ × List ι)}
    (hg : Good Q dec R α C) (c : σ) : Good Q dec R (c :: α) (extendCluster Q α C c) := by
  unfold extendCluster
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def] using (List.filter_sublist.map Prod.fst).nodup hg.1
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨haC, hp⟩ := List.mem_filter.1 ha
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp
    obtain ⟨hpo, ht, -⟩ := hg.2.1 a haC
    exact ⟨hpo, ht, (suff_pos H (List.cons_ne_nil _ _)).1 hp.2⟩
  · intro β hβ ht hr
    obtain ⟨r, hr, hsuf⟩ := hr
    have hsuf' : α ++ β <:+ r := (List.suffix_cons c _).trans hsuf
    obtain ⟨X, hX⟩ := hg.2.2.1 β hβ ht ⟨r, hr, hsuf'⟩
    refine ⟨_, List.mem_map.2 ⟨(β, X), List.mem_filter.2 ⟨hX, ?_⟩, rfl⟩⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨?_, (suff_pos H (List.cons_ne_nil _ _)).2 ⟨r, hr, hsuf⟩⟩
    by_contra hterm
    rw [Bool.not_eq_false] at hterm
    have hw := (isTerminal_iff H (by simp [hβ.1])).1 hterm
    have := H.free _ ((H.mem _).2 hw) r hr hsuf'.isInfix
    have hl := hsuf.length_le
    rw [← this] at hl
    simp only [List.length_append, List.length_cons] at hl
    omega
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨haC, -⟩ := List.mem_filter.1 ha
    obtain ⟨hnd, hiff⟩ := hg.2.2.2 a haC
    obtain ⟨hpo, -, -⟩ := hg.2.1 a haC
    refine ⟨hnd.filter _, fun i => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq, hiff]
    constructor
    · rintro ⟨⟨hil, hcond⟩, hnD⟩
      refine ⟨hil, fun α' h1 h2 => ?_⟩
      rcases List.suffix_cons_iff.1 h1 with h | h
      · exact absurd h h2
      · by_cases hα : α' = α
        · subst hα
          exact fun hr => hnD ((mem_terminalDestinations_iff H hg hpo.1 hil).2 hr)
        · exact hcond α' h hα
    · rintro ⟨hil, hcond⟩
      refine ⟨⟨hil, fun α' h1 h2 => hcond α' (h1.trans (List.suffix_cons c α)) fun he => ?_⟩,
        fun hD => ?_⟩
      · subst he
        have := h1.length_le
        simp only [List.length_cons] at this
        omega
      · exact hcond α (List.suffix_cons c α) (by simp)
          ((mem_terminalDestinations_iff H hg hpo.1 hil).1 hD)

omit [DecidableEq ι] in
private theorem terminalArcs_spec (H : Hyp Q rs dec R) {α : List σ} {C : List (List σ × List ι)}
    (hg : Good Q dec R α C) :
    ((terminalArcs Q α C).map fun e => (dec e.1, dec e.2.1, e.2.2)) =
      (C.filter fun a => isTerminal Q (α ++ a.1)).flatMap fun a =>
        a.2.map fun x => (α ++ a.1, dec x, a.1.length) := by
  unfold terminalArcs
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro a ha
  obtain ⟨haC, hterm⟩ := List.mem_filter.1 ha
  obtain ⟨hpo, -, -⟩ := hg.2.1 a haC
  have hne : α ++ a.1 ≠ [] := by simp [hpo.1]
  obtain ⟨o, ho, hdo⟩ := listpref_read H hne ((isTerminal_iff H hne).1 hterm)
  rw [ho]
  simp [hdo]

omit [DecidableEq ι] in
private theorem terminal_props (H : Hyp Q rs dec R) {α : List σ} {C : List (List σ × List ι)}
    (hg : Good Q dec R α C) :
    ((terminalArcs Q α C).map fun e => (dec e.1, dec e.2.1, e.2.2)).Nodup ∧
    (∀ e ∈ (terminalArcs Q α C).map (fun e => (dec e.1, dec e.2.1, e.2.2)),
      IsIrreducibleArc R e.1 e.2.1 e.2.2 ∧ e.1.rdrop e.2.2 = α) ∧
    ∀ r t ℓ, IsIrreducibleArc R r t ℓ → r.rdrop ℓ = α →
      (r, t, ℓ) ∈ (terminalArcs Q α C).map (fun e => (dec e.1, dec e.2.1, e.2.2)) := by
  rw [terminalArcs_spec H hg]
  have hCnd : C.Nodup := List.Nodup.of_map Prod.fst hg.1
  refine ⟨?_, ?_, ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨haC, -⟩ := List.mem_filter.1 ha
      obtain ⟨hpo, -, -⟩ := hg.2.1 a haC
      obtain ⟨hnd, hiff⟩ := hg.2.2.2 a haC
      refine hnd.map_on fun x hx y hy hxy => ?_
      simp only [Prod.mk.injEq, true_and] at hxy
      exact H.faithful.inj a.1 a.1 x y hpo.1 hpo.1 ((hiff x).1 hx).1 ((hiff y).1 hy).1 hxy.1
    · refine (hCnd.filter _).pairwise_of_forall_ne fun a ha b hb hab => ?_
      refine List.disjoint_left.2 fun e he he' => hab ?_
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
      obtain ⟨y, -, hy⟩ := List.mem_map.1 he'
      simp only [Prod.mk.injEq, List.append_cancel_left_eq] at hy
      exact List.inj_on_of_nodup_map hg.1 (List.mem_filter.1 ha).1 (List.mem_filter.1 hb).1
        hy.1.symm
  · intro e he
    obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨haC, hterm⟩ := List.mem_filter.1 ha
    obtain ⟨hpo, -, -⟩ := hg.2.1 a haC
    have hw := (isTerminal_iff H (by simp [hpo.1])).1 hterm
    obtain ⟨hil, hcond⟩ := ((hg.2.2.2 a haC).2 x).1 hx
    obtain ⟨hdr, hpre⟩ := mem_of_mem_listpref H hpo.1 hil
    exact ⟨isIrreducibleArc_of_cond H hpo hw hdr hpre hcond, rdrop_append_length _ _⟩
  · intro r t ℓ hirr hlam
    have hspm := hirr.1
    have hℓ := hspm.lt_length_right
    set β := t.take ℓ with hβ
    have hβl : β.length = ℓ := by rw [hβ, List.length_take, min_eq_left hℓ.le]
    have hr : r = α ++ β := by rw [← hlam, hβ, hspm.rdrop_append_take]
    have hβne : β ≠ [] := by
      intro he
      have := hspm.2.2.1
      rw [← hβl, he] at this
      simp at this
    have hpo : IsPotentialOverlap R β := isPotentialOverlap_of_suffix hspm hβne (List.suffix_refl _)
    have hpre : β <+: t := List.take_prefix _ _
    have hrR := hspm.left_mem
    obtain ⟨X, hX⟩ := hg.2.2.1 β hpo ⟨t, hspm.2.1, hpre⟩ ⟨r, hrR, hr ▸ List.suffix_refl _⟩
    have hrs : α ++ β ∈ rs := hr ▸ (H.mem _).1 hrR
    obtain ⟨x, hx, hdx⟩ := exists_mem_listpref H hβne ((H.mem _).1 hspm.2.1) hpre
    have hxX : x ∈ X := ((hg.2.2.2 _ hX).2 x).2 ⟨hx, fun α' h1 h2 => by
      rw [hdx]
      exact not_mem_recv_of_isIrreducibleArc H.free hirr (hlam ▸ h1) (hlam ▸ h2)⟩
    refine List.mem_flatMap.2 ⟨(β, X), List.mem_filter.2 ⟨hX, (isTerminal_iff H
      (by simp [hβne])).2 hrs⟩, List.mem_map.2 ⟨x, hxX, ?_⟩⟩
    rw [hdx, hβl, ← hr]

private theorem reduce_spec (H : Hyp Q rs dec R) (hΓ : ∀ r ∈ rs, ∀ c ∈ r, c ∈ Γ)
    (hΓnd : Γ.Nodup) (k : ℕ) (α : List σ) (C : List (List σ × List ι))
    (hg : Good Q dec R α C) :
    ((reduceClusters Q Γ k α C).map fun e => (dec e.1, dec e.2.1, e.2.2)).Nodup ∧
    (∀ e ∈ (reduceClusters Q Γ k α C).map (fun e => (dec e.1, dec e.2.1, e.2.2)),
      IsIrreducibleArc R e.1 e.2.1 e.2.2 ∧ α <:+ e.1.rdrop e.2.2) ∧
    ∀ r t ℓ, IsIrreducibleArc R r t ℓ → α <:+ r.rdrop ℓ →
      (r.rdrop ℓ).length < α.length + k →
      (r, t, ℓ) ∈ (reduceClusters Q Γ k α C).map (fun e => (dec e.1, dec e.2.1, e.2.2)) := by
  induction k generalizing α C with
  | zero =>
    refine ⟨by simp [reduceClusters], by simp [reduceClusters], fun r t ℓ _ hsuf hl => ?_⟩
    have := hsuf.length_le
    omega
  | succ k ih =>
    obtain ⟨tnd, tmem, tcomp⟩ := terminal_props H hg
    have ihc := fun c => ih (c :: α) _ (good_child H hg c)
    simp only [reduceClusters, List.map_append, List.map_flatMap]
    refine ⟨List.nodup_append.2 ⟨tnd, List.nodup_flatMap.2 ⟨fun c _ => (ihc c).1, ?_⟩, ?_⟩,
      ?_, ?_⟩
    · refine hΓnd.pairwise_of_forall_ne fun c _ c' _ hcc => ?_
      refine List.disjoint_left.2 fun e he he' => hcc ?_
      exact eq_of_cons_suffix ((ihc c).2.1 e he).2 ((ihc c').2.1 e he').2
    · intro e he e' he' hee
      subst hee
      obtain ⟨c, -, he'⟩ := List.mem_flatMap.1 he'
      have h1 := ((ihc c).2.1 e he').2.length_le
      rw [(tmem e he).2, List.length_cons] at h1
      omega
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact ⟨(tmem e he).1, (tmem e he).2 ▸ List.suffix_refl _⟩
      · obtain ⟨c, -, he⟩ := List.mem_flatMap.1 he
        exact ⟨((ihc c).2.1 e he).1, (List.suffix_cons c α).trans ((ihc c).2.1 e he).2⟩
    · intro r t ℓ hirr hsuf hl
      by_cases hlam : r.rdrop ℓ = α
      · exact List.mem_append_left _ (tcomp r t ℓ hirr hlam)
      · obtain ⟨c, hc⟩ := exists_cons_suffix hsuf (Ne.symm hlam)
        have hcΓ : c ∈ Γ := by
          have hpre : r.rdrop ℓ <+: r := List.take_prefix _ _
          exact hΓ r ((H.mem r).1 hirr.1.left_mem) c
            (hpre.subset (hc.subset (List.mem_cons_self ..)))
        refine List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hcΓ, ?_⟩)
        exact (ihc c).2.2 r t ℓ hirr hc (by simp only [List.length_cons]; omega)

private theorem trace_props (H : Hyp Q rs dec R) (hΓnd : Γ.Nodup) (k : ℕ) (α : List σ)
    (C : List (List σ × List ι)) (hg : Good Q dec R α C) :
    (∀ p ∈ clusterTrace Q Γ k α C, Good Q dec R p.1 p.2 ∧ α <:+ p.1) ∧
      ((clusterTrace Q Γ k α C).map Prod.fst).Nodup := by
  induction k generalizing α C with
  | zero => simp [clusterTrace]
  | succ k ih =>
    have ihc := fun c => ih (c :: α) _ (good_child H hg c)
    have hmem : ∀ p ∈ clusterTrace Q Γ (k + 1) α C, Good Q dec R p.1 p.2 ∧ α <:+ p.1 := by
      intro p hp
      simp only [clusterTrace, List.mem_append, List.mem_flatMap] at hp
      rcases hp with hp | ⟨c, -, hp⟩
      · split at hp
        · simp at hp
        · rw [List.mem_singleton] at hp
          subst hp
          exact ⟨hg, List.suffix_refl _⟩
      · exact ⟨((ihc c).1 p hp).1, (List.suffix_cons c α).trans ((ihc c).1 p hp).2⟩
    refine ⟨hmem, ?_⟩
    simp only [clusterTrace, List.map_append, List.map_flatMap]
    refine List.nodup_append.2 ⟨by split <;> simp, List.nodup_flatMap.2 ⟨fun c _ => (ihc c).2,
      ?_⟩, ?_⟩
    · refine hΓnd.pairwise_of_forall_ne fun c _ c' _ hcc => ?_
      refine List.disjoint_left.2 fun x hx hx' => hcc ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨p', hp', hpp⟩ := List.mem_map.1 hx'
      exact eq_of_cons_suffix ((ihc c).1 p hp).2 (hpp ▸ ((ihc c').1 p' hp').2)
    · intro x hx y hy hxy
      subst hxy
      split at hx
      · simp at hx
      · rw [List.map_singleton, List.mem_singleton] at hx
        subst hx
        obtain ⟨c, -, hy⟩ := List.mem_flatMap.1 hy
        obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hy
        have := ((ihc c).1 p hp).2.length_le
        rw [hpe, List.length_cons] at this
        omega

omit [DecidableEq ι] in
private theorem arcInCluster_iff (H : Hyp Q rs dec R) {α : List σ} {C : List (List σ × List ι)}
    (hg : Good Q dec R α C) {r t : List σ} {ℓ : ℕ} (hirr : IsIrreducibleArc R r t ℓ) :
    arcInCluster dec r t ℓ (α, C) = true ↔ α <:+ r.rdrop ℓ := by
  have hspm := hirr.1
  have hℓ := hspm.lt_length_right
  have hr := hspm.rdrop_append_take
  unfold arcInCluster
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, -, ⟨hl, hpre, hsuf⟩, -⟩
    have ha : a.1 = t.take ℓ := by rw [List.prefix_iff_eq_take.1 hpre, hl]
    rw [ha, ← hr] at hsuf
    exact List.suffix_append_self_iff.1 hsuf
  · intro hsuf
    have hβl : (t.take ℓ).length = ℓ := by rw [List.length_take, min_eq_left hℓ.le]
    have hβne : t.take ℓ ≠ [] := by
      intro he
      have := hspm.2.2.1
      rw [← hβl, he] at this
      simp at this
    have hpo := isPotentialOverlap_of_suffix hspm hβne (List.suffix_refl _)
    have hpre : t.take ℓ <+: t := List.take_prefix _ _
    obtain ⟨X, hX⟩ := hg.2.2.1 _ hpo ⟨t, hspm.2.1, hpre⟩
      ⟨r, hspm.left_mem, hr ▸ List.suffix_append_self_iff.2 hsuf⟩
    obtain ⟨x, hx, hdx⟩ := exists_mem_listpref H hβne ((H.mem _).1 hspm.2.1) hpre
    refine ⟨_, hX, ⟨hβl, hpre, hr ▸ List.suffix_append_self_iff.2 hsuf⟩, x, ?_, hdx⟩
    refine ((hg.2.2.2 _ hX).2 x).2 ⟨hx, fun α' h1 h2 => ?_⟩
    rw [hdx]
    refine not_mem_recv_of_isIrreducibleArc H.free hirr (h1.trans hsuf) fun he => h2 ?_
    exact h1.eq_of_length (le_antisymm h1.length_le (he ▸ hsuf.length_le))

private theorem trace_visit (H : Hyp Q rs dec R) (hΓ : ∀ r ∈ rs, ∀ c ∈ r, c ∈ Γ) (k : ℕ)
    (α : List σ) (C : List (List σ × List ι)) (hg : Good Q dec R α C) {r t : List σ} {ℓ : ℕ}
    (hirr : IsIrreducibleArc R r t ℓ) (α' : List σ) (h1 : α <:+ α') (h2 : α' <:+ r.rdrop ℓ)
    (h3 : α'.length < α.length + k) : ∃ C', (α', C') ∈ clusterTrace Q Γ k α C := by
  induction k generalizing α C with
  | zero =>
    have := h1.length_le
    omega
  | succ k ih =>
    by_cases he : α' = α
    · subst he
      refine ⟨C, ?_⟩
      have hne : C.isEmpty = false := by
        have h := (arcInCluster_iff H hg hirr).2 h2
        unfold arcInCluster at h
        rw [List.any_eq_true] at h
        obtain ⟨a, haC, -⟩ := h
        cases C with
        | nil => simp at haC
        | cons _ _ => rfl
      simp [clusterTrace, hne]
    · obtain ⟨c, hc⟩ := exists_cons_suffix h1 (Ne.symm he)
      have hcΓ : c ∈ Γ := by
        have hpre : r.rdrop ℓ <+: r := List.take_prefix _ _
        exact hΓ r ((H.mem r).1 hirr.1.left_mem) c
          (hpre.subset (h2.subset (hc.subset (List.mem_cons_self ..))))
      obtain ⟨C', hC'⟩ := ih (c :: α) _ (good_child H hg c) hc
        (by simp only [List.length_cons]; omega)
      exact ⟨C', List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hcΓ, hC'⟩)⟩

end Reduction

private theorem nodup_tails (l : List σ) : l.tails.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change ((a :: l) :: l.tails).Nodup
    refine List.nodup_cons.2 ⟨fun h => ?_, ih⟩
    have := ((List.mem_tails _ _).1 h).length_le
    simp only [List.length_cons] at this
    omega

private theorem sum_le_mul (l : List ℕ) (c : ℕ) (h : ∀ x ∈ l, x ≤ c) : l.sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h a (List.mem_cons_self ..)
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

private theorem sum_const {β : Type*} (l : List β) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

section Main

variable [DecidableEq σ] [DecidableEq ι] {Q : Queries σ ι} {rs : List (List σ)}
  {dec : ι → List σ} {Γ : List σ} {m : ℕ}

/-- **Correctness of the FSG algorithm on string queries.** Let `rs` be a list of reads without
repetitions forming a substring-free set `R`, `Γ` a list without repetitions of letters
containing every letter of every read, `m` a bound on the read lengths, and `Q` string queries
that answer faithfully for `rs` with identifiers decoded by `dec` (`IsFaithful`). Then the FSG
algorithm `fsg Q Γ m`, decoded by `dec`, outputs exactly the arcs `(r, t, ℓ)` of the string graph
of `R` (the irreducible arcs), each exactly once.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Theorem 7, Corollary 4 and Lemmas 3, 5 and 6. -/
theorem fsg_spec (hQ : IsFaithful Q rs dec) (hnd : rs.Nodup) (hR : SubstringFree {r | r ∈ rs})
    (hΓ : ∀ r ∈ rs, ∀ c ∈ r, c ∈ Γ) (hΓnd : Γ.Nodup) (hm : ∀ r ∈ rs, r.length ≤ m) :
    ((fsg Q Γ m).map fun e => (dec e.1, dec e.2.1, e.2.2)).Nodup ∧
      ∀ r t ℓ, (r, t, ℓ) ∈ (fsg Q Γ m).map (fun e => (dec e.1, dec e.2.1, e.2.2)) ↔
        IsIrreducibleArc {r | r ∈ rs} r t ℓ := by
  have H : Hyp Q rs dec {r | r ∈ rs} := ⟨hQ, fun _ => Iff.rfl, hR, hnd⟩
  obtain ⟨h1, h2, h3⟩ := reduce_spec H hΓ hΓnd m [] _ (good_root H hΓ hΓnd hm)
  refine ⟨h1, fun r t ℓ => ⟨fun h => (h2 _ h).1, fun h => h3 r t ℓ h List.nil_suffix ?_⟩⟩
  have h4 := h.1.lt_length_left
  have h5 := h.1.2.2.1
  have h6 := hm r h.1.left_mem
  rw [length_rdrop', List.length_nil, Nat.zero_add]
  omega

/-- **Each irreducible arc lies in the clusters of the suffixes of its extension.** Let `rs` be a
list of reads without repetitions forming a substring-free set `R`, `Γ` a list without repetitions
of letters containing every letter of every read, `m` a bound on the read lengths, and `Q` string
queries that answer faithfully for `rs` with identifiers decoded by `dec` (`IsFaithful`). Then an
arc `(r, t, ℓ)` of the string graph of `R` with left extension `α = r.rdrop ℓ` belongs
(`arcInCluster`) to exactly the clusters `C(α), C(α[2:]), …, C(ε)` processed by the FSG algorithm,
one for each suffix of `α`: the extensions of the processed clusters containing it are a
permutation of `α.tails`, so there are exactly `|α| + 1` of them.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Lemma 3. -/
theorem fsgClusters_perm_tails (hQ : IsFaithful Q rs dec) (hnd : rs.Nodup)
    (hR : SubstringFree {r | r ∈ rs}) (hΓ : ∀ r ∈ rs, ∀ c ∈ r, c ∈ Γ) (hΓnd : Γ.Nodup)
    (hm : ∀ r ∈ rs, r.length ≤ m) {r t : List σ} {ℓ : ℕ}
    (hirr : IsIrreducibleArc {r | r ∈ rs} r t ℓ) :
    (((fsgClusters Q Γ m).filter (arcInCluster dec r t ℓ)).map Prod.fst).Perm (r.rdrop ℓ).tails ∧
      (((fsgClusters Q Γ m).filter (arcInCluster dec r t ℓ)).map Prod.fst).length =
        (r.rdrop ℓ).length + 1 := by
  have H : Hyp Q rs dec {r | r ∈ rs} := ⟨hQ, fun _ => Iff.rfl, hR, hnd⟩
  have hg := good_root H hΓ hΓnd hm (Γ := Γ)
  obtain ⟨hprops, hfst⟩ := trace_props H hΓnd m [] _ hg
  have hp : (((fsgClusters Q Γ m).filter (arcInCluster dec r t ℓ)).map Prod.fst).Perm
      (r.rdrop ℓ).tails := by
    refine (List.perm_ext_iff_of_nodup ((List.filter_sublist.map Prod.fst).nodup hfst)
      (nodup_tails _)).2 fun α' => ?_
    rw [List.mem_tails, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hpt, hpa⟩ := List.mem_filter.1 hp
      exact (arcInCluster_iff H (hprops p hpt).1 hirr).1 hpa
    · intro hsuf
      have h4 := hirr.1.lt_length_left
      have h5 := hm r hirr.1.left_mem
      have h6 := hsuf.length_le
      have h7 := hirr.1.2.2.1
      rw [length_rdrop'] at h6
      obtain ⟨C', hC'⟩ := trace_visit H hΓ m [] _ hg hirr α' List.nil_suffix hsuf
        (by rw [List.length_nil, Nat.zero_add]; omega)
      refine ⟨(α', C'), List.mem_filter.2 ⟨hC', ?_⟩, rfl⟩
      exact (arcInCluster_iff H (hprops _ hC').1 hirr).2 hsuf
  exact ⟨hp, by rw [hp.length_eq, List.length_tails]⟩

omit [DecidableEq ι] in
/-- **The overlap phase: one step per potential overlap, at most `n (m - 1)` of them.** Let `rs` be
a list of `n` reads without repetitions forming a substring-free set `R`, `Γ` a list without
repetitions of letters containing every letter of every read, `m` a bound on the read lengths, and
`Q` string queries that answer faithfully for `rs` (`IsFaithful`). Then Algorithm 1 processes
every potential overlap of `R` exactly once and nothing else (one step of `2 |Γ| + 1` queries
each), and there are at most `n (m - 1)` potential overlaps, since each is a nonempty proper suffix
of a read.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3
(analysis of Algorithm 1) and Section 4 (its `O(nm)` time). -/
theorem potentialOverlaps_spec' (hQ : IsFaithful Q rs dec) (hnd : rs.Nodup)
    (hR : SubstringFree {r | r ∈ rs}) (hΓ : ∀ r ∈ rs, ∀ c ∈ r, c ∈ Γ) (hΓnd : Γ.Nodup)
    (hm : ∀ r ∈ rs, r.length ≤ m) :
    (potentialOverlaps Q Γ m).Nodup ∧
      (∀ β, β ∈ potentialOverlaps Q Γ m ↔ IsPotentialOverlap {r | r ∈ rs} β) ∧
      (potentialOverlaps Q Γ m).length ≤ rs.length * (m - 1) := by
  have H : Hyp Q rs dec {r | r ∈ rs} := ⟨hQ, fun _ => Iff.rfl, hR, hnd⟩
  obtain ⟨hpnd, hpmem⟩ := potentialOverlaps_spec H hΓ hΓnd hm
  refine ⟨hpnd, hpmem, ?_⟩
  let L : List (List σ) :=
    rs.flatMap fun r => (List.range (r.length - 1)).map fun i => r.drop (i + 1)
  have hsub : potentialOverlaps Q Γ m ⊆ L := by
    intro β hβ
    obtain ⟨hβne, ⟨r, hr, a, ha, rfl⟩, -⟩ := (hpmem β).1 hβ
    have h1 := List.length_pos_iff.2 ha
    have h2 := List.length_pos_iff.2 hβne
    refine List.mem_flatMap.2 ⟨_, hr, List.mem_map.2 ⟨a.length - 1, ?_, ?_⟩⟩
    · rw [List.mem_range, List.length_append]
      omega
    · rw [Nat.sub_add_cancel h1, List.drop_left]
  have hlen : L.length ≤ rs.length * (m - 1) := by
    simp only [L, List.length_flatMap, List.length_map, List.length_range]
    have := sum_le_mul (rs.map fun r => r.length - 1) (m - 1) (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      have := hm r hr
      omega)
    rwa [List.length_map] at this
  exact ((List.subperm_of_subset hpnd hsub).length_le).trans hlen

/-- **The reduction phase handles at most `n m²` arc-sets.** Let `rs` be a list of `n` reads
without repetitions forming a substring-free set, `Γ` a list without repetitions of letters
containing every letter of every read, `m` a bound on the read lengths, and `Q` string queries that
answer faithfully for `rs` (`IsFaithful`). Then the clusters processed by the FSG algorithm hold at
most `n m²` arc-sets in total: each arc-set `(α, αβ, X)` is handled once, and `αβ` is a suffix of a
read with `β ≠ []`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 4 (the
`O(nm²)` arc-sets managed by Algorithm 2). -/
theorem sum_length_fsgClusters_le (hQ : IsFaithful Q rs dec) (hnd : rs.Nodup)
    (hR : SubstringFree {r | r ∈ rs}) (hΓ : ∀ r ∈ rs, ∀ c ∈ r, c ∈ Γ) (hΓnd : Γ.Nodup)
    (hm : ∀ r ∈ rs, r.length ≤ m) :
    ((fsgClusters Q Γ m).map fun p => p.2.length).sum ≤ rs.length * (m * m) := by
  have H : Hyp Q rs dec {r | r ∈ rs} := ⟨hQ, fun _ => Iff.rfl, hR, hnd⟩
  obtain ⟨hprops, hfst⟩ := trace_props H hΓnd m [] _ (good_root H hΓ hΓnd hm (Γ := Γ))
  let P := (fsgClusters Q Γ m).flatMap fun p => p.2.map fun a => (p.1, a.1)
  have hPlen : P.length = ((fsgClusters Q Γ m).map fun p => p.2.length).sum := by
    simp [P, List.length_flatMap]
  have hPnd : P.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun p hp => ?_, ?_⟩
    · refine (List.Nodup.of_map Prod.fst (hprops p hp).1.1).map_on fun a ha b hb hab => ?_
      simp only [Prod.mk.injEq, true_and] at hab
      exact List.inj_on_of_nodup_map (hprops p hp).1.1 ha hb hab
    · refine (List.Nodup.of_map Prod.fst hfst).pairwise_of_forall_ne fun p hp q hq hpq => ?_
      refine List.disjoint_left.2 fun x hx hx' => hpq ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, -, hb⟩ := List.mem_map.1 hx'
      exact List.inj_on_of_nodup_map hfst hp hq (by simpa using (congrArg Prod.fst hb).symm)
  let L : List (List σ × List σ) := rs.flatMap fun r => (List.range r.length).flatMap fun i =>
    (List.range r.length).map fun j => ((r.drop i).take j, (r.drop i).drop j)
  have hsub : P ⊆ L := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hpo, -, r, hr, hsuf⟩ := (hprops p hp).1.2.1 a ha
    have h1 := List.length_pos_iff.2 hpo.1
    have h2 := hsuf.length_le
    have hd : r.drop (r.length - (p.1 ++ a.1).length) = p.1 ++ a.1 :=
      (List.suffix_iff_eq_drop.1 hsuf).symm
    simp only [List.length_append] at h2 hd
    refine List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨r.length - (p.1.length + a.1.length),
      List.mem_range.2 (by omega), List.mem_map.2 ⟨p.1.length, List.mem_range.2 (by omega), ?_⟩⟩⟩
    rw [hd, List.take_left, List.drop_left]
  have hlen : L.length ≤ rs.length * (m * m) := by
    simp only [L, List.length_flatMap, List.length_map, List.length_range, sum_const]
    have := sum_le_mul (rs.map fun r => r.length * r.length) (m * m) (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact Nat.mul_le_mul (hm r hr) (hm r hr))
    rwa [List.length_map] at this
  rw [← hPlen]
  exact ((List.subperm_of_subset hPnd hsub).length_le).trans hlen

end Main

/-! ### Answering the queries from the FM-index -/

section FMIndex

open Cslib.Bioinformatics.Indexing.BWT

/-- **Text of a read collection.** The reads `r₁, …, rₙ` written as `⊥ r₁ ⊥ r₂ ⋯ ⊥ rₙ ⊥` over
`WithBot σ`: every read is preceded and followed by the separator `⊥`, which is smaller than every
letter. The FM-index of the collection is the Burrows–Wheeler transform `bwt (collectionText rs)`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2 (reads
terminated by the sentinel `$`, the smallest character, and the BWT of the reads). -/
def collectionText (rs : List (List σ)) : List (WithBot σ) :=
  (rs.map fun r => ⊥ :: r.map ((↑) : σ → WithBot σ)).flatten ++ [⊥]

/-- **String queries answered by the FM-index.** Given only the last column `L` of the
Burrows–Wheeler matrix (the FM-index), each query is a backward search (`backwardSearch`):
`substr ω` is the width of the `ω`-interval, `pref ω` that of the `⊥ω`-interval, `suff ω` that of
the `ω⊥`-interval, and `listpref ω` lists the rows of the `⊥ω`-interval, which identify the reads
with prefix `ω`. Backward search on `c :: P` takes one step from its value on `P`: two `rank`
lookups and one `countLess` lookup, which take constant time with the rank directories of the
FM-index.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2
(`ω`-intervals and backward extensions in the FM-index) and Section 4 (answering `pref`, `suff`,
`substr` and `listpref` from the intervals of `ω`, `$ω` and `ω$`). -/
def fmQueries [LinearOrder σ] (L : List (WithBot (WithBot σ))) : Queries σ ℕ where
  suff ω := (backwardSearch L (ω.map ((↑) : σ → WithBot σ) ++ [⊥])).2 -
    (backwardSearch L (ω.map ((↑) : σ → WithBot σ) ++ [⊥])).1
  pref ω := (backwardSearch L (⊥ :: ω.map ((↑) : σ → WithBot σ))).2 -
    (backwardSearch L (⊥ :: ω.map ((↑) : σ → WithBot σ))).1
  substr ω := (backwardSearch L (ω.map ((↑) : σ → WithBot σ))).2 -
    (backwardSearch L (ω.map ((↑) : σ → WithBot σ))).1
  listpref ω := List.range' (backwardSearch L (⊥ :: ω.map ((↑) : σ → WithBot σ))).1
    ((backwardSearch L (⊥ :: ω.map ((↑) : σ → WithBot σ))).2 -
      (backwardSearch L (⊥ :: ω.map ((↑) : σ → WithBot σ))).1)

-- The letters of `u` before its first `⊥`.
def untilBot : List (WithBot σ) → List σ
  | [] => []
  | none :: _ => []
  | some a :: u => a :: untilBot u

/-- **Read at a row of the Burrows–Wheeler matrix.** `rowRead rs i` is the read that follows the
separator at the start of the rotation in row `i` of the Burrows–Wheeler matrix of
`collectionText rs`: the letters after that position up to the next `⊥`. It decodes the row
identifiers returned by `fmQueries`, and is not used by the algorithm.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 4 (the
reads of the interval `q($ω)`). -/
def rowRead [LinearOrder σ] (rs : List (List σ)) (i : ℕ) : List σ :=
  untilBot ((collectionText rs).drop ((sortedRotations (collectionText rs)).getD i 0 + 1))

private theorem collectionText_cons (r : List σ) (rs : List (List σ)) :
    collectionText (r :: rs) = (⊥ :: r.map ((↑) : σ → WithBot σ)) ++ collectionText rs := by
  simp [collectionText]

private theorem collectionText_eq_cons (rs : List (List σ)) :
    ∃ w, collectionText rs = ⊥ :: w := by
  cases rs with
  | nil => exact ⟨[], rfl⟩
  | cons r rs => exact ⟨_, by rw [collectionText_cons, List.cons_append]⟩

private theorem bot_cons_prefix_coe {P rest : List (WithBot σ)} {a : σ} :
    ¬(⊥ :: P) <+: (a : WithBot σ) :: rest := by
  rw [List.cons_prefix_cons]
  exact fun h => WithBot.bot_ne_coe h.1

private theorem map_coe_append_bot_prefix_iff (ω u : List σ) (v : List (WithBot σ)) :
    ω.map ((↑) : σ → WithBot σ) ++ [⊥] <+: u.map ((↑) : σ → WithBot σ) ++ ⊥ :: v ↔ ω = u := by
  induction u generalizing ω with
  | nil =>
    cases ω with
    | nil => simp
    | cons a ω => simp [List.cons_prefix_cons]
  | cons b u ih =>
    cases ω with
    | nil => simp [List.cons_prefix_cons]
    | cons a ω =>
      simp only [List.map_cons, List.cons_append, List.cons_prefix_cons, List.cons.injEq,
        WithBot.coe_inj]
      rw [ih]

-- The positions of the separators that start the reads in `collectionText rs`, with the reads.
private def readStarts : List (List σ) → List (ℕ × List σ)
  | [] => []
  | r :: rs => (0, r) :: (readStarts rs).map fun p => (r.length + 1 + p.1, p.2)

private theorem untilBot_append (r : List σ) (w : List (WithBot σ)) :
    untilBot (r.map ((↑) : σ → WithBot σ) ++ ⊥ :: w) = r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change a :: untilBot (r.map ((↑) : σ → WithBot σ) ++ ⊥ :: w) = a :: r
    rw [ih]

private theorem readStarts_read (rs : List (List σ)) :
    ∀ p ∈ readStarts rs, untilBot ((collectionText rs).drop (p.1 + 1)) = p.2 := by
  induction rs with
  | nil => simp [readStarts]
  | cons r rs ih =>
    obtain ⟨w, hw⟩ := collectionText_eq_cons rs
    intro p hp
    simp only [readStarts, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · rw [collectionText_cons, hw]
      exact untilBot_append r w
    · rw [collectionText_cons, show r.length + 1 + q.1 + 1 =
        (⊥ :: r.map ((↑) : σ → WithBot σ)).length + (q.1 + 1) by simp; omega,
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
      exact ih q hq

private theorem readStarts_snd (rs : List (List σ)) : (readStarts rs).map Prod.snd = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [readStarts, List.map_map, Function.comp_def, ih]

private theorem readStarts_fst_nodup (rs : List (List σ)) :
    ((readStarts rs).map Prod.fst).Nodup := by
  induction rs with
  | nil => simp [readStarts]
  | cons r rs ih =>
    simp only [readStarts, List.map_cons, List.map_map]
    refine List.nodup_cons.2 ⟨?_, ?_⟩
    · simp
    · have : ((readStarts rs).map fun p => r.length + 1 + p.1) =
          ((readStarts rs).map Prod.fst).map (r.length + 1 + ·) := by
        simp [List.map_map, Function.comp_def]
      rw [show (Prod.fst ∘ fun p : ℕ × List σ => (r.length + 1 + p.1, p.2)) =
        fun p => r.length + 1 + p.1 from rfl, this]
      exact ih.map fun a b h => by simpa using h

variable [LinearOrder σ]

private theorem countP_range_append (P u v : List (WithBot σ)) :
    (List.range ((u ++ v).length + 1)).countP (fun i => decide (P <+: (u ++ v).drop i)) =
      (List.range u.length).countP (fun i => decide (P <+: u.drop i ++ v)) +
      (List.range (v.length + 1)).countP (fun i => decide (P <+: v.drop i)) := by
  rw [List.length_append, show u.length + v.length + 1 = u.length + (v.length + 1) by omega,
    List.range_add, List.countP_append, List.countP_map]
  congr 1
  · refine List.countP_congr fun i hi => ?_
    rw [List.drop_append_of_le_length (List.mem_range.1 hi).le]
  · refine List.countP_congr fun i _ => ?_
    simp only [Function.comp_apply]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left]

private theorem filter_range_append (P u v : List (WithBot σ)) :
    (List.range ((u ++ v).length + 1)).filter (fun i => decide (P <+: (u ++ v).drop i)) =
      (List.range u.length).filter (fun i => decide (P <+: u.drop i ++ v)) ++
      ((List.range (v.length + 1)).filter (fun i => decide (P <+: v.drop i))).map
        (u.length + ·) := by
  rw [List.length_append, show u.length + v.length + 1 = u.length + (v.length + 1) by omega,
    List.range_add, List.filter_append, List.filter_map]
  congr 1
  · refine List.filter_congr fun i hi => ?_
    rw [List.drop_append_of_le_length (List.mem_range.1 hi).le]
  · congr 1
    refine List.filter_congr fun i _ => ?_
    simp only [Function.comp_apply]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left]

private theorem countP_block (P : List (WithBot σ)) (r : List σ) (w : List (WithBot σ)) :
    (List.range (⊥ :: r.map ((↑) : σ → WithBot σ)).length).countP
      (fun i => decide (P <+: (⊥ :: r.map ((↑) : σ → WithBot σ)).drop i ++ ⊥ :: w)) =
    (if P <+: ⊥ :: (r.map ((↑) : σ → WithBot σ) ++ ⊥ :: w) then 1 else 0) +
      (List.range r.length).countP
        (fun j => decide (P <+: (r.drop j).map ((↑) : σ → WithBot σ) ++ ⊥ :: w)) := by
  rw [List.length_cons, List.length_map, List.range_succ_eq_map, List.countP_cons,
    List.countP_map, Nat.add_comm]
  congr 1
  · simp
  · refine List.countP_congr fun j _ => ?_
    simp [List.map_drop]

private theorem countP_pref (rs : List (List σ)) {ω : List σ} (hω : ω ≠ []) :
    (List.range ((collectionText rs).length + 1)).countP
      (fun i => decide ((⊥ :: ω.map ((↑) : σ → WithBot σ)) <+: (collectionText rs).drop i)) =
      rs.countP fun r => decide (ω <+: r) := by
  induction rs with
  | nil =>
    simp [collectionText, List.range_succ, List.cons_prefix_cons, hω]
  | cons r rs ih =>
    obtain ⟨w, hw⟩ := collectionText_eq_cons rs
    rw [collectionText_cons, countP_range_append, ih, hw, countP_block, List.countP_cons,
      List.countP_eq_zero.2]
    · simp only [List.cons_prefix_cons, true_and, map_coe_prefix_append_bot_cons_iff]
      by_cases h : ω <+: r
      · simp [h]
        omega
      · simp [h]
    · intro j hj
      have hj' := List.mem_range.1 hj
      obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (show r.drop j ≠ [] by simp; omega)
      rw [hal, List.map_cons, List.cons_append]
      simp

private theorem countP_substr (rs : List (List σ)) {ω : List σ} (hω : ω ≠ []) :
    (List.range ((collectionText rs).length + 1)).countP
      (fun i => decide (ω.map ((↑) : σ → WithBot σ) <+: (collectionText rs).drop i)) =
      (rs.map fun r => (occurrences ω r).length).sum := by
  obtain ⟨a, ω₀, rfl⟩ := List.exists_cons_of_ne_nil hω
  induction rs with
  | nil =>
    simp [collectionText, List.range_succ, List.cons_prefix_cons]
  | cons r rs ih =>
    obtain ⟨w, hw⟩ := collectionText_eq_cons rs
    rw [collectionText_cons, countP_range_append, ih, hw, countP_block,
      show (r :: rs).map (fun r => (occurrences (a :: ω₀) r).length) =
        (occurrences (a :: ω₀) r).length :: rs.map (fun r => (occurrences (a :: ω₀) r).length)
        from rfl, List.sum_cons]
    have h1 : ¬((a :: ω₀).map ((↑) : σ → WithBot σ) <+:
        ⊥ :: (r.map ((↑) : σ → WithBot σ) ++ ⊥ :: w)) := by
      simp [List.cons_prefix_cons]
    have h2 : (List.range r.length).countP (fun j => decide ((a :: ω₀).map
        ((↑) : σ → WithBot σ) <+: (r.drop j).map ((↑) : σ → WithBot σ) ++ ⊥ :: w)) =
        (occurrences (a :: ω₀) r).length := by
      rw [length_occurrences, List.range_succ, List.countP_append]
      have h3 : List.countP (fun i => decide ((a :: ω₀) <+: List.drop i r)) [r.length] = 0 := by
        simp
      rw [h3, Nat.add_zero]
      refine List.countP_congr fun j _ => ?_
      simp only [decide_eq_true_eq]
      exact map_coe_prefix_append_bot_cons_iff _ _ _
    simp only [h1, ↓reduceIte, h2, Nat.zero_add]

private theorem countP_suff (rs : List (List σ)) {ω : List σ} (hω : ω ≠ []) :
    (List.range ((collectionText rs).length + 1)).countP
      (fun i => decide (ω.map ((↑) : σ → WithBot σ) ++ [⊥] <+: (collectionText rs).drop i)) =
      rs.countP fun r => decide (ω <:+ r) := by
  induction rs with
  | nil =>
    obtain ⟨a, ω₀, rfl⟩ := List.exists_cons_of_ne_nil hω
    simp [collectionText, List.range_succ, List.cons_prefix_cons]
  | cons r rs ih =>
    obtain ⟨w, hw⟩ := collectionText_eq_cons rs
    rw [collectionText_cons, countP_range_append, ih, hw, countP_block, List.countP_cons]
    have h1 : ¬(ω.map ((↑) : σ → WithBot σ) ++ [⊥] <+:
        ⊥ :: (r.map ((↑) : σ → WithBot σ) ++ ⊥ :: w)) := by
      obtain ⟨a, ω₀, rfl⟩ := List.exists_cons_of_ne_nil hω
      simp [List.cons_prefix_cons]
    have h2 : (List.range r.length).countP (fun j => decide (ω.map ((↑) : σ → WithBot σ) ++ [⊥]
        <+: (r.drop j).map ((↑) : σ → WithBot σ) ++ ⊥ :: w)) =
        if ω <:+ r then 1 else 0 := by
      simp only [map_coe_append_bot_prefix_iff]
      rw [List.countP_congr (q := fun j => decide (j = r.length - ω.length) &&
        decide (ω <:+ r))]
      · by_cases hs : ω <:+ r
        · have hle := hs.length_le
          have := List.length_pos_iff.2 hω
          simp only [hs, decide_true, Bool.and_true, ite_true]
          exact countP_eq_one List.nodup_range (List.mem_range.2 (by omega))
        · simp [hs]
      · intro j hj
        have hj' := List.mem_range.1 hj
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · intro he
          refine ⟨?_, he ▸ List.drop_suffix _ _⟩
          have := congrArg List.length he
          simp only [List.length_drop] at this
          have := List.length_pos_iff.2 hω
          omega
        · rintro ⟨he, hs⟩
          rw [he, ← List.suffix_iff_eq_drop.1 hs]
    simp only [h1, ↓reduceIte, h2, Nat.zero_add]
    by_cases hs : ω <:+ r
    · simp [hs]
      omega
    · simp [hs]

private theorem filter_pref (rs : List (List σ)) {ω : List σ} (hω : ω ≠ []) :
    (List.range ((collectionText rs).length + 1)).filter
      (fun i => decide ((⊥ :: ω.map ((↑) : σ → WithBot σ)) <+: (collectionText rs).drop i)) =
      ((readStarts rs).filter fun p => decide (ω <+: p.2)).map Prod.fst := by
  induction rs with
  | nil =>
    simp [collectionText, readStarts, List.range_succ, List.cons_prefix_cons, hω]
  | cons r rs ih =>
    obtain ⟨w, hw⟩ := collectionText_eq_cons rs
    rw [collectionText_cons, filter_range_append, ih, hw]
    have hblock : (List.range (⊥ :: r.map ((↑) : σ → WithBot σ)).length).filter
        (fun i => decide ((⊥ :: ω.map ((↑) : σ → WithBot σ)) <+:
          (⊥ :: r.map ((↑) : σ → WithBot σ)).drop i ++ ⊥ :: w)) =
        if ω <+: r then [0] else [] := by
      rw [List.length_cons, List.length_map, List.range_succ_eq_map, List.filter_cons,
        List.filter_map, List.filter_eq_nil_iff.2]
      · by_cases h : ω <+: r <;> simp [h, map_coe_prefix_append_bot_cons_iff]
      · intro j hj
        have hj' := List.mem_range.1 hj
        obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (show r.drop j ≠ [] by simp; omega)
        simp only [Function.comp_apply, List.drop_succ_cons, ← List.map_drop, hal,
          List.map_cons, List.cons_append]
        simp
    rw [hblock]
    simp only [readStarts, List.filter_cons, List.filter_map]
    by_cases h : ω <+: r <;> simp [h, List.map_map, Function.comp_def]

private theorem sortedRotations_perm' (t : List (WithBot σ)) :
    (sortedRotations t).Perm (List.range (t.length + 1)) :=
  List.mergeSort_perm _ _

omit [LinearOrder σ] in
private theorem prefix_rotation' (t P : List (WithBot σ)) (i : ℕ) (hi : i ≤ t.length) :
    P.map ((↑) : WithBot σ → WithBot (WithBot σ)) <+: (withSentinel t).rotate i ↔
      P <+: t.drop i := by
  rw [List.rotate_eq_drop_append_take (by simp [withSentinel]; omega)]
  unfold withSentinel
  have hm : i ≤ (t.map (WithBot.some)).length := by simpa using hi
  rw [List.drop_append_of_le_length hm, List.take_append_of_le_length hm]
  simp only [← List.map_drop, List.append_assoc, List.singleton_append]
  exact map_coe_prefix_append_bot_cons_iff P (t.drop i) ((t.map (↑)).take i)

private theorem getD_sortedRotations_lt (t : List (WithBot σ)) {i : ℕ}
    (hi : i < t.length + 1) : (sortedRotations t).getD i 0 < t.length + 1 := by
  have hl := (sortedRotations_perm' t).length_eq
  rw [List.length_range] at hl
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.mem_range.1 ((sortedRotations_perm' t).subset (List.getElem_mem _))

private theorem getD_sortedRotations_inj (t : List (WithBot σ)) {i j : ℕ}
    (hi : i < t.length + 1) (hj : j < t.length + 1)
    (h : (sortedRotations t).getD i 0 = (sortedRotations t).getD j 0) : i = j := by
  have hl := (sortedRotations_perm' t).length_eq
  rw [List.length_range] at hl
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
  exact ((sortedRotations_perm' t).nodup_iff.2 List.nodup_range).getElem_inj_iff.1 h

private theorem exists_getD_sortedRotations (t : List (WithBot σ)) {p : ℕ}
    (hp : p < t.length + 1) : ∃ i < t.length + 1, (sortedRotations t).getD i 0 = p := by
  have hl := (sortedRotations_perm' t).length_eq
  rw [List.length_range] at hl
  obtain ⟨i, hi, he⟩ :=
    List.mem_iff_getElem.1 ((sortedRotations_perm' t).symm.subset (List.mem_range.2 hp))
  exact ⟨i, by omega, by rw [List.getD_eq_getElem _ _ hi, he]⟩

private theorem mem_listpref_iff (t : List (WithBot σ)) (ω : List σ) {i : ℕ} :
    i ∈ (fmQueries (bwt t)).listpref ω ↔ i < t.length + 1 ∧
      (⊥ :: ω.map ((↑) : σ → WithBot σ)) <+: t.drop ((sortedRotations t).getD i 0) := by
  have hb := backwardSearch_bounds (bwt t) (⊥ :: ω.map ((↑) : σ → WithBot σ))
  rw [length_bwt] at hb
  simp only [fmQueries, List.mem_range'_1]
  constructor
  · rintro ⟨h1, h2⟩
    have hi : i < t.length + 1 := by omega
    refine ⟨hi, ?_⟩
    rw [← prefix_rotation' t _ _ (Nat.lt_succ_iff.1 (getD_sortedRotations_lt t hi)),
      ← backwardSearch_spec t _ i hi]
    omega
  · rintro ⟨hi, h⟩
    rw [← prefix_rotation' t _ _ (Nat.lt_succ_iff.1 (getD_sortedRotations_lt t hi)),
      ← backwardSearch_spec t _ i hi] at h
    omega

private theorem listpref_perm (rs : List (List σ)) {ω : List σ} (hω : ω ≠ []) :
    (((fmQueries (bwt (collectionText rs))).listpref ω).map
      fun i => (sortedRotations (collectionText rs)).getD i 0).Perm
      (((readStarts rs).filter fun p => decide (ω <+: p.2)).map Prod.fst) := by
  set t := collectionText rs
  rw [← filter_pref rs hω]
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_range.filter _)).2 fun p => ?_
  · refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range'
    exact getD_sortedRotations_inj t ((mem_listpref_iff t ω).1 hi).1
      ((mem_listpref_iff t ω).1 hj).1 h
  · simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hi', hpre⟩ := (mem_listpref_iff t ω).1 hi
      exact ⟨getD_sortedRotations_lt t hi', hpre⟩
    · rintro ⟨hp, hpre⟩
      obtain ⟨i, hi, rfl⟩ := exists_getD_sortedRotations t hp
      exact ⟨i, (mem_listpref_iff t ω).2 ⟨hi, hpre⟩, rfl⟩

/-- **The FM-index answers the queries faithfully.** For a list `rs` of reads without
repetitions, the queries `fmQueries (bwt (collectionText rs))`, computed by backward search on the
FM-index of the reads alone, answer faithfully for `rs` (`IsFaithful`), with the row identifiers
decoded by `rowRead rs`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 4
(computing `pref`, `suff`, `substr` and `listpref` from the FM-index). -/
theorem fmQueries_isFaithful {rs : List (List σ)} (hnd : rs.Nodup) :
    IsFaithful (fmQueries (bwt (collectionText rs))) rs (rowRead rs) := by
  set t := collectionText rs
  refine ⟨fun ω hω => ?_, fun ω hω => ?_, fun ω hω => ?_, fun ω hω => ?_, ?_⟩
  · simp only [fmQueries]
    rw [backwardSearch_count, countP_suff rs hω]
  · simp only [fmQueries]
    rw [backwardSearch_count, countP_pref rs hω]
  · simp only [fmQueries]
    rw [backwardSearch_count, countP_substr rs hω]
  · have h1 := (listpref_perm rs hω).map fun p => untilBot (t.drop (p + 1))
    rw [List.map_map, List.map_map] at h1
    have h2 : (((readStarts rs).filter fun p => decide (ω <+: p.2)).map
        ((fun p => untilBot (t.drop (p + 1))) ∘ Prod.fst)) =
        rs.filter fun r => decide (ω <+: r) := by
      have h3 : ((readStarts rs).filter fun p => decide (ω <+: p.2)).map
          ((fun p => untilBot (t.drop (p + 1))) ∘ Prod.fst) =
          ((readStarts rs).filter fun p => decide (ω <+: p.2)).map Prod.snd :=
        List.map_congr_left fun p hp => readStarts_read rs p (List.mem_filter.1 hp).1
      rw [h3]
      conv_rhs => rw [← readStarts_snd rs]
      simp [List.filter_map, Function.comp_def]
    rw [h2] at h1
    exact h1
  · intro ω ω' i j hω hω' hi hj hij
    have key : ∀ (ω : List σ) (i : ℕ), ω ≠ [] → i ∈ (fmQueries (bwt t)).listpref ω →
        ∃ q ∈ readStarts rs, q.1 = (sortedRotations t).getD i 0 ∧ rowRead rs i = q.2 := by
      intro ω i hω hi
      have hm := (listpref_perm rs hω).subset (List.mem_map_of_mem hi)
      obtain ⟨q, hq, hq1⟩ := List.mem_map.1 hm
      refine ⟨q, (List.mem_filter.1 hq).1, hq1, ?_⟩
      unfold rowRead
      rw [← hq1]
      exact readStarts_read rs q (List.mem_filter.1 hq).1
    obtain ⟨q, hq, hq1, hq2⟩ := key ω i hω hi
    obtain ⟨q', hq', hq1', hq2'⟩ := key ω' j hω' hj
    have hsnd : (readStarts rs |>.map Prod.snd).Nodup := by rw [readStarts_snd]; exact hnd
    have hqq : q = q' := List.inj_on_of_nodup_map hsnd hq hq' (by rw [← hq2, ← hq2', hij])
    subst hqq
    exact getD_sortedRotations_inj t ((mem_listpref_iff t ω).1 hi).1
      ((mem_listpref_iff t ω').1 hj).1 (hq1.symm.trans hq1')

/-- **FSG on the FM-index outputs the string graph.** Let `rs` be a list of reads over a linearly
ordered alphabet, without repetitions and forming a substring-free set, `Γ` a list without
repetitions of letters containing every letter of every read, and `m` a bound on the read
lengths. Given only the FM-index `bwt (collectionText rs)` of the reads, without access to the
reads themselves, the FSG algorithm outputs row identifiers that, decoded by `rowRead rs`, are
exactly the arcs `(r, t, ℓ)` of the string graph (the irreducible arcs), each exactly once.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Theorem 7, and Section 4 (the algorithm operates only on the FM-index of the reads). -/
theorem fsg_fmQueries_spec {rs : List (List σ)} {Γ : List σ} {m : ℕ} (hnd : rs.Nodup)
    (hR : SubstringFree {r | r ∈ rs}) (hΓ : ∀ r ∈ rs, ∀ c ∈ r, c ∈ Γ) (hΓnd : Γ.Nodup)
    (hm : ∀ r ∈ rs, r.length ≤ m) :
    ((fsg (fmQueries (bwt (collectionText rs))) Γ m).map
      fun e => (rowRead rs e.1, rowRead rs e.2.1, e.2.2)).Nodup ∧
      ∀ r t ℓ, (r, t, ℓ) ∈ (fsg (fmQueries (bwt (collectionText rs))) Γ m).map
        (fun e => (rowRead rs e.1, rowRead rs e.2.1, e.2.2)) ↔
          IsIrreducibleArc {r | r ∈ rs} r t ℓ :=
  fsg_spec (fmQueries_isFaithful hnd) hnd hR hΓ hΓnd hm

end FMIndex

end Cslib.Bioinformatics.Assembly.FMIndexStringGraph
