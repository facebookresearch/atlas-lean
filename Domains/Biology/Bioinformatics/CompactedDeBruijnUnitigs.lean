/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.BidirectedDeBruijn
public import CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Compaction of a set of DNA k-mers

Use `0, 1, 2, 3 : Fin 4` for `A, C, G, T`, respectively. In the oriented, node-centric
assembly graph, a vertex is a word in the input set `K`; an edge matches a suffix to a prefix.
`CompactedDeBruijn` supplies these definitions, maximal non-branching paths, a single canonical
cut for each circular unitig, and the walk correspondence at k-mer resolution. In particular,
a read may start or end *inside* a unitig. Strand identification in a bidirected graph is a
different convention; no reverse-complement identification is made in this graph.

We count the vertices saved by contraction, characterize strict savings by unique left and
right nucleotide extensions of an overlap, and recover a unique compacted walk with offsets
from its DNA spelling. A forced self-loop on a single k-mer saves no vertex.

Source: R. Chikhi, A. Limasset and P. Medvedev, *Compacting de Bruijn graphs from sequencing
data quickly and in low memory*, Bioinformatics 32 (2016), i201–i208, §3 (graph and unitig
definitions) and §5, Lemma 2 (partition without circular unitigs). The circular convention
and offset correspondence use `Cslib.Bioinformatics.Assembly.CompactedDeBruijn`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.CompactedDeBruijnUnitigs

open Cslib.Bioinformatics.Assembly.DeBruijn
open Cslib.Bioinformatics.Assembly.CompactedDeBruijn

private theorem sum_unitig_lengths (K : Finset (List (Fin 4))) :
    ∑ P ∈ compactedVertices K, P.length = K.card := by
  have cover : (compactedVertices K).biUnion List.toFinset = K := by
    ext w
    constructor
    · intro h
      obtain ⟨P, hP, hw⟩ := Finset.mem_biUnion.mp h
      exact (mem_compactedVertices.mp hP).1.1.mem (List.mem_toFinset.mp hw)
    · intro hw
      obtain ⟨P, hP, hwP⟩ := exists_compactedVertex hw
      exact Finset.mem_biUnion.mpr ⟨P, hP, List.mem_toFinset.mpr hwP⟩
  calc
    _ = ∑ P ∈ compactedVertices K, P.toFinset.card := Finset.sum_congr rfl fun P hP =>
      (List.toFinset_card_of_nodup (mem_compactedVertices.mp hP).1.1.nodup).symm
    _ = ((compactedVertices K).biUnion List.toFinset).card := by
      symm
      apply Finset.card_biUnion
      intro P hP Q hQ hne
      exact Finset.disjoint_left.mpr fun _ hp hq => hne (compactedVertex_unique hP hQ
        (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq))
    _ = K.card := congrArg Finset.card cover

private theorem savings (K : Finset (List (Fin 4))) :
    (compactedVertices K).card + ∑ P ∈ compactedVertices K, (P.length - 1) = K.card := by
  calc
    _ = ∑ P ∈ compactedVertices K, (1 + (P.length - 1)) := by simp [Finset.sum_add_distrib]
    _ = ∑ P ∈ compactedVertices K, P.length := Finset.sum_congr rfl fun P hP => by
      have := List.length_pos_iff.mpr (mem_compactedVertices.mp hP).1.1.ne_nil
      omega
    _ = K.card := sum_unitig_lengths K

private theorem shrinks_iff_long (K : Finset (List (Fin 4))) :
    (compactedVertices K).card < K.card ↔ ∃ P ∈ compactedVertices K, 1 < P.length := by
  have h := savings K
  constructor
  · intro hlt
    by_contra! hall
    have hz : ∑ P ∈ compactedVertices K, (P.length - 1) = 0 :=
      Finset.sum_eq_zero fun P hP => Nat.sub_eq_zero_of_le (hall P hP)
    omega
  · rintro ⟨P, hP, hlen⟩
    have hle := Finset.single_le_sum (f := fun Q : List (List (Fin 4)) => Q.length - 1)
      (fun Q _ => Nat.zero_le _) hP
    omega

private theorem shrinks_iff_forced (K : Finset (List (Fin 4))) :
    (compactedVertices K).card < K.card ↔ ∃ u v, u ≠ v ∧ Forced K u v := by
  rw [shrinks_iff_long]
  constructor
  · rintro ⟨P, hP, hlen⟩
    have hnb := (mem_compactedVertices.mp hP).1.1
    refine ⟨P[0], P[1], ?_, hnb.forced 0 hlen⟩
    intro he
    have := (List.Nodup.getElem_inj_iff hnb.nodup).mp he
    omega
  · rintro ⟨u, v, hne, hf⟩
    obtain ⟨P, hP, hu⟩ := exists_compactedVertex hf.1.1
    refine ⟨P, hP, ?_⟩
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (mem_compactedVertices.mp hP).1.1.ne_nil
    cases t with
    | cons b t => simp
    | nil =>
      obtain rfl : u = a := List.mem_singleton.mp hu
      have hpair : IsNonBranching K [u, v] := by
        refine ⟨by simp, ?_, by simp [hne], ?_⟩
        · simpa using And.intro hf.1.1 hf.1.2.1
        · simpa using hf
      exact False.elim (((mem_compactedVertices.mp hP).1.2 v hf.1.2.1).2 hpair)

/-- For a finite set `K` of DNA words all of length `k ≥ 1`, every member lies in a unique
compacted vertex (circular unitigs cut at their least k-mer); each maximal non-branching path
`P` spells `k + P.length - 1` bases and its windows recover `P`. The compacted count is at most
`K.card`, with exact saving the sum of `P.length - 1` over the compacted vertices. It is strictly
smaller exactly when some edge between distinct k-mers has source out-degree and target
in-degree both one.

Source: Chikhi, Limasset and Medvedev (2016), §3 (definitions), §5, Lemma 2 (partition in the
absence of circular unitigs). Spelling and partition including cycles use `CompactedDeBruijn`;
the savings identity and strictness criterion are derived here. -/
theorem dnaUnitigAccounting {k : ℕ} (hk : 1 ≤ k) (K : Finset (List (Fin 4)))
    (hK : ∀ w ∈ K, w.length = k) :
    (∀ w ∈ K, ∃! P, P ∈ compactedVertices K ∧ w ∈ P) ∧
    (∀ P, IsUnitig K P → (spell P).length = k + P.length - 1 ∧ kmers k (spell P) = P) ∧
    (compactedVertices K).card ≤ K.card ∧
    (compactedVertices K).card + ∑ P ∈ compactedVertices K, (P.length - 1) = K.card ∧
    ((compactedVertices K).card < K.card ↔ ∃ u v, u ≠ v ∧ Forced K u v) := by
  obtain ⟨_, hspell, hpart, _⟩ := compactedDeBruijn_properties k hk K hK
  exact ⟨hpart, hspell, card_compactedVertices_le, savings K, shrinks_iff_forced K⟩

private theorem flank_adj {K : Finset (List (Fin 4))} {p : List (Fin 4)} {a b : Fin 4}
    (ha : a :: p ∈ K) (hb : p ++ [b] ∈ K) : deBruijnAdj K (a :: p) (p ++ [b]) :=
  ⟨ha, hb, by simp [kmerEdge]⟩

/-- For a finite set `K` of DNA words all of the same length `k ≥ 1`, an overlap word `p`
(any length), and nucleotides `a, b`, the step from `a :: p` to `p ++ [b]` is forced exactly
when the only left base extending `p` into `K` is `a` and the only right base is `b`.
The four possible extensions on each side are `A, C, G, T` in that order.

Source: Chikhi, Limasset and Medvedev (2016), §3 (compactable k-mers); the nucleotide-extension
criterion for the oriented graph is derived here. -/
theorem forced_iff_unique_extensions {k : ℕ} (hk : 1 ≤ k) {K : Finset (List (Fin 4))}
    (hK : ∀ w ∈ K, w.length = k) (p : List (Fin 4)) (a b : Fin 4) :
    Forced K (a :: p) (p ++ [b]) ↔
      (∀ x : Fin 4, x :: p ∈ K ↔ x = a) ∧ (∀ y : Fin 4, p ++ [y] ∈ K ↔ y = b) := by
  constructor
  · intro hf
    constructor
    · intro x
      exact ⟨fun hx => (List.cons.inj (eq_of_forced_of_adj' hf (flank_adj hx hf.1.2.1))).1,
        fun h => h ▸ hf.1.1⟩
    · intro y
      refine ⟨fun hy => ?_, fun h => h ▸ hf.1.2.1⟩
      simpa using eq_of_forced_of_adj hf (flank_adj hf.1.1 hy)
  · rintro ⟨hl, hr⟩
    have e := flank_adj ((hl a).mpr rfl) ((hr b).mpr rfl)
    have nonempty (w : List (Fin 4)) (hw : w ∈ K) : w ≠ [] :=
      List.ne_nil_of_length_pos (by rw [hK w hw]; omega)
    refine ⟨e, Finset.card_eq_one.mpr ⟨p ++ [b], ?_⟩, Finset.card_eq_one.mpr ⟨a :: p, ?_⟩⟩
    · ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hadj⟩
        obtain ⟨q, y, rfl⟩ := (List.eq_nil_or_concat w).resolve_left (nonempty w hw)
        have hq : p = q := by simpa [kmerEdge] using hadj.2.2
        subst q
        simp only [List.concat_eq_append] at hw ⊢
        rw [(hr y).mp hw]
      · rintro rfl
        exact ⟨e.2.1, e⟩
    · ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hadj⟩
        obtain ⟨x, q, rfl⟩ := List.exists_cons_of_ne_nil (nonempty w hw)
        have hq : q = p := by simpa [kmerEdge] using hadj.2.2
        subst q
        rw [(hl x).mp hw]
      · rintro rfl
        exact ⟨e.1, e⟩

/-- For a finite set `K` of DNA words all of length `k ≥ 1` and any DNA string `s`, there is
exactly one compacted walk with valid start and end offsets spelling `s` at k-mer resolution
if and only if `s` has at least `k` bases and all its length-`k` windows belong to `K`.
The offsets count k-mers omitted from the first and last unitigs, respectively.

Source: Chikhi, Limasset and Medvedev (2016), §3 (overlap and unitig definitions). Uniqueness
from the DNA spelling, including partial-unitig and circular walks, is derived here from the
walk correspondence of `CompactedDeBruijn`. -/
theorem unique_compacted_spelling_iff {k : ℕ} (hk : 1 ≤ k) (K : Finset (List (Fin 4)))
    (hK : ∀ w ∈ K, w.length = k) (s : List (Fin 4)) :
    (∃! t : List (List (List (Fin 4))) × ℕ × ℕ,
      IsOffsetWalk K t.1 t.2.1 t.2.2 ∧ spell (reading t.1 t.2.1 t.2.2) = s) ↔
      k ≤ s.length ∧ ∀ w ∈ kmers k s, w ∈ K := by
  have lang : (∃ W, IsWalk K W ∧ spell W = s) ↔ k ≤ s.length ∧ ∀ w ∈ kmers k s, w ∈ K :=
    Set.ext_iff.mp (setOf_spell_isWalk hk hK) s
  constructor
  · rintro ⟨⟨Ps, a, b⟩, ⟨hX, hs⟩, _⟩
    exact lang.mp ⟨_, hX.isWalk, hs⟩
  · intro hs
    obtain ⟨W, hW, hspell⟩ := lang.mpr hs
    obtain ⟨Ps, a, b, hX, hread⟩ := exists_offsetWalk W hW
    refine ⟨(Ps, a, b), ⟨hX, (congrArg spell hread).trans hspell⟩, ?_⟩
    rintro ⟨Qs, c, d⟩ ⟨hY, hy⟩
    have same : reading Qs c d = W := calc
      _ = kmers k (spell (reading Qs c d)) := (hY.isWalk.kmers_spell hk hK).1.symm
      _ = kmers k (spell W) := congrArg (kmers k) (hy.trans hspell.symm)
      _ = W := (hW.kmers_spell hk hK).1
    obtain ⟨rfl, rfl, rfl⟩ := offsetWalk_unique W Qs Ps c d a b hY hX same hread
    rfl

open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn in
/-- For any two DNA words `u` and `v`, their unsigned bidirected vertex representatives (the
word components of `signed`, without the strand bits) agree if and only if `u = v` or `u`
is the Watson–Crick reverse complement of `v`. No odd-length assumption is needed.

Source: A. Rahman and P. Medvedev, Genome Research 32 (2022), 1746–1753, Methods,
Preliminaries (canonical k-mers and vertex sides); the equivalence for unsigned representatives
is derived here. -/
theorem same_bidirected_vertex_iff (u v : List (Fin 4)) :
    (ofLex (signed dnaComplement u)).1 = (ofLex (signed dnaComplement v)).1 ↔
      u = v ∨ u = rc dnaComplement v := by
  have key (w : List (Fin 4)) :
      (ofLex (signed dnaComplement w)).1 = min w (rc dnaComplement w) := by
    by_cases h : w ≤ rc dnaComplement w
    · simp [signed, h]
    · simp [signed, h, min_eq_right (le_of_not_ge h)]
  simp only [key]
  constructor
  · intro he
    rcases min_choice u (rc dnaComplement u) with hu | hu <;>
      rcases min_choice v (rc dnaComplement v) with hv | hv <;> rw [hu, hv] at he
    · exact Or.inl he
    · exact Or.inr he
    · right
      simpa only [rc_rc dnaComplement_involutive] using congrArg (rc dnaComplement) he
    · left
      simpa only [rc_rc dnaComplement_involutive] using congrArg (rc dnaComplement) he
  · rintro (rfl | rfl)
    · rfl
    · rw [rc_rc dnaComplement_involutive, min_comm]

end Domains.Biology.Bioinformatics.CompactedDeBruijnUnitigs
