/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.DelimitedCode

import Mathlib.Tactic.Set
import Mathlib.Tactic.Tauto

/-!
# Alternative splicing events and their codes

A *site* is an exon boundary of an annotated transcript, given by its genomic position and its
type: transcription start site (TSS, `σ`), splice donor (`δ`), splice acceptor (`α`) or
polyadenylation site (PAS, `ω`). Comparing two transcripts `S` and `T` of a locus, a site is
*variable* when exactly one of them uses it and *common* when both do. An *alternative splicing
(AS) event* is the run of variable sites between two consecutive common sites, provided it holds
an alternative splice site: a variable donor or acceptor within the genomic region of both
transcripts. Its *AS code* numbers the variable sites `1, …, g` from 5' to 3', writes each
transcript's structure as the concatenation of the numbers and type symbols of the sites it uses
(`0` when it uses none), and joins the two structures with a comma, ordered by their first site.
This module formalizes these definitions of Sammeth, Foissac and Guigó and proves that the code
is a complete invariant of the relative structure of an event: its site types and the transcript
of each site, up to exchanging the transcripts.

## Lean conventions

* Positions are integers and a transcript is a `List Site`, read in list order. Two sites are the
  same site when both their positions and their types agree.
* The virtual first and last sites of a locus are sites `lo` and `hi` supplied as arguments; the
  extended transcripts are `lo :: S ++ [hi]` and `lo :: T ++ [hi]`. Results that use the 5' to 3'
  order assume that the positions along the extended transcripts strictly increase.
* The genomic region of a transcript runs from the position of its first site to that of its
  last site; an empty transcript has no region.
* Codes are lists of characters: the code written `0,1-2^` is `['0', ',', '1', '-', '2', '^']`.
  Numbers are written in decimal (`Nat.toDigits 10`).

## Main definitions

* `IsVariable S T s`: exactly one of `S` and `T` uses the site `s`.
* `IsAltSpliceSite S T s`: `s` is a variable donor or acceptor within the regions of `S` and `T`.
* `IsASEvent lo hi S T b e run`: `run` is an AS event of `S` and `T` with common flanks `b`, `e`.
* `structureTokens X run` and `structureString X run`: the numbered sites of `run` that `X` uses,
  and the structure string of `X`.
* `asCode S T run`: the AS code.

## Main results

* `isASEvent_iff_of_pairwise`: if the positions along both extended transcripts strictly
  increase, the consecutiveness clause of an AS event follows from its other clauses, so an AS
  event is exactly the list, in genomic order, of all variable sites strictly between two
  consecutive common sites, when one of them is an alternative splice site.
* `asCode_eq_asCode_iff`: for two AS events, of transcripts `S₁`, `T₁` and of `S₂`, `T₂`, the
  codes agree exactly when the two runs have the same list of site types and the list of
  memberships in `S₁` along the first run equals the list of memberships in `S₂` or in `T₂` along
  the second run.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A General Definition of AS Event" (Definitions 1-4)
and "A Flexible Code for Alternative Splicing Events"; Materials and Methods, "A Graph Theoretical
Approach To Extract Pairwise AS Events" (virtual first and last sites).
-/

@[expose] public section

namespace Domains.Biology.Transcriptomics.AlternativeSplicingCode

open MathlibExt.InformationTheory

/-- **Type of a transcript site.** An exon boundary is a transcription start site `tss` (`σ`), a
splice donor `donor` (`δ`), a splice acceptor `acceptor` (`α`) or a polyadenylation site `pas`
(`ω`).

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, Definition 1 (Site). -/
inductive SiteType where
  | tss
  | donor
  | acceptor
  | pas
  deriving DecidableEq

/-- **Transcript site.** An exon boundary, given by its genomic position `pos` and its type
`type`.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, Definition 1 (Site). -/
structure Site where
  pos : ℤ
  type : SiteType
  deriving DecidableEq

/-- **Variable site of two transcripts.** In the comparison of transcripts `S` and `T`, the site
`s` is variable when exactly one of them uses it: `s ∈ S` and `s ∉ T`, or `s ∈ T` and `s ∉ S`.
A site that both use is a common site.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, Definition 2 (Variable Site). -/
def IsVariable (S T : List Site) (s : Site) : Prop :=
  (s ∈ S ∧ s ∉ T) ∨ (s ∈ T ∧ s ∉ S)

/-- **Alternative splice site.** In the comparison of transcripts `S` and `T`, the site `s` is an
alternative splice site when it is variable, it is a donor or an acceptor, and for each `X` of
`S` and `T` there are a first site `a` of `X` (`X.head? = some a`) and a last site `z` of `X`
(`X.getLast? = some z`) with `a.pos ≤ s.pos ≤ z.pos`. When `S` or `T` is empty, no site is an
alternative splice site.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, Definition 3 (Alternative Splice Site). -/
def IsAltSpliceSite (S T : List Site) (s : Site) : Prop :=
  IsVariable S T s ∧ (s.type = .donor ∨ s.type = .acceptor) ∧
    ∀ X ∈ [S, T], ∃ a ∈ X.head?, ∃ z ∈ X.getLast?, a.pos ≤ s.pos ∧ s.pos ≤ z.pos

/-- **Alternative splicing event.** Let `S'` be `lo :: S ++ [hi]` and `T'` be `lo :: T ++ [hi]`,
the transcripts `S` and `T` with the virtual first site `lo` and the virtual last site `hi`
added. The list `run` is an AS event of `S` and `T` with flanks `b` and `e` when

1. `b` and `e` are common sites of `S'` and `T'`, and `b.pos < e.pos`;
2. no common site `s` of `S'` and `T'` has `b.pos < s.pos < e.pos`;
3. the positions along `run` strictly increase;
4. every member `s` of `run` is a variable site of `S'` and `T'` with `b.pos < s.pos < e.pos`,
   and every site of `S'` or `T'` with these two properties is a member of `run`;
5. for each `X` of `S'` and `T'`, the list made of `b`, then the members of `run` that `X` uses in
   their order in `run`, then `e`, is a contiguous block of `X` (`<:+:`);
6. some member of `run` is an alternative splice site of `S` and `T`.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, Definition 4 (AS event), and Materials and Methods,
"A Graph Theoretical Approach To Extract Pairwise AS Events" (virtual first and last sites). -/
def IsASEvent (lo hi : Site) (S T : List Site) (b e : Site) (run : List Site) : Prop :=
  (b ∈ lo :: S ++ [hi] ∧ b ∈ lo :: T ++ [hi]) ∧ (e ∈ lo :: S ++ [hi] ∧ e ∈ lo :: T ++ [hi]) ∧
    b.pos < e.pos ∧
    (∀ s ∈ lo :: S ++ [hi], s ∈ lo :: T ++ [hi] → ¬ (b.pos < s.pos ∧ s.pos < e.pos)) ∧
    run.Pairwise (fun x y => x.pos < y.pos) ∧
    (∀ s ∈ run, IsVariable (lo :: S ++ [hi]) (lo :: T ++ [hi]) s ∧ b.pos < s.pos ∧
      s.pos < e.pos) ∧
    (∀ s ∈ (lo :: S ++ [hi]) ++ (lo :: T ++ [hi]),
      IsVariable (lo :: S ++ [hi]) (lo :: T ++ [hi]) s → b.pos < s.pos → s.pos < e.pos →
        s ∈ run) ∧
    (b :: run.filter (fun s => decide (s ∈ lo :: S ++ [hi])) ++ [e]) <:+: lo :: S ++ [hi] ∧
    (b :: run.filter (fun s => decide (s ∈ lo :: T ++ [hi])) ++ [e]) <:+: lo :: T ++ [hi] ∧
    ∃ s ∈ run, IsAltSpliceSite S T s

/-- **Numbered sites of a transcript in a run.** For a run `[s₁, …, s_g]` and a transcript `X`,
the list of the pairs `(i, sᵢ.type)` over the indices `i` with `sᵢ ∈ X`, in increasing order of
`i`; indices start at `1`.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events". -/
def structureTokens (X run : List Site) : List (ℕ × SiteType) :=
  ((run.zipIdx 1).filter (fun p => decide (p.1 ∈ X))).map (fun p => (p.2, p.1.type))

/-- **Splicing structure string.** The structure string of transcript `X` in the run is `['0']`
when `structureTokens X run` is empty. Otherwise it is the concatenation, over the pairs `(i, t)`
of `structureTokens X run` in order, of the decimal numeral `Nat.toDigits 10 i` followed by the
symbol of `t`: `'['` for `tss`, `'^'` for `donor`, `'-'` for `acceptor` and `']'` for `pas`.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events". -/
def structureString (X run : List Site) : List Char :=
  if structureTokens X run = [] then ['0']
  else
    delimitedEncode (Nat.toDigits 10)
      (fun t => match t with
        | .tss => '['
        | .donor => '^'
        | .acceptor => '-'
        | .pas => ']')
      (structureTokens X run)

/-- **AS code.** Let `A` be `structureString S run` and `B` be `structureString T run`. Let `f_S`
be the index `i` of the first pair `(i, t)` of `structureTokens S run`, with `0` when that list is
empty, and let `f_T` be defined from `structureTokens T run` in the same way. The code is
`A ++ ',' :: B` when `f_S ≤ f_T` and `B ++ ',' :: A` otherwise: the two structure strings
separated by a comma, ordered by their first site.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events". -/
def asCode (S T run : List Site) : List Char :=
  if ((structureTokens S run).map Prod.fst).headD 0 ≤
      ((structureTokens T run).map Prod.fst).headD 0 then
    structureString S run ++ ',' :: structureString T run
  else structureString T run ++ ',' :: structureString S run

/-! ### Consecutiveness of the sites of an event -/

private theorem nodup_of_pairwise {l : List Site} (h : l.Pairwise (fun x y => x.pos < y.pos)) :
    l.Nodup :=
  h.imp fun hxy he => by subst he; exact lt_irrefl _ hxy

private theorem infix_of_pairwise {X run : List Site} {b e : Site}
    (hX : X.Pairwise (fun x y => x.pos < y.pos)) (hb : b ∈ X) (he : e ∈ X) (hbe : b.pos < e.pos)
    (hrun : run.Pairwise (fun x y => x.pos < y.pos))
    (hmem : ∀ s, s ∈ run.filter (fun s => decide (s ∈ X)) ↔
      s ∈ X ∧ b.pos < s.pos ∧ s.pos < e.pos) :
    (b :: run.filter (fun s => decide (s ∈ X)) ++ [e]) <:+: X := by
  obtain ⟨X₁, X₂, rfl⟩ := List.append_of_mem hb
  have hX' := hX
  rw [List.pairwise_append, List.pairwise_cons] at hX'
  obtain ⟨-, ⟨hb₂, hX₂⟩, h₁₂⟩ := hX'
  have he₂ : e ∈ X₂ := by
    rcases List.mem_append.mp he with he | he
    · exact absurd (h₁₂ e he b (by simp)) (by omega)
    · rcases List.mem_cons.mp he with rfl | he
      · omega
      · exact he
  obtain ⟨X₃, X₄, rfl⟩ := List.append_of_mem he₂
  rw [List.pairwise_append, List.pairwise_cons] at hX₂
  obtain ⟨hX₃, ⟨he₄, -⟩, h₃₄⟩ := hX₂
  have hF : run.filter (fun s => decide (s ∈ X₁ ++ b :: (X₃ ++ e :: X₄))) = X₃ := by
    apply List.Perm.eq_of_pairwise (le := fun x y => x.pos < y.pos)
    · intro x y _ _ hxy hyx
      exact absurd (hxy.trans hyx) (lt_irrefl _)
    · exact hrun.filter _
    · exact hX₃
    · rw [List.perm_ext_iff_of_nodup (nodup_of_pairwise (hrun.filter _)) (nodup_of_pairwise hX₃)]
      intro s
      rw [hmem]
      constructor
      · rintro ⟨hs, hbs, hse⟩
        simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with hs | rfl | hs | rfl | hs
        · exact absurd (h₁₂ s hs b (by simp)) (by omega)
        · omega
        · exact hs
        · omega
        · exact absurd (he₄ s hs) (by omega)
      · intro hs
        exact ⟨by simp [hs], hb₂ s (by simp [hs]), h₃₄ s hs e (by simp)⟩
  rw [hF]
  exact ⟨X₁, X₄, by simp⟩

/-- **AS events are the variable runs between consecutive common sites.** Let `lo` and `hi` be
the virtual first and last sites, and suppose that the positions along the extended transcripts
`lo :: S ++ [hi]` and `lo :: T ++ [hi]` strictly increase. Then `run` is an AS event of `S` and
`T` with flanks `b` and `e` exactly when `b` and `e` are common sites of the extended transcripts
with `b.pos < e.pos`, no common site lies strictly between them, the positions along `run`
strictly increase, the members of `run` are the variable sites of the extended transcripts
strictly between `b` and `e` (every member is one and every such site of either extended
transcript is a member), and some member of `run` is an alternative splice site of `S` and `T`.
In particular, the sites of each extended transcript in such a run, together with `b` and `e`,
form a contiguous block of that transcript.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, Definition 4 (AS event). -/
theorem isASEvent_iff_of_pairwise {lo hi b e : Site} {S T run : List Site}
    (hS : (lo :: S ++ [hi]).Pairwise (fun x y => x.pos < y.pos))
    (hT : (lo :: T ++ [hi]).Pairwise (fun x y => x.pos < y.pos)) :
    IsASEvent lo hi S T b e run ↔
      (b ∈ lo :: S ++ [hi] ∧ b ∈ lo :: T ++ [hi]) ∧
        (e ∈ lo :: S ++ [hi] ∧ e ∈ lo :: T ++ [hi]) ∧ b.pos < e.pos ∧
        (∀ s ∈ lo :: S ++ [hi], s ∈ lo :: T ++ [hi] → ¬ (b.pos < s.pos ∧ s.pos < e.pos)) ∧
        run.Pairwise (fun x y => x.pos < y.pos) ∧
        (∀ s ∈ run, IsVariable (lo :: S ++ [hi]) (lo :: T ++ [hi]) s ∧ b.pos < s.pos ∧
          s.pos < e.pos) ∧
        (∀ s ∈ (lo :: S ++ [hi]) ++ (lo :: T ++ [hi]),
          IsVariable (lo :: S ++ [hi]) (lo :: T ++ [hi]) s → b.pos < s.pos → s.pos < e.pos →
            s ∈ run) ∧
        ∃ s ∈ run, IsAltSpliceSite S T s := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, -, -, h10⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h10⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h10⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, h10⟩
    · refine infix_of_pairwise hS h1.1 h2.1 h3 h5 fun s => ?_
      rw [List.mem_filter, decide_eq_true_iff]
      constructor
      · rintro ⟨hs, hsS⟩
        exact ⟨hsS, (h6 s hs).2⟩
      · rintro ⟨hsS, hbs, hse⟩
        have hv : IsVariable (lo :: S ++ [hi]) (lo :: T ++ [hi]) s :=
          Or.inl ⟨hsS, fun hsT => h4 s hsS hsT ⟨hbs, hse⟩⟩
        exact ⟨h7 s (List.mem_append_left _ hsS) hv hbs hse, hsS⟩
    · refine infix_of_pairwise hT h1.2 h2.2 h3 h5 fun s => ?_
      rw [List.mem_filter, decide_eq_true_iff]
      constructor
      · rintro ⟨hs, hsT⟩
        exact ⟨hsT, (h6 s hs).2⟩
      · rintro ⟨hsT, hbs, hse⟩
        have hv : IsVariable (lo :: S ++ [hi]) (lo :: T ++ [hi]) s :=
          Or.inr ⟨hsT, fun hsS => h4 s hsS hsT ⟨hbs, hse⟩⟩
        exact ⟨h7 s (List.mem_append_right _ hsT) hv hbs hse, hsT⟩

/-! ### The code as a function of the site types and the transcript memberships -/

private def sym : SiteType → Char
  | .tss => '['
  | .donor => '^'
  | .acceptor => '-'
  | .pas => ']'

private theorem sym_injective : Function.Injective sym := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem sym_isDigit (t : SiteType) : (sym t).isDigit = false := by
  cases t <;> decide

private def render (l : List (ℕ × SiteType)) : List Char :=
  if l = [] then ['0'] else delimitedEncode (Nat.toDigits 10) sym l

private theorem structureString_eq (X run : List Site) :
    structureString X run = render (structureTokens X run) := by
  unfold structureString render
  split_ifs
  · rfl
  · congr 1

private theorem render_injective : Function.Injective render := by
  have key : ∀ l : List (ℕ × SiteType), l ≠ [] →
      delimitedEncode (Nat.toDigits 10) sym l ≠ ['0'] := by
    rintro (_ | ⟨⟨n, t⟩, l⟩) hl h
    · exact hl rfl
    · have hlen := congrArg List.length h
      have hpos : (Nat.toDigits 10 n).length ≠ 0 := by
        simp
      simp [delimitedEncode, delimitedWord] at hlen
      omega
  intro l₁ l₂ h
  unfold render at h
  split_ifs at h with h₁ h₂ h₂
  · rw [h₁, h₂]
  · exact absurd h.symm (key l₂ h₂)
  · exact absurd h (key l₁ h₁)
  · exact decimalEncode_injective sym_injective sym_isDigit h

private theorem comma_not_mem_render (l : List (ℕ × SiteType)) : ',' ∉ render l := by
  unfold render
  split_ifs
  · decide
  · rw [mem_delimitedEncode]
    rintro ⟨⟨n, t⟩, -, hc | hc⟩
    · exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc) (by decide)
    · change ',' = sym t at hc
      cases t <;> exact absurd hc (by decide)

private theorem comma_split {u v u' v' : List Char} (hu : ',' ∉ u) (hu' : ',' ∉ u')
    (h : u ++ ',' :: v = u' ++ ',' :: v') : u = u' ∧ v = v' := by
  rcases List.append_eq_append_iff.mp h with ⟨m, hm, hm'⟩ | ⟨m, hm, hm'⟩
  · cases m with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq, true_and] at hm hm'
      exact ⟨hm.symm, hm'⟩
    | cons c m =>
      simp only [List.cons_append, List.cons.injEq] at hm'
      exact absurd (show ',' ∈ u' by rw [hm, ← hm'.1]; simp) hu'
  · cases m with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq, true_and] at hm hm'
      exact ⟨hm, hm'.symm⟩
    | cons c m =>
      simp only [List.cons_append, List.cons.injEq] at hm'
      exact absurd (show ',' ∈ u by rw [hm, ← hm'.1]; simp) hu

private def tokensOf (k : ℕ) (p : List (SiteType × Bool)) (c : Bool) : List (ℕ × SiteType) :=
  ((p.zipIdx k).filter (fun x => decide (x.1.2 = c))).map (fun x => (x.2, x.1.1))

private theorem tokensOf_nil (k : ℕ) (c : Bool) : tokensOf k [] c = [] :=
  rfl

private theorem tokensOf_cons (k : ℕ) (x : SiteType × Bool) (p : List (SiteType × Bool))
    (c : Bool) :
    tokensOf k (x :: p) c = (if x.2 = c then [(k, x.1)] else []) ++ tokensOf (k + 1) p c := by
  unfold tokensOf
  rw [List.zipIdx_cons, List.filter_cons]
  split_ifs <;> simp_all

private theorem le_of_mem_tokensOf {k : ℕ} {p : List (SiteType × Bool)} {c : Bool}
    {y : ℕ × SiteType} (hy : y ∈ tokensOf k p c) : k ≤ y.1 := by
  induction p generalizing k with
  | nil => simp [tokensOf_nil] at hy
  | cons x p ih =>
    rw [tokensOf_cons, List.mem_append] at hy
    rcases hy with hy | hy
    · split_ifs at hy
      · simp only [List.mem_singleton] at hy
        rw [hy]
      · simp at hy
    · have := ih hy
      omega

private theorem tokensOf_swap (k : ℕ) (p : List (SiteType × Bool)) (c : Bool) :
    tokensOf k (p.map fun x => (x.1, !x.2)) c = tokensOf k p (!c) := by
  induction p generalizing k with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨t, b⟩ := x
    rw [List.map_cons, tokensOf_cons, tokensOf_cons, ih]
    cases b <;> cases c <;> rfl

private theorem structureTokens_eq (X run : List Site) :
    structureTokens X run = tokensOf 1 (run.map fun s => (s.type, decide (s ∈ X))) true := by
  unfold structureTokens
  suffices h : ∀ k, ((run.zipIdx k).filter (fun p => decide (p.1 ∈ X))).map
      (fun p => (p.2, p.1.type)) = tokensOf k (run.map fun s => (s.type, decide (s ∈ X))) true
    from h 1
  induction run with
  | nil => intro k; rfl
  | cons s run ih =>
    intro k
    rw [List.zipIdx_cons, List.filter_cons, List.map_cons, tokensOf_cons, ← ih (k + 1)]
    by_cases hs : s ∈ X <;> simp [hs]

private theorem eq_of_tokensOf_eq {k : ℕ} {p q : List (SiteType × Bool)}
    (h : ∀ c, tokensOf k p c = tokensOf k q c) : p = q := by
  induction p generalizing k q with
  | nil =>
    cases q with
    | nil => rfl
    | cons y q =>
      have h' := h y.2
      simp [tokensOf_nil, tokensOf_cons] at h'
  | cons x p ih =>
    cases q with
    | nil =>
      have h' := h x.2
      simp [tokensOf_nil, tokensOf_cons] at h'
    | cons y q =>
      obtain ⟨t, b⟩ := x
      obtain ⟨t', b'⟩ := y
      by_cases hbb : b' = b
      · subst hbb
        have hx := h b'
        simp only [tokensOf_cons, ite_true, List.singleton_append, List.cons.injEq,
          Prod.mk.injEq, true_and] at hx
        have ht : ∀ c, tokensOf (k + 1) p c = tokensOf (k + 1) q c := by
          intro c
          have hc := h c
          simp only [tokensOf_cons] at hc
          by_cases hbc : b' = c
          · simp only [hbc, ite_true, List.singleton_append, List.cons.injEq] at hc
            exact hc.2
          · simpa only [hbc, ite_false, List.nil_append] using hc
        rw [hx.1, ih ht]
      · have hx := h b
        simp only [tokensOf_cons, ite_true, hbb, ite_false, List.singleton_append,
          List.nil_append] at hx
        have hmem : (k, t) ∈ tokensOf (k + 1) q b := by
          rw [← hx]
          simp
        have := le_of_mem_tokensOf hmem
        dsimp only at this
        omega

private theorem headD_tokensOf_ne {k : ℕ} (hk : 1 ≤ k) {p : List (SiteType × Bool)}
    (hp : p ≠ []) :
    ((tokensOf k p true).map Prod.fst).headD 0 ≠ ((tokensOf k p false).map Prod.fst).headD 0 := by
  obtain ⟨⟨t, b⟩, p, rfl⟩ := List.exists_cons_of_ne_nil hp
  have key : ∀ c, ((tokensOf (k + 1) p c).map Prod.fst).headD 0 ≠ k := by
    intro c
    cases hq : tokensOf (k + 1) p c with
    | nil =>
      simp
      omega
    | cons y q =>
      have hy : y ∈ tokensOf (k + 1) p c := by rw [hq]; simp
      have := le_of_mem_tokensOf hy
      simp
      omega
  cases b
  · simpa [tokensOf_cons] using key true
  · simpa [tokensOf_cons, eq_comm] using key false

private def ordJoin (x y : List (ℕ × SiteType)) : List Char :=
  if (x.map Prod.fst).headD 0 ≤ (y.map Prod.fst).headD 0 then render x ++ ',' :: render y
  else render y ++ ',' :: render x

private theorem asCode_eq_ordJoin (S T run : List Site) :
    asCode S T run = ordJoin (structureTokens S run) (structureTokens T run) := by
  simp only [asCode, ordJoin, structureString_eq]

private theorem ordJoin_comm {x y : List (ℕ × SiteType)}
    (h : (x.map Prod.fst).headD 0 = (y.map Prod.fst).headD 0 → x = y) :
    ordJoin x y = ordJoin y x := by
  unfold ordJoin
  split_ifs with h₁ h₂ h₂
  · rw [h (le_antisymm h₁ h₂)]
  · rfl
  · rfl
  · omega

private theorem ordJoin_inj {x y x' y' : List (ℕ × SiteType)} (h : ordJoin x y = ordJoin x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  have key : ∀ {u v u' v' : List (ℕ × SiteType)},
      render u ++ ',' :: render v = render u' ++ ',' :: render v' → u = u' ∧ v = v' := by
    intro u v u' v' huv
    obtain ⟨h₁, h₂⟩ := comma_split (comma_not_mem_render u) (comma_not_mem_render u') huv
    exact ⟨render_injective h₁, render_injective h₂⟩
  unfold ordJoin at h
  split_ifs at h
  · exact Or.inl (key h)
  · obtain ⟨h₁, h₂⟩ := key h
    exact Or.inr ⟨h₁, h₂⟩
  · obtain ⟨h₁, h₂⟩ := key h
    exact Or.inr ⟨h₂, h₁⟩
  · obtain ⟨h₁, h₂⟩ := key h
    exact Or.inl ⟨h₂, h₁⟩

private theorem eq_of_map_fst_snd {R R' : List (SiteType × Bool)}
    (h₁ : R.map Prod.fst = R'.map Prod.fst) (h₂ : R.map Prod.snd = R'.map Prod.snd) : R = R' := by
  induction R generalizing R' with
  | nil => cases R' <;> simp_all
  | cons x R ih =>
    cases R' with
    | nil => simp at h₁
    | cons y R' =>
      simp only [List.map_cons, List.cons.injEq] at h₁ h₂
      rw [Prod.ext h₁.1 h₂.1, ih h₁.2 h₂.2]

private theorem memberships_eq_not {S T run : List Site} (h : ∀ s ∈ run, IsVariable S T s) :
    run.map (fun s => decide (s ∈ T)) = run.map (fun s => !decide (s ∈ S)) := by
  refine List.map_congr_left fun s hs => ?_
  rcases h s hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]

private theorem asCode_eq_ordJoin_tokensOf {S T run : List Site}
    (h : ∀ s ∈ run, IsVariable S T s) :
    asCode S T run = ordJoin (tokensOf 1 (run.map fun s => (s.type, decide (s ∈ S))) true)
      (tokensOf 1 (run.map fun s => (s.type, decide (s ∈ S))) false) := by
  have hT : run.map (fun s => (s.type, decide (s ∈ T))) =
      (run.map fun s => (s.type, decide (s ∈ S))).map fun x => (x.1, !x.2) := by
    rw [List.map_map]
    refine List.map_congr_left fun s hs => ?_
    rcases h s hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
  rw [asCode_eq_ordJoin, structureTokens_eq, structureTokens_eq, hT, tokensOf_swap]
  rfl

private theorem asCode_eq_iff_of_isVariable {S T run S₂ T₂ run₂ : List Site}
    (h : ∀ s ∈ run, IsVariable S T s) (h₂ : ∀ s ∈ run₂, IsVariable S₂ T₂ s) :
    asCode S T run = asCode S₂ T₂ run₂ ↔ run.map Site.type = run₂.map Site.type ∧
      (run.map (fun s => decide (s ∈ S)) = run₂.map (fun s => decide (s ∈ S₂)) ∨
        run.map (fun s => decide (s ∈ S)) = run₂.map (fun s => decide (s ∈ T₂))) := by
  rw [asCode_eq_ordJoin_tokensOf h, asCode_eq_ordJoin_tokensOf h₂, memberships_eq_not h₂]
  set P := run.map fun s => (s.type, decide (s ∈ S)) with hP
  set Q := run₂.map fun s => (s.type, decide (s ∈ S₂)) with hQ
  have hP₁ : P.map Prod.fst = run.map Site.type := by rw [hP, List.map_map]; rfl
  have hP₂ : P.map Prod.snd = run.map (fun s => decide (s ∈ S)) := by rw [hP, List.map_map]; rfl
  have hQ₁ : Q.map Prod.fst = run₂.map Site.type := by rw [hQ, List.map_map]; rfl
  have hQ₂ : Q.map Prod.snd = run₂.map (fun s => decide (s ∈ S₂)) := by
    rw [hQ, List.map_map]; rfl
  have hQ₃ : (Q.map fun x => (x.1, !x.2)).map Prod.snd = run₂.map (fun s => !decide (s ∈ S₂)) := by
    rw [hQ, List.map_map, List.map_map]; rfl
  have hQ₄ : (Q.map fun x => (x.1, !x.2)).map Prod.fst = run₂.map Site.type := by
    rw [List.map_map, ← hQ₁]; rfl
  constructor
  · intro hc
    rcases ordJoin_inj hc with ⟨ht, hf⟩ | ⟨ht, hf⟩
    · have hPQ : P = Q := eq_of_tokensOf_eq fun c => by cases c; exacts [hf, ht]
      exact ⟨by rw [← hP₁, ← hQ₁, hPQ], Or.inl (by rw [← hP₂, ← hQ₂, hPQ])⟩
    · have hPQ : P = Q.map fun x => (x.1, !x.2) :=
        eq_of_tokensOf_eq (k := 1) fun c => by cases c <;> simp [tokensOf_swap, ht, hf]
      exact ⟨by rw [← hP₁, ← hQ₄, hPQ], Or.inr (by rw [← hP₂, ← hQ₃, hPQ])⟩
  · rintro ⟨ht, hb | hb⟩
    · have hPQ : P = Q := eq_of_map_fst_snd (by rw [hP₁, hQ₁, ht]) (by rw [hP₂, hQ₂, hb])
      rw [hPQ]
    · have hPQ : P = Q.map fun x => (x.1, !x.2) :=
        eq_of_map_fst_snd (by rw [hP₁, hQ₄, ht]) (by rw [hP₂, hQ₃, hb])
      rw [hPQ, tokensOf_swap, tokensOf_swap, Bool.not_true, Bool.not_false]
      apply ordJoin_comm
      intro heq
      by_cases hQe : Q = []
      · simp [hQe, tokensOf_nil]
      · exact absurd heq.symm (headD_tokensOf_ne le_rfl hQe)

private theorem isVariable_of_extended {lo hi s : Site} {S T : List Site}
    (h : IsVariable (lo :: S ++ [hi]) (lo :: T ++ [hi]) s) : IsVariable S T s := by
  unfold IsVariable at h ⊢
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at h
  tauto

/-- **Complete invariant of the relative structure of an alternative splicing event.** The AS code
is a complete invariant of the relative structure of an event: its site types and the transcript of
each site, up to exchanging the transcripts. Let `run₁` be an AS event of transcripts `S₁` and `T₁`
(with virtual sites `lo₁`, `hi₁` and flanks `b₁`, `e₁`), and let `run₂` be an AS event of
transcripts `S₂` and `T₂` (with virtual sites `lo₂`, `hi₂` and flanks `b₂`, `e₂`). Then
`asCode S₁ T₁ run₁ = asCode S₂ T₂ run₂` exactly when the two runs have the same list of site types
and the list of memberships `s ∈ S₁` along `run₁` equals either the list of memberships `s ∈ S₂`
along `run₂` or the list of memberships `s ∈ T₂` along `run₂`, the second case being the first
with the two transcripts of the second event exchanged.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events". -/
theorem asCode_eq_asCode_iff {lo₁ hi₁ b₁ e₁ lo₂ hi₂ b₂ e₂ : Site}
    {S₁ T₁ run₁ S₂ T₂ run₂ : List Site} (h₁ : IsASEvent lo₁ hi₁ S₁ T₁ b₁ e₁ run₁)
    (h₂ : IsASEvent lo₂ hi₂ S₂ T₂ b₂ e₂ run₂) :
    asCode S₁ T₁ run₁ = asCode S₂ T₂ run₂ ↔ run₁.map Site.type = run₂.map Site.type ∧
      (run₁.map (fun s => decide (s ∈ S₁)) = run₂.map (fun s => decide (s ∈ S₂)) ∨
        run₁.map (fun s => decide (s ∈ S₁)) = run₂.map (fun s => decide (s ∈ T₂))) := by
  obtain ⟨-, -, -, -, -, hv₁, -⟩ := h₁
  obtain ⟨-, -, -, -, -, hv₂, -⟩ := h₂
  exact asCode_eq_iff_of_isVariable (fun s hs => isVariable_of_extended (hv₁ s hs).1)
    (fun s hs => isVariable_of_extended (hv₂ s hs).1)

end Domains.Biology.Transcriptomics.AlternativeSplicingCode
