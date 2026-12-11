/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ArrayDNASynthesis
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range

import Mathlib.Data.List.OfFn

/-!
# Fragment lengths in chain-termination sequencing

The sugar and nucleotide model comprises
`WantedExt.Biology.ChainTerminationFragmentLengthsWanted.SugarKind`,
`WantedExt.Biology.ChainTerminationFragmentLengthsWanted.Nucleotide`,
`WantedExt.Biology.ChainTerminationFragmentLengthsWanted.Extendable`, and
`WantedExt.Biology.ChainTerminationFragmentLengthsWanted.extendFrag`.
`WantedExt.Biology.ChainTerminationFragmentLengthsWanted.primerNts` and
`WantedExt.Biology.ChainTerminationFragmentLengthsWanted.terminatedCopy` construct copies;
`WantedExt.Biology.ChainTerminationFragmentLengthsWanted.chainTerminationProducts`,
`WantedExt.Biology.ChainTerminationFragmentLengthsWanted.gelLadder`, and
`WantedExt.Biology.ChainTerminationFragmentLengthsWanted.terminalComplement` model their readout.

## Main results

`WantedExt.Biology.ChainTerminationFragmentLengthsWanted.fragment_lengths_determine_template`
proves the fragment lengths, termination, and reconstruction of the template beyond the primer.

Sources: F. Sanger, S. Nicklen and A. R. Coulson, _DNA sequencing with chain-terminating
inhibitors_, Proc. Natl. Acad. Sci. USA 74(12) (1977) 5463–5467,
https://doi.org/10.1073/pnas.74.12.5463; OpenStax, _Biology 2e_ (2018), Section 17.3
"Whole-Genome Sequencing", https://openstax.org/books/biology-2e/pages/17-3-whole-genome-sequencing;
E. E. Abali et al., _Lippincott Illustrated Reviews: Biochemistry_, 9th ed., Wolters Kluwer,
2025, Chapter 34, Section III.C, "Sequencing cloned DNA fragments".
-/

@[expose] public section

namespace WantedExt.Biology.ChainTerminationFragmentLengthsWanted

open Domains.Biology.ComputationalBiology.ArrayDNASynthesis (Base)

/-- **Sugar kind of an incorporated nucleotide.** Either deoxy, a normal deoxynucleotide
(dNTP), which retains the 3′ hydroxyl, or dideoxy, a dideoxynucleotide (ddNTP), which lacks
it. -/
inductive SugarKind where
  | deoxy | dideoxy
  deriving DecidableEq, Repr

/-- **An incorporated nucleotide: a DNA base with its sugar kind.** A pair of a base and a
sugar kind. -/
structure Nucleotide where
  base : Base
  sugar : SugarKind
  deriving DecidableEq, Repr

/-- **Whether a growing chain can be extended.** A chain is extendable exactly when its last
nucleotide (if any) is a deoxynucleotide, that is, it still has the 3′ hydroxyl; the empty
chain is extendable. -/
def Extendable (frag : List Nucleotide) : Bool :=
  match frag.getLast? with
  | none => true
  | some nt => decide (nt.sugar = SugarKind.deoxy)

/-- **One polymerase step.** If the chain is extendable, append the complement of the given
template base with the given sugar kind; otherwise (the chain ends with a dideoxynucleotide)
there is no result. -/
def extendFrag (frag : List Nucleotide) (templateBase : Base)
    (sugar : SugarKind) : Option (List Nucleotide) :=
  if Extendable frag then
    some (frag ++ [{ base := templateBase.complement, sugar := sugar }])
  else none

/-- **The primer's nucleotides.** The deoxy complements of the first primerLen template bases
(of the whole template when it is shorter). -/
def primerNts (template : List Base) (primerLen : Nat) : List Nucleotide :=
  (template.take primerLen).map
    (fun b => { base := b.complement, sugar := SugarKind.deoxy })

/-- **The copy terminated at template position j.** For primerLen ≤ j < template.length
(positions counted from 0): the primer followed by the complements of the template bases at
positions primerLen to j, all deoxy except the dideoxynucleotide at position j. For
j < primerLen it is the primer alone; for j ≥ template.length it is the primer followed by
the deoxy complements of all remaining template bases. -/
def terminatedCopy (template : List Base) (primerLen j : Nat) :
    List Nucleotide :=
  let prim := primerNts template primerLen
  let suffix := (template.drop primerLen).take (j + 1 - primerLen)
  let synth := suffix.mapIdx (fun i b =>
    { base := b.complement,
      sugar := if primerLen + i = j then SugarKind.dideoxy
        else SugarKind.deoxy })
  prim ++ synth

/-- **Idealized products of a chain-termination reaction.** The set of terminated copies, one
for each template position j with primerLen ≤ j < template.length. This idealizes the
small-proportion ddNTP mixture, which in practice yields many copies ending at different
points. -/
def chainTerminationProducts (template : List Base) (primerLen : Nat) :
    Finset (List Nucleotide) :=
  (Finset.range template.length \ Finset.range primerLen).image
    (terminatedCopy template primerLen)

/-- **Gel ladder: the reaction products by increasing length.** The reaction products listed
in increasing order of length (shortest first), modelling separation by gel electrophoresis. -/
noncomputable def gelLadder (template : List Base) (primerLen : Nat) :
    List (List Nucleotide) :=
  (chainTerminationProducts template primerLen).toList.mergeSort
    (fun a b => decide (a.length ≤ b.length))

/-- **Base read off a chain's last nucleotide.** The complement of the base of the chain's last
nucleotide (its terminal label), and A for the empty chain. -/
def terminalComplement (frag : List Nucleotide) : Base :=
  (frag.getLast?.map (fun nt => nt.base.complement)).getD Base.A

private theorem copy_length (template : List Base) (p j : Nat)
    (hp : p ≤ j) (hj : j < template.length) :
    (terminatedCopy template p j).length = j + 1 := by
  simp only [terminatedCopy, primerNts, List.length_append, List.length_map,
    List.length_mapIdx, List.length_take, List.length_drop]
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  omega

private theorem copy_eq (template : List Base) (p j : Nat)
    (hp : p ≤ j) (hj : j < template.length) :
    terminatedCopy template p j =
      (template.take j).map (fun b => ({ base := b.complement, sugar := SugarKind.deoxy } :
        Nucleotide)) ++ [{ base := template[j].complement, sugar := SugarKind.dideoxy }] := by
  apply List.ext_getElem
  · simp [copy_length template p j hp hj, List.length_take, Nat.min_eq_left (by omega :
      j ≤ template.length)]
  · intro i hi hi'
    have hplen : (primerNts template p).length = p := by
      simp [primerNts, List.length_take, Nat.min_eq_left (by omega : p ≤ template.length)]
    have hjlen : ((template.take j).map (fun b =>
        ({ base := b.complement, sugar := SugarKind.deoxy } : Nucleotide))).length = j := by
      simp [List.length_take, Nat.min_eq_left (by omega : j ≤ template.length)]
    have hiBound : i < j + 1 := by simpa [copy_length template p j hp hj] using hi
    by_cases hip : i < p
    · simp only [terminatedCopy]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      simp [primerNts]
    · simp only [terminatedCopy]
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_mapIdx, List.getElem_take, List.getElem_drop]
      have hidx : p + (i - p) = i := by omega
      simp only [hplen, hidx]
      by_cases hij : i < j
      · rw [List.getElem_append_left (by omega)]
        simp [List.getElem_map, List.getElem_take, Nat.ne_of_lt hij]
      · have hij : i = j := by omega
        subst i
        rw [List.getElem_append_right (by omega)]
        simp

private theorem copy_last (template : List Base) (p j : Nat)
    (hp : p ≤ j) (hj : j < template.length) :
    (terminatedCopy template p j).getLast? =
      some { base := template[j].complement, sugar := SugarKind.dideoxy } := by
  rw [copy_eq template p j hp hj]
  simp

private theorem copy_read (template : List Base) (p j : Nat)
    (hp : p ≤ j) (hj : j < template.length) :
    terminalComplement (terminatedCopy template p j) = template[j] := by
  simp [terminalComplement, copy_last template p j hp hj, Base.complement_complement]

private theorem extendable_deoxy (frag : List Nucleotide)
    (h : ∀ nt ∈ frag, nt.sugar = SugarKind.deoxy) : Extendable frag = true := by
  cases hl : frag.getLast? with
  | none => simp [Extendable, hl]
  | some nt => simp [Extendable, hl, h nt (List.mem_of_getLast? hl)]

private theorem ladder_eq (template : List Base) (p : Nat) (hp : p < template.length) :
    gelLadder template p = List.ofFn (fun i : Fin (template.length - p) =>
      terminatedCopy template p (p + i)) := by
  let copies := List.ofFn (fun i : Fin (template.length - p) =>
    terminatedCopy template p (p + i))
  have hlen (i : Fin (template.length - p)) :
      (terminatedCopy template p (p + i)).length = p + i + 1 :=
    copy_length template p (p + i) (by omega) (by omega)
  have hset : copies.toFinset = chainTerminationProducts template p := by
    ext frag
    simp only [copies, List.mem_toFinset, List.mem_ofFn, chainTerminationProducts,
      Finset.mem_image, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨p + i, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hjp⟩, rfl⟩
      refine ⟨⟨j - p, by omega⟩, ?_⟩
      congr 1
      change p + (j - p) = j
      omega
  have hnodup : copies.Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j hij
    have he := congrArg List.length hij
    rw [hlen, hlen] at he
    apply Fin.ext
    omega
  have hsorted : copies.Pairwise (fun a b => a.length ≤ b.length) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    rw [hlen, hlen]
    exact Nat.le_of_lt (by omega)
  have hperm := List.mergeSort_perm (chainTerminationProducts template p).toList
    (fun a b => decide (a.length ≤ b.length))
  have hgelset : (gelLadder template p).toFinset = chainTerminationProducts template p := by
    ext frag
    simpa only [gelLadder, List.mem_toFinset, Finset.mem_toList] using hperm.mem_iff (a := frag)
  have hgelnodup : (gelLadder template p).Nodup :=
    hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hgelSorted : (gelLadder template p).Pairwise (fun a b => a.length ≤ b.length) := by
    have hs := List.pairwise_mergeSort (le := fun a b : List Nucleotide =>
      decide (a.length ≤ b.length))
      (fun a b c hab hbc => by simpa using Nat.le_trans (by simpa using hab) (by simpa using hbc))
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (chainTerminationProducts template p).toList
    simpa only [gelLadder, decide_eq_true_eq] using hs
  apply List.Perm.eq_of_pairwise (le := fun a b => a.length ≤ b.length)
    _ hgelSorted hsorted
    (List.perm_of_nodup_nodup_toFinset_eq hgelnodup hnodup (hgelset.trans hset.symm))
  intro a b ha hb hab hba
  have ha' : a ∈ chainTerminationProducts template p := by
    rw [← hgelset]
    exact List.mem_toFinset.mpr ha
  have hb' : b ∈ chainTerminationProducts template p := by
    rw [← hset]
    exact List.mem_toFinset.mpr hb
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb'
  simp only [Finset.mem_sdiff, Finset.mem_range] at hj hk
  rw [copy_length template p j (by omega) hj.1,
    copy_length template p k (by omega) hk.1] at hab hba
  have he : j = k := by omega
  rw [he]

/-- **Fragment lengths in chain-termination (dideoxy/Sanger) sequencing.** Fix a finite
single-stranded `template` (in synthesis order) and a primer covering its first `primerLen`
bases, with at least one base left to sequence (`primerLen < template.length`). The
idealized complete reaction yields one terminated copy per template position beyond the
primer: `products.card = template.length - primerLen`, each product ends at some position
`j` with length `j + 1` and a dideoxy terminator, extension of every product is impossible
while every product prefix was extendable, the gel ladder holds exactly these products with
the `i`-th band of length `primerLen + i + 1` ending in the ddNTP complementary to
`template[primerLen + i]`, and complementing the terminal labels along the ladder recovers
`template.drop primerLen`.

The finite `List` template supplies finiteness; `primerLen < template.length` supplies
nonemptiness of the sequenced region. The complete ladder (one band per position) idealizes
the small-proportion ddNTP mixture. Gel order is by size: the ladder sorts the unordered
products by length.

Sources: F. Sanger, S. Nicklen and A. R. Coulson, _DNA sequencing with chain-terminating
inhibitors_, Proc. Natl. Acad. Sci. USA 74(12) (1977) 5463–5467,
https://doi.org/10.1073/pnas.74.12.5463; OpenStax, _Biology 2e_ (2018), Section 17.3
"Whole-Genome Sequencing", https://openstax.org/books/biology-2e/pages/17-3-whole-genome-sequencing;
E. E. Abali et al., _Lippincott Illustrated Reviews: Biochemistry_, 9th ed., Wolters Kluwer,
2025, Chapter 34, Section III.C, "Sequencing cloned DNA fragments". -/
public theorem fragment_lengths_determine_template
    (template : List Base) (primerLen : Nat)
    (hPrimer : primerLen < template.length) :
    let products := chainTerminationProducts template primerLen
    let ladder := gelLadder template primerLen
    products.card = template.length - primerLen ∧
    (∀ frag ∈ products, ∃ j, ∃ (_ : primerLen ≤ j), ∃ (hjhi : j < template.length),
      frag = terminatedCopy template primerLen j ∧ frag.length = j + 1 ∧
      frag.getLast? =
        some { base := (template[j]'hjhi).complement, sugar := SugarKind.dideoxy }) ∧
    (∀ frag ∈ products, Extendable frag = false ∧
      (∀ (b : Base) (s : SugarKind), extendFrag frag b s = none)) ∧
    (∀ frag ∈ products, (∀ nt ∈ frag.dropLast, nt.sugar = SugarKind.deoxy) ∧
      Extendable frag.dropLast = true) ∧
    ladder.toFinset = products ∧
    ladder.length = template.length - primerLen ∧
    (∀ i (h : i < ladder.length),
      (ladder[i]'h).length = primerLen + i + 1) ∧
    (∀ i (h : i < ladder.length),
      template[primerLen + i]? = some (terminalComplement (ladder[i]'h))) ∧
    ladder.map terminalComplement = template.drop primerLen
    := by
  dsimp only
  have hmem (frag : List Nucleotide) : frag ∈ chainTerminationProducts template primerLen ↔
      ∃ j, primerLen ≤ j ∧ j < template.length ∧
        frag = terminatedCopy template primerLen j := by
    simp only [chainTerminationProducts, Finset.mem_image, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨hj, hp⟩, hfrag⟩
      exact ⟨j, by omega, hj, hfrag.symm⟩
    · rintro ⟨j, hp, hj, hfrag⟩
      exact ⟨j, ⟨hj, by omega⟩, hfrag.symm⟩
  have hcard : (chainTerminationProducts template primerLen).card =
      template.length - primerLen := by
    unfold chainTerminationProducts
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.range_mono (Nat.le_of_lt hPrimer))]
      simp
    · intro j hj k hk he
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range] at hj hk
      have hl := congrArg List.length he
      rw [copy_length template primerLen j (by omega) hj.1,
        copy_length template primerLen k (by omega) hk.1] at hl
      omega
  have hlength : (gelLadder template primerLen).length = template.length - primerLen := by
    simp [ladder_eq template primerLen hPrimer]
  have hband (i : Nat) (hi : i < (gelLadder template primerLen).length) :
      (gelLadder template primerLen)[i] =
        terminatedCopy template primerLen (primerLen + i) := by
    simp [ladder_eq template primerLen hPrimer]
  have hread (i : Nat) (hi : i < (gelLadder template primerLen).length) :
      terminalComplement ((gelLadder template primerLen)[i]) =
        template[primerLen + i]'(by rw [hlength] at hi; omega) := by
    rw [hband i hi]
    exact copy_read template primerLen (primerLen + i) (by omega) (by rw [hlength] at hi; omega)
  refine ⟨hcard, ?_, ?_, ?_, ?_, hlength, ?_, ?_, ?_⟩
  · intro frag hf
    obtain ⟨j, hp, hj, rfl⟩ := (hmem frag).mp hf
    exact ⟨j, hp, hj, rfl, copy_length template primerLen j hp hj,
      copy_last template primerLen j hp hj⟩
  · intro frag hf
    obtain ⟨j, hp, hj, rfl⟩ := (hmem frag).mp hf
    have hn : Extendable (terminatedCopy template primerLen j) = false := by
      simp [Extendable, copy_last template primerLen j hp hj]
    exact ⟨hn, fun b s => by simp [extendFrag, hn]⟩
  · intro frag hf
    obtain ⟨j, hp, hj, rfl⟩ := (hmem frag).mp hf
    rw [copy_eq template primerLen j hp hj, List.dropLast_concat]
    have hd : ∀ nt ∈ (template.take j).map (fun b =>
        ({ base := b.complement, sugar := SugarKind.deoxy } : Nucleotide)),
        nt.sugar = SugarKind.deoxy := by
      intro nt hnt
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hnt
      rfl
    exact ⟨hd, extendable_deoxy _ hd⟩
  · have hp := List.mergeSort_perm (chainTerminationProducts template primerLen).toList
      (fun a b => decide (a.length ≤ b.length))
    ext frag
    simpa only [gelLadder, List.mem_toFinset, Finset.mem_toList] using hp.mem_iff (a := frag)
  · intro i hi
    rw [hband i hi]
    exact copy_length template primerLen (primerLen + i) (by omega) (by rw [hlength] at hi; omega)
  · intro i hi
    rw [List.getElem?_eq_getElem (by rw [hlength] at hi; omega), hread i hi]
  · apply List.ext_getElem
    · simp [hlength]
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_drop]
      exact hread i (by simpa using hi)

end WantedExt.Biology.ChainTerminationFragmentLengthsWanted
