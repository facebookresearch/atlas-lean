/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Indexing.SuffixArraySearch
public import MathlibExt.Order.Monotone.AdjacentSeparation
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# PBWT prefix and divergence arrays

A panel is a chronological list of binary columns on `Fin M`. The array at boundary `k` is
obtained by passing the first `k` columns; a match ending at that boundary includes site `k-1`,
not site `k`. Row numbers and haplotype labels are both zero-based. The permutation sends a row
to a label; its inverse finds the row of a label.

The conditioning set is the union of the two focal haplotypes' longest-match donors over the
stored boundaries of a window. The reference selection orders by exact match start, breaking
ties by row proximity and finally by label. This is a specification, not a running-time claim.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.PBWT

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Bioinformatics.Indexing.SuffixArraySearch (take_le_take)

variable {M : ℕ}

private abbrev rowsRev (cols : List (Fin M → Bool)) : List (Fin M) :=
  cols.foldr (fun c old => old.filter (fun a => !c a) ++ old.filter c) (List.finRange M)

private theorem rowsRev_perm (cs : List (Fin M → Bool)) : (rowsRev cs).Perm (List.finRange M) := by
  induction cs with
  | nil => exact .refl _
  | cons c cs ih =>
    apply List.Perm.trans _ ih
    simpa [rowsRev] using List.filter_append_perm (fun a => !c a) (rowsRev cs)

private theorem rowsRev_sorted (cs : List (Fin M → Bool)) :
    (rowsRev cs).Pairwise (fun a b => cs.map (· a) ≤ cs.map (· b)) := by
  induction cs with
  | nil => exact List.pairwise_of_forall fun _ _ => le_rfl
  | cons c cs ih =>
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_filter.mpr ?_, List.pairwise_filter.mpr ?_, ?_⟩
    · refine ih.imp fun {a b} hab ha hb => ?_
      have hx : c a = false := by simpa using ha
      have hy : c b = false := by simpa using hb
      simpa only [List.map_cons, hx, hy] using List.cons_le_cons false hab
    · refine ih.imp fun {a b} hab ha hb => ?_
      simpa only [List.map_cons, ha, hb] using List.cons_le_cons true hab
    · intro a ha b hb
      have hx : c a = false := by simpa using (List.mem_filter.mp ha).2
      have hy : c b = true := (List.mem_filter.mp hb).2
      simp only [List.map_cons, hx, hy]
      exact le_of_lt (List.Lex.rel (show false < true by decide))

/-- For a chronological list of binary sites on `M` haplotypes, the PBWT row list starts in
label order and, on each new site, stably puts the zero rows before the one rows.

Sources: R. Durbin, §2.1, Algorithm 1, https://doi.org/10.1093/bioinformatics/btu014. -/
def prefixRows (sites : List (Fin M → Bool)) : List (Fin M) :=
  sites.reverse.foldr (fun c old => old.filter (fun a => !c a) ++ old.filter c) (List.finRange M)

/-- Appending one binary site `c` to any panel prefix gives the old rows carrying zero at `c`,
in old order, followed by those carrying one at `c`, also in old order.

Sources: R. Durbin, §2.1, Algorithm 1, https://doi.org/10.1093/bioinformatics/btu014. -/
theorem prefixRows_append_site (sites : List (Fin M → Bool)) (c : Fin M → Bool) :
    prefixRows (sites ++ [c]) =
      (prefixRows sites).filter (fun a => !c a) ++ (prefixRows sites).filter c := by
  simp [prefixRows]

/-- For every binary panel prefix, the list of PBWT row labels is a permutation of all `M` labels.

Sources: R. Durbin, §2.1, Algorithm 1, https://doi.org/10.1093/bioinformatics/btu014. -/
theorem prefixRows_perm (sites : List (Fin M → Bool)) :
    (prefixRows sites).Perm (List.finRange M) := rowsRev_perm _

/-- For a chronological binary panel prefix, the prefix array is the bijection from the `M` row
ranks to their haplotype labels in stable reversed-prefix order. Its inverse sends labels to rows.

Sources: R. Durbin, §2.1, Algorithm 1, https://doi.org/10.1093/bioinformatics/btu014;
O. Delaneau et al., Methods, “Haplotype selection”, https://doi.org/10.1038/s41467-019-13225-y. -/
def prefixArray (sites : List (Fin M → Bool)) : Equiv.Perm (Fin M) :=
  let hp := prefixRows_perm sites
  let len : (prefixRows sites).length = M := hp.length_eq.trans List.length_finRange
  (finCongr len.symm).trans (List.Nodup.getEquivOfForallMemList (prefixRows sites)
    (hp.nodup_iff.mpr (List.nodup_finRange M)) (fun a => hp.mem_iff.mpr (List.mem_finRange a)))

/-- The binary prefix of haplotype `a` in reverse chronological order, most recent site first.
For the empty panel prefix this word is empty.

Sources: R. Durbin, §2.1, https://doi.org/10.1093/bioinformatics/btu014. -/
def reversePrefix (sites : List (Fin M → Bool)) (a : Fin M) : List Bool := (sites.map (· a)).reverse

/-- For any chronological binary panel prefix, reading haplotypes by PBWT rank gives
nondecreasing reversed prefixes in lexicographic order, including when two prefixes are equal.

Sources: R. Durbin, §2.1, Algorithm 1, https://doi.org/10.1093/bioinformatics/btu014. -/
theorem monotone_reversePrefix (sites : List (Fin M → Bool)) :
    Monotone (fun r => reversePrefix sites (prefixArray sites r)) := by
  intro i j h
  rcases h.lt_or_eq with hlt | rfl
  · have len : (prefixRows sites).length = M :=
      (prefixRows_perm sites).length_eq.trans List.length_finRange
    have hi : i.val < (prefixRows sites).length := by simpa only [len] using i.isLt
    have hj : j.val < (prefixRows sites).length := by simpa only [len] using j.isLt
    have hirow : prefixArray sites i = (prefixRows sites)[i.val]'hi := rfl
    have hjrow : prefixArray sites j = (prefixRows sites)[j.val]'hj := rfl
    change reversePrefix sites (prefixArray sites i) ≤ reversePrefix sites (prefixArray sites j)
    rw [hirow, hjrow]
    have hsorted := List.pairwise_iff_getElem.mp (rowsRev_sorted sites.reverse)
    have hrows := hsorted i.val j.val hi hj hlt
    simp only [List.map_reverse] at hrows
    exact hrows
  · exact le_rfl

/-- For two labels and `k` chronological binary sites, their match start is `k` minus the
longest common prefix length of their reversed words. Zero denotes agreement on all `k` sites;
`k` denotes an empty match when the last alleles differ.

Sources: R. Durbin, §2.1, Algorithm 2, https://doi.org/10.1093/bioinformatics/btu014. -/
def matchStart (sites : List (Fin M → Bool)) (a b : Fin M) : ℕ :=
  sites.length - lcp (reversePrefix sites a) (reversePrefix sites b)

private theorem matchStart_le_iff_take (sites : List (Fin M → Bool)) (a b : Fin M) (t : ℕ) :
    matchStart sites a b ≤ t ↔ (reversePrefix sites a).take (sites.length - t) =
      (reversePrefix sites b).take (sites.length - t) := by
  have bound : sites.length - t ≤
      min (reversePrefix sites a).length (reversePrefix sites b).length := by
    simp [reversePrefix]
  change sites.length - lcp _ _ ≤ t ↔ _
  rw [show (sites.length - lcp (reversePrefix sites a) (reversePrefix sites b) ≤ t) ↔
      sites.length - t ≤ lcp (reversePrefix sites a) (reversePrefix sites b) by omega, le_lcp_iff]
  exact and_iff_right bound

/-- For any two haplotypes and any cut `t` at or before the end of a chronological binary panel
prefix, their match starts at or before `t` exactly when their allele lists from `t` to the end
are identical. Thus the computed start is the least cut with suffix agreement.

Sources: R. Durbin, §2.1, Algorithm 2, https://doi.org/10.1093/bioinformatics/btu014. -/
theorem matchStart_le_iff (sites : List (Fin M → Bool)) (a b : Fin M) {t : ℕ}
    (ht : t ≤ sites.length) : matchStart sites a b ≤ t ↔
      (sites.drop t).map (· a) = (sites.drop t).map (· b) := by
  rw [matchStart_le_iff_take]
  simp [reversePrefix, List.take_reverse, Nat.sub_sub_self ht]

private def prev (r : Fin M) : Fin M := ⟨r.val - 1, by omega⟩

/-- At positive rank `r` of a binary panel prefix, divergence is the match start of ranks
`r-1` and `r`. The unused first slot is set to the number of sites, the empty-match convention.

Sources: R. Durbin, §2.1, Algorithm 2, https://doi.org/10.1093/bioinformatics/btu014. -/
def divergence (sites : List (Fin M → Bool)) (r : Fin M) : ℕ :=
  if r.val = 0 then sites.length else
    matchStart sites (prefixArray sites ⟨r.val - 1, by omega⟩) (prefixArray sites r)

/-- For any positive PBWT rank `r`, its divergence is the least site boundary at which the suffixes
of rows `r-1` and `r` agree through the end of the prefix. The last boundary always qualifies.

Sources: R. Durbin, §2.1, Algorithm 2, https://doi.org/10.1093/bioinformatics/btu014. -/
theorem divergence_isLeast (sites : List (Fin M → Bool)) (r : Fin M) (hr : 0 < r.val) :
    IsLeast {t : ℕ | t ≤ sites.length ∧
      (sites.drop t).map (· (prefixArray sites (⟨r.val - 1, by omega⟩))) =
      (sites.drop t).map (· (prefixArray sites r))} (divergence sites r) := by
  simp only [divergence, Nat.ne_of_gt hr, ite_false]
  have hb : matchStart sites (prefixArray sites (prev r)) (prefixArray sites r) ≤ sites.length :=
    Nat.sub_le _ _
  exact ⟨⟨hb, (matchStart_le_iff _ _ _ hb).mp le_rfl⟩,
    fun _ h => (matchStart_le_iff _ _ _ h.1).mpr h.2⟩

/-- For two PBWT ranks `i ≤ j` of a chronological binary panel prefix, the common suffix of the
two rows starts at the maximum divergence at ranks `i < r ≤ j`. The empty maximum is zero
when the two ranks coincide. The first (sentinel) slot never contributes.

Sources: R. Durbin, §2.1, interval formula before Algorithm 2,
https://doi.org/10.1093/bioinformatics/btu014. -/
theorem matchStart_eq_intervalMax (sites : List (Fin M → Bool)) {i j : Fin M} (hij : i ≤ j) :
    matchStart sites (prefixArray sites i) (prefixArray sites j) =
      (Finset.Ioc i j).sup (divergence sites) := by
  let cut (t : ℕ) (r : Fin M) := (reversePrefix sites (prefixArray sites r)).take (sites.length - t)
  have h := Fin.separation_eq_sup_adjacent cut (fun a b => matchStart sites (prefixArray sites a)
    (prefixArray sites b)) (fun _ _ _ hab => take_le_take (monotone_reversePrefix sites hab) _)
    (fun a b t => matchStart_le_iff_take sites _ _ t) hij
  refine h.trans (Finset.sup_congr rfl fun r hr => ?_)
  have hpos : 0 < r.val := by have := (Finset.mem_Ioc.mp hr).1; omega
  simp [divergence, Nat.ne_of_gt hpos]

/-- In a binary panel prefix, for any ranks `i ≤ a ≤ b ≤ j`, the rows at the inner ranks
start matching no later than the outer rows. In particular, moving toward a focal row on
either side cannot shorten the match: a strongest match on that side occurs at its neighbor.

Sources: R. Durbin, §2.1, interval-maximum identity, https://doi.org/10.1093/bioinformatics/btu014;
the nested-interval inequality is derived here. -/
theorem matchStart_le_of_nested (sites : List (Fin M → Bool)) {i a b j : Fin M}
    (hia : i ≤ a) (hab : a ≤ b) (hbj : b ≤ j) :
    matchStart sites (prefixArray sites a) (prefixArray sites b) ≤
      matchStart sites (prefixArray sites i) (prefixArray sites j) := by
  rw [matchStart_eq_intervalMax sites hab,
    matchStart_eq_intervalMax sites (hia.trans (hab.trans hbj))]
  exact Finset.sup_mono (Finset.Ioc_subset_Ioc hia hbj)

/-- On appending one binary column, rows with different new alleles have empty common suffix;
rows with the same allele keep their old start. In old PBWT rank order `i ≤ j` this retained
start is the maximum divergence on `(i,j]`, in particular for consecutive rows of one allele.

Sources: R. Durbin, §2.1, Algorithms 1–2, https://doi.org/10.1093/bioinformatics/btu014. -/
theorem matchStart_append_site (sites : List (Fin M → Bool)) (c : Fin M → Bool) {i j : Fin M}
    (hij : i ≤ j) : matchStart (sites ++ [c]) (prefixArray sites i) (prefixArray sites j) =
      if c (prefixArray sites i) = c (prefixArray sites j) then
        (Finset.Ioc i j).sup (divergence sites)
      else sites.length + 1 := by
  rw [← matchStart_eq_intervalMax sites hij]
  by_cases h : c (prefixArray sites i) = c (prefixArray sites j) <;>
    simp [matchStart, reversePrefix, lcp, h]

private abbrev eligible (focus mate : Fin M) := (Finset.univ.erase focus).erase mate

/-- For a binary panel prefix and two labels, the ascending selection key consists of their match
start followed by the absolute difference of their inverse PBWT ranks.

Sources: O. Delaneau et al., Methods, “Haplotype selection”,
https://doi.org/10.1038/s41467-019-13225-y; the secondary rank-distance key is fixed here. -/
def donorKey (sites : List (Fin M → Bool)) (focus donor : Fin M) : ℕ × ℕ :=
  let rank := (prefixArray sites).symm
  (matchStart sites focus donor,
    (rank focus).val - (rank donor).val + ((rank donor).val - (rank focus).val))

/-- For a binary panel prefix, list all labels except the focal haplotype and its mate, sorted by
match start with the focal label, then rank distance, then increasing original label.

Sources: O. Delaneau et al., Methods, “Haplotype selection”,
https://doi.org/10.1038/s41467-019-13225-y; the deterministic tie convention is fixed here. -/
def donorOrder (sites : List (Fin M → Bool)) (focus mate : Fin M) : List (Fin M) :=
  (((List.finRange M).erase focus).erase mate).mergeSort fun a b =>
    let x := donorKey sites focus a
    let y := donorKey sites focus b
    decide (x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2)

/-- For a binary panel prefix, focal label and mate, take up to `P` other labels with smallest
match starts with the focal haplotype. Ties go to the nearer PBWT rank, then the smaller label.
The focal label and mate are excluded before taking donors, even if their alleles coincide.

Sources: O. Delaneau et al., Methods, “Haplotype sampling” and “Haplotype selection”,
https://doi.org/10.1038/s41467-019-13225-y. The deterministic tie convention is fixed here. -/
def longMatchDonors (sites : List (Fin M → Bool)) (focus mate : Fin M) (P : ℕ) : Finset (Fin M) :=
  ((donorOrder sites focus mate).take P).toFinset

private theorem donorOrder_mem (sites : List (Fin M → Bool)) (focus mate a : Fin M) :
    a ∈ donorOrder sites focus mate ↔ a ≠ mate ∧ a ≠ focus := by
  simp [donorOrder, ((List.nodup_finRange M).erase focus).mem_erase_iff,
    (List.nodup_finRange M).mem_erase_iff, List.mem_finRange]

/-- For distinct focal and mate labels in a binary panel of `M` haplotypes, selecting up to `P`
longest-match donors returns exactly `min P (M-2)` labels, including when `P` is zero.

Sources: O. Delaneau et al., Methods, “Haplotype selection”,
https://doi.org/10.1038/s41467-019-13225-y; the cardinality including saturation is derived here. -/
theorem card_longMatchDonors (sites : List (Fin M → Bool)) {focus mate : Fin M} (hm : focus ≠ mate)
    (P : ℕ) : (longMatchDonors sites focus mate P).card = min P (M - 2) := by
  have hn : (donorOrder sites focus mate).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (((List.nodup_finRange M).erase focus).erase mate)
  have he : mate ∈ (List.finRange M).erase focus :=
    (List.nodup_finRange M).mem_erase_iff.mpr ⟨hm.symm, List.mem_finRange _⟩
  rw [longMatchDonors, List.toFinset_card_of_nodup (hn.sublist (List.take_sublist _ _)),
    List.length_take]
  simp [donorOrder, List.length_erase_of_mem he, List.length_erase_of_mem (List.mem_finRange focus),
    Nat.sub_sub]

private theorem donorKey_le_of_selected (sites : List (Fin M → Bool)) {focus mate a b : Fin M}
    {P : ℕ} (ha : a ∈ longMatchDonors sites focus mate P)
    (hb : b ∉ longMatchDonors sites focus mate P) (hbf : b ≠ focus) (hbm : b ≠ mate) :
    toLex (donorKey sites focus a) ≤ toLex (donorKey sites focus b) := by
  let xs := donorOrder sites focus mate
  have ha' : a ∈ xs.take P := List.mem_toFinset.mp ha
  have hb' : b ∉ xs.take P := fun h => hb (List.mem_toFinset.mpr h)
  have hax : a ∈ xs := List.mem_of_mem_take ha'
  have hbx : b ∈ xs := (donorOrder_mem ..).mpr ⟨hbm, hbf⟩
  have h₁ := (List.mem_take_iff_idxOf_lt hax).mp ha'
  have h₂ := mt (List.mem_take_iff_idxOf_lt hbx).mpr hb'
  let key (x : Fin M) := donorKey sites focus x
  let cmp (x y : Fin M) := decide ((key x).1 < (key y).1 ∨
    (key x).1 = (key y).1 ∧ (key x).2 ≤ (key y).2)
  have cmp_spec (x y) : cmp x y = true ↔ toLex (key x) ≤ toLex (key y) := by
    simp only [cmp, decide_eq_true_eq, Prod.Lex.toLex_le_toLex]
  have sorted : xs.Pairwise (fun x y => toLex (key x) ≤ toLex (key y)) := by
    apply List.Pairwise.imp (fun h => (cmp_spec _ _).mp h)
      (List.pairwise_mergeSort (le := cmp) _ _ _)
    · intro x y z hxy hyz
      exact (cmp_spec _ _).mpr (((cmp_spec _ _).mp hxy).trans ((cmp_spec _ _).mp hyz))
    · intro x y
      simpa only [Bool.or_eq_true, cmp_spec] using le_total (toLex (key x)) (toLex (key y))
  have h := List.pairwise_iff_getElem.mp sorted _ _ (List.idxOf_lt_length_of_mem hax)
    (List.idxOf_lt_length_of_mem hbx) (by omega)
  rw [List.getElem_idxOf, List.getElem_idxOf] at h
  exact h

/-- For a binary panel prefix, any selected donor has a match at least as long as any unselected
eligible donor: if `a` belongs to the focal haplotype's `P` donors and `b` does not, and `b`
is neither the focal label nor its mate, then the match with `a` starts no later than with `b`.

Sources: O. Delaneau et al., Methods, “Haplotype selection”,
https://doi.org/10.1038/s41467-019-13225-y; the tie-inclusive inequality is derived here. -/
theorem matchStart_le_of_mem_donors (sites : List (Fin M → Bool)) {focus mate a b : Fin M} {P : ℕ}
    (ha : a ∈ longMatchDonors sites focus mate P) (hb : b ∉ longMatchDonors sites focus mate P)
    (hbf : b ≠ focus) (hbm : b ≠ mate) : matchStart sites focus a ≤ matchStart sites focus b := by
  have h := donorKey_le_of_selected sites ha hb hbf hbm
  exact Prod.Lex.monotone_fst _ _ h

/-- Among eligible haplotypes, the `P` longest-match donors on either side of the focal PBWT
rank form an interval next to that rank: if `b` is selected, then every non-mate `a` strictly
between `b` and the focal rank is selected too. Rank proximity breaks equal-length ties.

Sources: O. Delaneau et al., Methods, “Haplotype selection”,
https://doi.org/10.1038/s41467-019-13225-y; derived here for the stated tie convention using
R. Durbin, §2.1, https://doi.org/10.1093/bioinformatics/btu014. -/
theorem mem_donors_of_between (sites : List (Fin M → Bool)) {focus mate a b : Fin M} {P : ℕ}
    (hb : b ∈ longMatchDonors sites focus mate P) (ham : a ≠ mate)
    (between : let r := (prefixArray sites).symm
               (r focus < r a ∧ r a < r b) ∨ (r b < r a ∧ r a < r focus)) :
    a ∈ longMatchDonors sites focus mate P := by
  let r := (prefixArray sites).symm
  change (r focus < r a ∧ r a < r b) ∨ (r b < r a ∧ r a < r focus) at between
  have haf : a ≠ focus := by rintro rfl; rcases between with h | h <;> omega
  have hc : matchStart sites focus a ≤ matchStart sites focus b := by
    rcases between with ⟨hf, ha⟩ | ⟨hb', ha⟩
    · simpa [r] using matchStart_le_of_nested sites (le_refl (r focus)) hf.le ha.le
    · have h := matchStart_le_of_nested sites hb'.le ha.le (le_refl (r focus))
      simpa only [r, Equiv.apply_symm_apply, matchStart, lcp_comm (reversePrefix sites focus)]
        using h
  have hd : (r focus).val - (r a).val + ((r a).val - (r focus).val) <
      (r focus).val - (r b).val + ((r b).val - (r focus).val) := by
    rcases between with h | h <;> omega
  have hl : toLex (donorKey sites focus a) < toLex (donorKey sites focus b) := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    exact hc.lt_or_eq.elim Or.inl (fun h => Or.inr ⟨h, hd⟩)
  by_contra hno
  exact (not_lt_of_ge (donorKey_le_of_selected sites hb hno haf ham)) hl

/-- Given a chronological binary panel and a finite set of stored boundaries from `0` through
its length, form the union of the up-to-`P` longest-match donor labels for each member of the
focal pair at each boundary. Taking a union counts every donor just once across the window.

Sources: O. Delaneau et al., Methods, “Haplotype selection”,
https://doi.org/10.1038/s41467-019-13225-y. -/
def conditioningSet (panel : List (Fin M → Bool)) (stored : Finset (Fin (panel.length + 1)))
    (h₁ h₂ : Fin M) (P : ℕ) : Finset (Fin M) :=
  stored.biUnion fun k =>
    longMatchDonors (panel.take k.val) h₁ h₂ P ∪ longMatchDonors (panel.take k.val) h₂ h₁ P

/-- A label belongs to the deduplicated conditioning set for a binary panel, selected boundaries,
focal pair and donor count `P` exactly when it is a longest-match donor for at least one of the
two focal labels at some stored boundary.

Sources: O. Delaneau et al., Methods, “Haplotype selection”,
https://doi.org/10.1038/s41467-019-13225-y. -/
theorem mem_conditioningSet (panel : List (Fin M → Bool)) (stored : Finset (Fin (panel.length + 1)))
    (h₁ h₂ a : Fin M) (P : ℕ) : a ∈ conditioningSet panel stored h₁ h₂ P ↔ ∃ k ∈ stored,
      a ∈ longMatchDonors (panel.take k.val) h₁ h₂ P ∨
        a ∈ longMatchDonors (panel.take k.val) h₂ h₁ P := by
  simp [conditioningSet]

/-- For distinct focal labels in a binary panel of `M` haplotypes and any finite set of stored
boundaries, the number of distinct conditioning labels is at most both `M-2` and twice the
number of stored boundaries times the per-haplotype donor count `P`.

Sources: O. Delaneau et al., Methods, “Haplotype selection”,
https://doi.org/10.1038/s41467-019-13225-y; the two finite-set bounds are derived here. -/
theorem card_conditioningSet_le (panel : List (Fin M → Bool))
    (stored : Finset (Fin (panel.length + 1)))
    {h₁ h₂ : Fin M} (hne : h₁ ≠ h₂) (P : ℕ) :
    (conditioningSet panel stored h₁ h₂ P).card ≤ min (M - 2) (stored.card * (2 * P)) := by
  have elig {sites : List (Fin M → Bool)} {x y a : Fin M} (h : a ∈ longMatchDonors sites x y P) :
      a ≠ y ∧ a ≠ x := (donorOrder_mem _ _ _ _).mp (List.mem_of_mem_take (List.mem_toFinset.mp h))
  apply le_min
  · have hs : conditioningSet panel stored h₁ h₂ P ⊆ eligible h₁ h₂ := by
      intro a ha
      obtain ⟨k, _, ha | ha⟩ := (mem_conditioningSet ..).mp ha
      · simpa [eligible] using elig ha
      · simpa [eligible, and_comm] using elig ha
    have hm : h₂ ∈ (Finset.univ : Finset (Fin M)).erase h₁ := by simp [hne.symm]
    simpa [eligible, Finset.card_erase_of_mem hm, Nat.sub_sub] using Finset.card_le_card hs
  · apply Finset.card_biUnion_le_card_mul
    intro k _
    refine (Finset.card_union_le _ _).trans ?_
    rw [card_longMatchDonors _ hne, card_longMatchDonors _ hne.symm, Nat.two_mul]
    exact Nat.add_le_add (min_le_left ..) (min_le_left ..)

end Domains.Biology.StatisticalGenetics.PBWT
