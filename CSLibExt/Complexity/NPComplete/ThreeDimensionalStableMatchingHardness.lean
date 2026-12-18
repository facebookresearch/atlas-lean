/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeDimensionalStableMatchingDefs

import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.Complexity
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.PairwiseIdxOf
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to THREE-DIMENSIONAL STABLE MATCHING

This module proves `satDec_polyManyOneRed_threeDimensionalStableMatching`: a polynomial-time
many-one reduction from `Cslib.CookLevin.satDec` to `threeDimensionalStableMatchingDec`.

The reduction composes `Cslib.Complexity.Karp.reduceCol` (SAT to 3-COLOR) with a polynomial-time
translation from loopless graphs `(n, es)` to 3GSM instances of size `N = 13 * n + 3 * es.length`.
Each vertex `u < n` receives 13 agents per gender at offsets `13 * u + r` (`0 ≤ r < 13`): three
color agents (offsets `0, 1, 2` for colors `0, 1, 2`), four filler agents per gender (offsets
`3..6`, forming six opposite-order filler pairs: two man-dog pairs at `(3, 3)` and `(4, 4)`, two
woman-dog pairs at `(3, 5)` and `(4, 6)`, and two woman-man pairs at `(5, 5)` and `(6, 6)`) so
that two unchosen colors can match safely without creating blocking triples, and six lock agents
per gender (offsets `7..12`, two per color) implementing a two-agent unstable trap adapted from
R. Ostrovsky and W. Rosenbaum, *It's not easy being three: the approximability of
three-dimensional stable matching problems*, arXiv:1412.1130 (2014), Appendix B (and the
opposite-order filler pattern of Section 3.2). Each lock forces its color woman `13 * u + k` into
one of her two safe filler pairs or her selected family `(13 * u + k, 13 * u + k)`; by pigeonhole
on the three colors, every stable marriage selects at least one color family
`(13 * u + c, 13 * u + c, 13 * u + c)` per vertex.

Each edge `es[i] = (u, v)` receives three edge triples at offsets `13 * n + 3 * i + k` (one per
color `k`). Edge woman `13 * n + 3 * i + k` ranks `(13 * v + k, 13 * u + k)` first and
`(13 * n + 3 * i + k, 13 * n + 3 * i + k)` second. Completing every preference list with
`List.product (List.range N).reverse (List.range N)` places all edge women (`≥ 13 * n`) before
all vertex women (`< 13 * n`), so whenever `u` and `v` select the same color `k`, the triple
`(13 * n + 3 * i + k, 13 * v + k, 13 * u + k)` blocks; conversely, any proper 3-coloring yields
a stable marriage.

For the original NP-completeness of THREE-DIMENSIONAL STABLE MATCHING:
C. Ng and D. S. Hirschberg, *Three-dimensional stable matching problems*, SIAM Journal on
Discrete Mathematics 4 (1991), 245-252, doi:10.1137/0404023 (not read; unverified).

The polynomial-time construction reuses public primitives from
`CSLibExt.Complexity.KeyTheorems.PHCollapse`,
`CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc`,
`CSLibExt.Computability.Complexity.DenseToBinary`,
`CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan`,
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`, and
`MathlibExt.Data.List.PairwiseIdxOf`. The private helper `polyIterBits` wraps
`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate` using `FrameLoop.length_bitEncode_bits`
(following the iteration pattern in
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`), and `length_incBits_le`
records the elementary length bound for `ClosestBinarySucc.incBits` (matching the private
`incBits_length` in `CSLibExt.Complexity.NPComplete.EnsembleComputation.Membership`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalStableMatching

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)
open Cslib.Complexity.ClosestBinarySucc (incBits incBits_encodeNat)

/-! ### Base pair ordering and ranking completion -/

private def basePairs (N : ℕ) : List (ℕ × ℕ) :=
  List.product (List.range N).reverse (List.range N)

private def completeRanking (N : ℕ) (pref : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  pref ++ (basePairs N).filter (fun p => !pref.contains p)

private theorem mem_basePairs_iff {N : ℕ} {p : ℕ × ℕ} :
    p ∈ basePairs N ↔ p.1 < N ∧ p.2 < N := by
  rcases p with ⟨a, b⟩
  simp [basePairs, List.product]

private theorem basePairs_perm (N : ℕ) :
    (basePairs N).Perm (List.product (List.range N) (List.range N)) :=
  (List.reverse_perm (List.range N)).product_right (List.range N)

private theorem basePairs_nodup (N : ℕ) : (basePairs N).Nodup :=
  (List.nodup_reverse.mpr List.nodup_range).product List.nodup_range

private theorem isRanking_completeRanking {N : ℕ} {pref : List (ℕ × ℕ)}
    (hnd : pref.Nodup) (hb : ∀ p ∈ pref, p.1 < N ∧ p.2 < N) :
    IsRanking N (completeRanking N pref) := by
  have hdisj : ∀ a ∈ pref, ∀ b ∈ (basePairs N).filter (fun p => !pref.contains p), a ≠ b := by
    intro a ha b hf heq
    subst heq
    simp only [List.mem_filter, Bool.not_eq_true'] at hf
    have hmem : pref.contains a = true := List.contains_iff_mem.mpr ha
    rw [hf.2] at hmem
    cases hmem
  have hndC : (completeRanking N pref).Nodup :=
    List.nodup_append.mpr ⟨hnd, (basePairs_nodup N).filter _, hdisj⟩
  have hperm : (completeRanking N pref).Perm (basePairs N) := by
    rw [List.perm_ext_iff_of_nodup hndC (basePairs_nodup N)]
    intro p
    simp only [completeRanking, List.mem_append, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro (hp | ⟨hp, _⟩)
      · exact mem_basePairs_iff.mpr (hb p hp)
      · exact hp
    · intro hp
      by_cases h : p ∈ pref
      · exact Or.inl h
      · refine Or.inr ⟨hp, ?_⟩
        cases hc : pref.contains p
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) h
  exact hperm.trans (basePairs_perm N)

private theorem idxOf_completeRanking_of_mem {N : ℕ} {pref : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hx : x ∈ pref) : (completeRanking N pref).idxOf x = pref.idxOf x :=
  List.idxOf_append_of_mem hx

private theorem idxOf_completeRanking_of_not_mem {N : ℕ} {pref : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hx : x ∉ pref) :
    (completeRanking N pref).idxOf x =
      pref.length + ((basePairs N).filter (fun p => !pref.contains p)).idxOf x :=
  List.idxOf_append_of_notMem hx

private theorem prefers_of_mem_not_mem {N : ℕ} {pref : List (ℕ × ℕ)} {x y : ℕ × ℕ}
    (hx : x ∈ pref) (hy : y ∉ pref) : Prefers (completeRanking N pref) x y := by
  unfold Prefers
  rw [idxOf_completeRanking_of_mem hx, idxOf_completeRanking_of_not_mem hy]
  have := List.idxOf_lt_length_of_mem hx
  omega

private theorem prefers_of_mem_mem {N : ℕ} {pref : List (ℕ × ℕ)} {x y : ℕ × ℕ}
    (hx : x ∈ pref) (hy : y ∈ pref) :
    Prefers (completeRanking N pref) x y ↔ pref.idxOf x < pref.idxOf y := by
  unfold Prefers
  rw [idxOf_completeRanking_of_mem hx, idxOf_completeRanking_of_mem hy]

private theorem prefers_head_of_ne {N : ℕ} {x y : ℕ × ℕ} {rest : List (ℕ × ℕ)} (hne : y ≠ x) :
    Prefers (completeRanking N (x :: rest)) x y := by
  unfold Prefers completeRanking
  simp only [List.cons_append, List.idxOf_cons_self, List.idxOf_cons_ne _ hne.symm]
  omega

private theorem prefers_basePairs_of_fst_gt {N : ℕ} {pref : List (ℕ × ℕ)} {x y : ℕ × ℕ}
    (hxnot : x ∉ pref) (hynot : y ∉ pref)
    (hx1 : x.1 < N) (hx2 : x.2 < N) (hy1 : y.1 < N) (hy2 : y.2 < N) (hgt : y.1 < x.1) :
    Prefers (completeRanking N pref) x y := by
  unfold Prefers
  rw [idxOf_completeRanking_of_not_mem hxnot, idxOf_completeRanking_of_not_mem hynot]
  let score : ℕ × ℕ → ℕ := fun p => (N - 1 - p.1) * N + p.2
  have hpwBase : (basePairs N).Pairwise (fun p q => score p < score q) := by
    rw [basePairs, List.product, List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun {b₁ b₂} h => by dsimp only [score]; omega
    · rw [List.pairwise_reverse]
      exact List.pairwise_lt_range.imp_of_mem fun {a₂ a₁} ha₂ ha₁ hlt => by
        intro p hp q hq
        obtain ⟨b₁, hb₁, rfl⟩ := List.mem_map.mp hp
        obtain ⟨b₂, hb₂, rfl⟩ := List.mem_map.mp hq
        rw [List.mem_range] at ha₁ ha₂ hb₁ hb₂
        dsimp only [score]
        have hsub : N - 1 - a₁ + 1 ≤ N - 1 - a₂ := by omega
        nlinarith
  have hpw := hpwBase.filter (fun p => !pref.contains p)
  have hx' : x ∈ (basePairs N).filter (fun p => !pref.contains p) :=
    List.mem_filter.mpr ⟨mem_basePairs_iff.mpr ⟨hx1, hx2⟩, by simp [hxnot]⟩
  have hy' : y ∈ (basePairs N).filter (fun p => !pref.contains p) :=
    List.mem_filter.mpr ⟨mem_basePairs_iff.mpr ⟨hy1, hy2⟩, by simp [hynot]⟩
  have hfilt : ((basePairs N).filter (fun p => !pref.contains p)).idxOf x <
      ((basePairs N).filter (fun p => !pref.contains p)).idxOf y := by
    rw [List.Pairwise.idxOf_lt_iff hpw hx' hy']
    dsimp only [score]
    have hsub : N - 1 - x.1 + 1 ≤ N - 1 - y.1 := by omega
    nlinarith
  omega

/-! ### Gadget blocks and graph-to-3GSM translation -/

private def vertBlockW (b : ℕ) : List (List (ℕ × ℕ)) :=
  [ [(b + 3, b + 3), (b + 4, b + 4), (b + 0, b + 0), (b + 7, b + 7), (b + 10, b + 10)],
    [(b + 3, b + 3), (b + 4, b + 4), (b + 1, b + 1), (b + 8, b + 8), (b + 11, b + 11)],
    [(b + 3, b + 3), (b + 4, b + 4), (b + 2, b + 2), (b + 9, b + 9), (b + 12, b + 12)],
    [(b + 0, b + 5), (b + 1, b + 5), (b + 2, b + 5)],
    [(b + 0, b + 6), (b + 1, b + 6), (b + 2, b + 6)],
    [(b + 5, b + 0), (b + 5, b + 1), (b + 5, b + 2)],
    [(b + 6, b + 0), (b + 6, b + 1), (b + 6, b + 2)],
    [(b + 10, b + 7)],
    [(b + 11, b + 8)],
    [(b + 12, b + 9)],
    [(b + 7, b + 10)],
    [(b + 8, b + 11)],
    [(b + 9, b + 12)] ]

private def vertBlockM (b : ℕ) : List (List (ℕ × ℕ)) :=
  [ [(b + 3, b + 5), (b + 4, b + 6)],
    [(b + 3, b + 5), (b + 4, b + 6)],
    [(b + 3, b + 5), (b + 4, b + 6)],
    [(b + 0, b + 3), (b + 1, b + 3), (b + 2, b + 3)],
    [(b + 0, b + 4), (b + 1, b + 4), (b + 2, b + 4)],
    [(b + 5, b + 2), (b + 5, b + 1), (b + 5, b + 0)],
    [(b + 6, b + 2), (b + 6, b + 1), (b + 6, b + 0)],
    [(b + 0, b + 7), (b + 10, b + 10)],
    [(b + 1, b + 8), (b + 11, b + 11)],
    [(b + 2, b + 9), (b + 12, b + 12)],
    [(b + 0, b + 10), (b + 7, b + 7)],
    [(b + 1, b + 11), (b + 8, b + 8)],
    [(b + 2, b + 12), (b + 9, b + 9)] ]

private def vertBlockD (b : ℕ) : List (List (ℕ × ℕ)) :=
  [ [(b + 5, b + 5), (b + 6, b + 6)],
    [(b + 5, b + 5), (b + 6, b + 6)],
    [(b + 5, b + 5), (b + 6, b + 6)],
    [(b + 2, b + 3), (b + 1, b + 3), (b + 0, b + 3)],
    [(b + 2, b + 4), (b + 1, b + 4), (b + 0, b + 4)],
    [(b + 3, b + 2), (b + 3, b + 1), (b + 3, b + 0)],
    [(b + 4, b + 2), (b + 4, b + 1), (b + 4, b + 0)],
    [(b + 7, b + 10), (b + 0, b + 7)],
    [(b + 8, b + 11), (b + 1, b + 8)],
    [(b + 9, b + 12), (b + 2, b + 9)],
    [(b + 0, b + 10), (b + 10, b + 7)],
    [(b + 1, b + 11), (b + 11, b + 8)],
    [(b + 2, b + 12), (b + 12, b + 9)] ]

private def edgeBlockW (bu bv e : ℕ) : List (List (ℕ × ℕ)) :=
  [ [(bv + 0, bu + 0), (e + 0, e + 0)],
    [(bv + 1, bu + 1), (e + 1, e + 1)],
    [(bv + 2, bu + 2), (e + 2, e + 2)] ]

private def edgePrefsW : ℕ → List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | _, [] => []
  | e, (u, v) :: es => edgeBlockW (13 * u) (13 * v) e ++ edgePrefsW (e + 3) es

private def vertPrefs (blk : ℕ → List (List (ℕ × ℕ))) (n : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range n).flatMap fun u => blk (13 * u)

private def allPrefsW (n : ℕ) (es : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  vertPrefs vertBlockW n ++ edgePrefsW (13 * n) es

private def allPrefsM (n m : ℕ) : List (List (ℕ × ℕ)) :=
  vertPrefs vertBlockM n ++ List.replicate (3 * m) []

private def allPrefsD (n m : ℕ) : List (List (ℕ × ℕ)) :=
  vertPrefs vertBlockD n ++ List.replicate (3 * m) []

private abbrev to3GSM (n : ℕ) (es : List (ℕ × ℕ)) : ThreeDimensionalStableMatchingInstance :=
  (13 * n + 3 * es.length,
    (allPrefsW n es).map (completeRanking (13 * n + 3 * es.length)),
    (allPrefsM n es.length).map (completeRanking (13 * n + 3 * es.length)),
    (allPrefsD n es.length).map (completeRanking (13 * n + 3 * es.length)))

/-! ### Lengths and indexing of prefix lists -/

private theorem length_vertBlockW (b : ℕ) : (vertBlockW b).length = 13 := rfl
private theorem length_vertBlockM (b : ℕ) : (vertBlockM b).length = 13 := rfl
private theorem length_vertBlockD (b : ℕ) : (vertBlockD b).length = 13 := rfl

private theorem length_vertPrefs {blk : ℕ → List (List (ℕ × ℕ))}
    (hlen : ∀ b, (blk b).length = 13) (n : ℕ) :
    (vertPrefs blk n).length = 13 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vertPrefs, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, hlen] at ih ⊢
    omega

private theorem length_edgePrefsW (e : ℕ) (es : List (ℕ × ℕ)) :
    (edgePrefsW e es).length = 3 * es.length := by
  induction es generalizing e with
  | nil => rfl
  | cons p es ih =>
    obtain ⟨u, v⟩ := p
    simp only [edgePrefsW, List.length_append, edgeBlockW, List.length_cons, List.length_nil, ih]
    omega

private theorem vertPrefs_getElem {blk : ℕ → List (List (ℕ × ℕ))}
    (hlen : ∀ b, (blk b).length = 13) (n u r : ℕ) (hu : u < n) (hr : r < 13) :
    (vertPrefs blk n)[13 * u + r]'(by rw [length_vertPrefs hlen]; omega) =
      (blk (13 * u))[r]'(by rw [hlen]; exact hr) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hpref : vertPrefs blk (n + 1) = vertPrefs blk n ++ blk (13 * n) := by
      simp [vertPrefs, List.range_succ]
    simp only [hpref]
    by_cases hlt : u < n
    · rw [List.getElem_append_left (by rw [length_vertPrefs hlen]; omega)]
      exact ih hlt
    · have hueq : u = n := by omega
      subst hueq
      rw [List.getElem_append_right (by rw [length_vertPrefs hlen]; omega)]
      congr 1
      rw [length_vertPrefs hlen]
      omega

private theorem edgePrefsW_getElem (e : ℕ) (es : List (ℕ × ℕ)) (i k : ℕ)
    (hi : i < es.length) (hk : k < 3) :
    (edgePrefsW e es)[3 * i + k]'(by rw [length_edgePrefsW]; omega) =
      (edgeBlockW (13 * es[i].1) (13 * es[i].2) (e + 3 * i))[k]'(by simp [edgeBlockW]; omega) := by
  induction es generalizing e i with
  | nil => simp at hi
  | cons p es ih =>
    obtain ⟨u, v⟩ := p
    cases i with
    | zero =>
      simp only [edgePrefsW, Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [edgeBlockW]; omega)]
    | succ i =>
      simp only [edgePrefsW, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp [edgeBlockW]; omega)]
      have hidx : 3 * (i + 1) + k - (edgeBlockW (13 * u) (13 * v) e).length = 3 * i + k := by
        simp [edgeBlockW]; omega
      simp only [hidx]
      have h := ih (e + 3) i (by simpa using hi)
      rw [show e + 3 + 3 * i = e + 3 * (i + 1) by omega] at h
      exact h

private theorem length_allPrefsW (n : ℕ) (es : List (ℕ × ℕ)) :
    (allPrefsW n es).length = 13 * n + 3 * es.length := by
  simp [allPrefsW, length_vertPrefs length_vertBlockW, length_edgePrefsW]

private theorem length_allPrefsM (n m : ℕ) :
    (allPrefsM n m).length = 13 * n + 3 * m := by
  simp [allPrefsM, length_vertPrefs length_vertBlockM]

private theorem length_allPrefsD (n m : ℕ) :
    (allPrefsD n m).length = 13 * n + 3 * m := by
  simp [allPrefsD, length_vertPrefs length_vertBlockD]

private theorem women_getD_vert (n : ℕ) (es : List (ℕ × ℕ)) (u r : ℕ) (hu : u < n) (hr : r < 13) :
    (to3GSM n es).2.1.getD (13 * u + r) [] =
      completeRanking (13 * n + 3 * es.length)
        ((vertBlockW (13 * u))[r]'(by rw [length_vertBlockW]; exact hr)) := by
  have hlen : 13 * u + r < (to3GSM n es).2.1.length := by
    simp [length_allPrefsW]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [List.getElem_map, allPrefsW]
  rw [List.getElem_append_left (by rw [length_vertPrefs length_vertBlockW]; omega)]
  rw [vertPrefs_getElem length_vertBlockW n u r hu hr]

private theorem women_getD_edge (n : ℕ) (es : List (ℕ × ℕ)) (i k : ℕ)
    (hi : i < es.length) (hk : k < 3) :
    (to3GSM n es).2.1.getD (13 * n + 3 * i + k) [] =
      completeRanking (13 * n + 3 * es.length)
        ((edgeBlockW (13 * es[i].1) (13 * es[i].2) (13 * n + 3 * i))[k]'(by
          simp [edgeBlockW]; omega)) := by
  have hlen : 13 * n + 3 * i + k < (to3GSM n es).2.1.length := by
    simp [length_allPrefsW]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [List.getElem_map, allPrefsW]
  rw [List.getElem_append_right (by rw [length_vertPrefs length_vertBlockW]; omega)]
  have hsub : 13 * n + 3 * i + k - (vertPrefs vertBlockW n).length = 3 * i + k := by
    rw [length_vertPrefs length_vertBlockW]; omega
  simp only [hsub]
  rw [edgePrefsW_getElem (13 * n) es i k hi hk]

private theorem men_getD_vert (n : ℕ) (es : List (ℕ × ℕ)) (u r : ℕ) (hu : u < n) (hr : r < 13) :
    (to3GSM n es).2.2.1.getD (13 * u + r) [] =
      completeRanking (13 * n + 3 * es.length)
        ((vertBlockM (13 * u))[r]'(by rw [length_vertBlockM]; exact hr)) := by
  have hlen : 13 * u + r < (to3GSM n es).2.2.1.length := by
    simp [length_allPrefsM]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [List.getElem_map, allPrefsM]
  rw [List.getElem_append_left (by rw [length_vertPrefs length_vertBlockM]; omega)]
  rw [vertPrefs_getElem length_vertBlockM n u r hu hr]

private theorem dogs_getD_vert (n : ℕ) (es : List (ℕ × ℕ)) (u r : ℕ) (hu : u < n) (hr : r < 13) :
    (to3GSM n es).2.2.2.getD (13 * u + r) [] =
      completeRanking (13 * n + 3 * es.length)
        ((vertBlockD (13 * u))[r]'(by rw [length_vertBlockD]; exact hr)) := by
  have hlen : 13 * u + r < (to3GSM n es).2.2.2.length := by
    simp [length_allPrefsD]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [List.getElem_map, allPrefsD]
  rw [List.getElem_append_left (by rw [length_vertPrefs length_vertBlockD]; omega)]
  rw [vertPrefs_getElem length_vertBlockD n u r hu hr]

/-! ### Well-formedness of `to3GSM` -/

private theorem vertBlockW_good (N b : ℕ) (hb : b + 13 ≤ N) :
    ∀ pref ∈ vertBlockW b, pref.Nodup ∧ ∀ p ∈ pref, p.1 < N ∧ p.2 < N := by
  intro pref hpref
  simp only [vertBlockW, List.mem_cons, List.not_mem_nil, or_false] at hpref
  rcases hpref with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, fun p hp => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        not_or, List.nodup_nil, not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
  · refine ⟨?_, fun p hp => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        not_or, List.nodup_nil, not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
  · refine ⟨?_, fun p hp => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        not_or, List.nodup_nil, not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
  · refine ⟨?_, fun p hp => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        not_or, List.nodup_nil, not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> omega
  · refine ⟨?_, fun p hp => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        not_or, List.nodup_nil, not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> omega
  · refine ⟨?_, fun p hp => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        not_or, List.nodup_nil, not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> omega
  · refine ⟨?_, fun p hp => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        not_or, List.nodup_nil, not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> omega
  all_goals
    refine ⟨List.nodup_singleton _, fun p hp => ?_⟩
    simp only [List.mem_singleton] at hp
    subst hp
    omega

private theorem vertBlockM_good (N b : ℕ) (hb : b + 13 ≤ N) :
    ∀ pref ∈ vertBlockM b, pref.Nodup ∧ ∀ p ∈ pref, p.1 < N ∧ p.2 < N := by
  intro pref hpref
  simp only [vertBlockM, List.mem_cons, List.not_mem_nil, or_false] at hpref
  rcases hpref with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        not_or, List.nodup_nil, not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> omega

private theorem vertBlockD_good (N b : ℕ) (hb : b + 13 ≤ N) :
    ∀ pref ∈ vertBlockD b, pref.Nodup ∧ ∀ p ∈ pref, p.1 < N ∧ p.2 < N := by
  intro pref hpref
  simp only [vertBlockD, List.mem_cons, List.not_mem_nil, or_false] at hpref
  rcases hpref with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        not_or, List.nodup_nil, not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> omega

private theorem edgePrefsW_good (N n : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (e : ℕ), 13 * n ≤ e → e + 3 * es.length ≤ N →
      (∀ p ∈ es, p.1 < n ∧ p.2 < n) →
      ∀ pref ∈ edgePrefsW e es, pref.Nodup ∧ ∀ p ∈ pref, p.1 < N ∧ p.2 < N
  | [], _, _, _, _, _, h => by simp [edgePrefsW] at h
  | (u, v) :: es, e, he, hN, hb, pref, hpref => by
    obtain ⟨hu, hv⟩ := hb (u, v) List.mem_cons_self
    simp only [List.length_cons] at hN
    simp only [edgePrefsW, List.mem_append] at hpref
    rcases hpref with h1 | h2
    · simp only [edgeBlockW, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      all_goals
        refine ⟨?_, fun p hp => ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            List.nodup_nil, not_false_eq_true, and_true]; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> omega
    · exact edgePrefsW_good N n es (e + 3) (by omega) (by omega)
        (fun p hp => hb p (List.mem_cons_of_mem _ hp)) pref h2

private theorem to3GSM_wellFormed {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (to3GSM n es) := by
  let N := 13 * n + 3 * es.length
  refine ⟨by simp [length_allPrefsW], by simp [length_allPrefsM],
    by simp [length_allPrefsD], ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨pref, hpref, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hpref with h | h
    · obtain ⟨u, hu, hpu⟩ := List.mem_flatMap.mp h
      have hu' := List.mem_range.mp hu
      obtain ⟨hnd, hbd⟩ := vertBlockW_good N (13 * u) (by omega) pref hpu
      exact isRanking_completeRanking hnd hbd
    · obtain ⟨hnd, hbd⟩ := edgePrefsW_good N n es (13 * n) le_rfl le_rfl hb pref h
      exact isRanking_completeRanking hnd hbd
  · intro r hr
    obtain ⟨pref, hpref, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hpref with h | h
    · obtain ⟨u, hu, hpu⟩ := List.mem_flatMap.mp h
      have hu' := List.mem_range.mp hu
      obtain ⟨hnd, hbd⟩ := vertBlockM_good N (13 * u) (by omega) pref hpu
      exact isRanking_completeRanking hnd hbd
    · rcases List.mem_replicate.mp h with ⟨_, rfl⟩
      exact isRanking_completeRanking List.nodup_nil (by simp)
  · intro r hr
    obtain ⟨pref, hpref, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hpref with h | h
    · obtain ⟨u, hu, hpu⟩ := List.mem_flatMap.mp h
      have hu' := List.mem_range.mp hu
      obtain ⟨hnd, hbd⟩ := vertBlockD_good N (13 * u) (by omega) pref hpu
      exact isRanking_completeRanking hnd hbd
    · rcases List.mem_replicate.mp h with ⟨_, rfl⟩
      exact isRanking_completeRanking List.nodup_nil (by simp)

/-! ### Completeness: proper 3-coloring implies stable marriage -/

private def c0 (k : Fin 3) : Fin 3 := k + 1
private def c1 (k : Fin 3) : Fin 3 := k + 2

private def blockMu (k : Fin 3) (r : Fin 13) : Fin 13 :=
  if r.val = k.val then r
  else if r.val = (c0 k).val then 3
  else if r.val = (c1 k).val then 4
  else if r.val = 3 then ⟨(c0 k).val, by omega⟩
  else if r.val = 4 then ⟨(c1 k).val, by omega⟩
  else if r.val = 5 then 5
  else if r.val = 6 then 6
  else if r.val = 7 then 10
  else if r.val = 8 then 11
  else if r.val = 9 then 12
  else if r.val = 10 then 7
  else if r.val = 11 then 8
  else 9

private def blockNu (k : Fin 3) (r : Fin 13) : Fin 13 :=
  if r.val = k.val then r
  else if r.val = (c0 k).val then 3
  else if r.val = (c1 k).val then 4
  else if r.val = 3 then 5
  else if r.val = 4 then 6
  else if r.val = 5 then ⟨(c0 k).val, by omega⟩
  else if r.val = 6 then ⟨(c1 k).val, by omega⟩
  else r

private def blockNuInv (k : Fin 3) (r : Fin 13) : Fin 13 :=
  if r.val = k.val then r
  else if r.val = 3 then ⟨(c0 k).val, by omega⟩
  else if r.val = 4 then ⟨(c1 k).val, by omega⟩
  else if r.val = 5 then 3
  else if r.val = 6 then 4
  else if r.val = (c0 k).val then 5
  else if r.val = (c1 k).val then 6
  else r

private theorem blockMu_invol : ∀ (k : Fin 3) (r : Fin 13), blockMu k (blockMu k r) = r := by
  decide

private theorem blockNu_left_inv : ∀ (k : Fin 3) (r : Fin 13), blockNuInv k (blockNu k r) = r := by
  decide

private theorem blockNu_right_inv : ∀ (k : Fin 3) (r : Fin 13), blockNu k (blockNuInv k r) = r := by
  decide

private def liftBlock {n m : ℕ} (c : ℕ → Fin 3) (f : Fin 3 → Fin 13 → Fin 13)
    (x : Fin (13 * n + 3 * m)) : Fin (13 * n + 3 * m) :=
  if h : x.val < 13 * n then
    ⟨13 * (x.val / 13) + (f (c (x.val / 13)) ⟨x.val % 13, Nat.mod_lt _ (by omega)⟩).val, by
      have hf := (f (c (x.val / 13)) ⟨x.val % 13, Nat.mod_lt _ (by omega)⟩).isLt
      omega⟩
  else x

private theorem liftBlock_vert {n m : ℕ} (c : ℕ → Fin 3) (f : Fin 3 → Fin 13 → Fin 13)
    (u : ℕ) (hu : u < n) (r : Fin 13) :
    liftBlock (n := n) (m := m) c f ⟨13 * u + r.val, by have := r.isLt; omega⟩ =
      ⟨13 * u + (f (c u) r).val, by have := (f (c u) r).isLt; omega⟩ := by
  ext
  have hlt : 13 * u + r.val < 13 * n := by have := r.isLt; omega
  have hdiv : (13 * u + r.val) / 13 = u := by have := r.isLt; omega
  have hmod : (13 * u + r.val) % 13 = r.val := by have := r.isLt; omega
  simp [liftBlock, hlt, hdiv, hmod]

private theorem liftBlock_edge {n m : ℕ} (c : ℕ → Fin 3) (f : Fin 3 → Fin 13 → Fin 13)
    (x : Fin (13 * n + 3 * m)) (hx : 13 * n ≤ x.val) :
    liftBlock c f x = x := by
  simp [liftBlock, show ¬ x.val < 13 * n by omega]

private theorem liftBlock_comp {n m : ℕ} (c : ℕ → Fin 3)
    {f g : Fin 3 → Fin 13 → Fin 13} (hfg : ∀ k r, f k (g k r) = r)
    (x : Fin (13 * n + 3 * m)) :
    liftBlock c f (liftBlock c g x) = x := by
  by_cases h : x.val < 13 * n
  · let u := x.val / 13
    let r : Fin 13 := ⟨x.val % 13, Nat.mod_lt _ (by omega)⟩
    have hu : u < n := by omega
    have hx : x = ⟨13 * u + r.val, by have := r.isLt; omega⟩ := by ext; simp [u, r]; omega
    rw [hx, liftBlock_vert c g u hu r, liftBlock_vert c f u hu (g (c u) r)]
    ext
    simp [hfg]
  · rw [liftBlock_edge c g x (by omega), liftBlock_edge c f x (by omega)]

private def colMu {n m : ℕ} (c : ℕ → Fin 3) : Fin (13 * n + 3 * m) ≃ Fin (13 * n + 3 * m) where
  toFun := liftBlock c blockMu
  invFun := liftBlock c blockMu
  left_inv := liftBlock_comp c blockMu_invol
  right_inv := liftBlock_comp c blockMu_invol

private def colNu {n m : ℕ} (c : ℕ → Fin 3) : Fin (13 * n + 3 * m) ≃ Fin (13 * n + 3 * m) where
  toFun := liftBlock c blockNu
  invFun := liftBlock c blockNuInv
  left_inv := liftBlock_comp c blockNu_left_inv
  right_inv := liftBlock_comp c blockNu_right_inv

private theorem vert_pair_shift_idxOf (b : ℕ) (l : List (ℕ × ℕ)) (x y : ℕ) :
    (l.map (fun q => (b + q.1, b + q.2))).idxOf (b + x, b + y) = l.idxOf (x, y) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    by_cases h : q = (x, y)
    · subst h; simp
    · have h' : (b + q.1, b + q.2) ≠ (b + x, b + y) := by
        intro heq
        apply h
        exact Prod.ext (by have := congrArg Prod.fst heq; omega)
          (by have := congrArg Prod.snd heq; omega)
      simp [List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ h', ih]

private theorem vertBlockW_shift (b : ℕ) (r : Fin 13) :
    (vertBlockW b)[r.val]'(by simp [vertBlockW]) =
      ((vertBlockW 0)[r.val]'(by simp [vertBlockW])).map (fun q => (b + q.1, b + q.2)) := by
  fin_cases r <;> rfl

private theorem vertBlockM_shift (b : ℕ) (r : Fin 13) :
    (vertBlockM b)[r.val]'(by simp [vertBlockM]) =
      ((vertBlockM 0)[r.val]'(by simp [vertBlockM])).map (fun q => (b + q.1, b + q.2)) := by
  fin_cases r <;> rfl

private theorem vertBlockD_shift (b : ℕ) (r : Fin 13) :
    (vertBlockD b)[r.val]'(by simp [vertBlockD]) =
      ((vertBlockD 0)[r.val]'(by simp [vertBlockD])).map (fun q => (b + q.1, b + q.2)) := by
  fin_cases r <;> rfl

private theorem vert_assigned_mem :
    ∀ (k : Fin 3) (r : Fin 13),
      ((blockMu k r).val, (blockNu k r).val) ∈ (vertBlockW 0)[r.val]'(by simp [vertBlockW]) := by
  decide

private theorem vertBlockW_zero_lt :
    ∀ (r : Fin 13), ∀ q ∈ (vertBlockW 0)[r.val]'(by simp [vertBlockW]),
      q.1 < 13 ∧ q.2 < 13 := by
  decide

private theorem edgeBlockW_getElem (bu bv e : ℕ) (k : Fin 3) :
    (edgeBlockW bu bv e)[k.val]'(by simp [edgeBlockW]) =
      [(bv + k.val, bu + k.val), (e + k.val, e + k.val)] := by
  fin_cases k <;> rfl

private theorem vertBlockM_getElem_lt3 (b : ℕ) (k : Fin 3) :
    (vertBlockM b)[k.val]'(by simp [vertBlockM]; omega) =
      [(b + 3, b + 5), (b + 4, b + 6)] := by
  fin_cases k <;> rfl

private theorem vertBlockD_getElem_lt3 (b : ℕ) (k : Fin 3) :
    (vertBlockD b)[k.val]'(by simp [vertBlockD]; omega) =
      [(b + 5, b + 5), (b + 6, b + 6)] := by
  fin_cases k <;> rfl

private theorem blockMu_ne_color : ∀ (k cv : Fin 3), k ≠ cv →
    ((blockMu cv ⟨k.val, by omega⟩).val = 3 ∧
      (blockNu cv (blockMu cv ⟨k.val, by omega⟩)).val = 5) ∨
    ((blockMu cv ⟨k.val, by omega⟩).val = 4 ∧
      (blockNu cv (blockMu cv ⟨k.val, by omega⟩)).val = 6) := by
  decide

private theorem blockNuInv_ne_color : ∀ (k cu : Fin 3), k ≠ cu →
    ((blockNuInv cu ⟨k.val, by omega⟩).val = 5 ∧
      (blockMu cu (blockNuInv cu ⟨k.val, by omega⟩)).val = 5) ∨
    ((blockNuInv cu ⟨k.val, by omega⟩).val = 6 ∧
      (blockMu cu (blockNuInv cu ⟨k.val, by omega⟩)).val = 6) := by
  decide

private def vertNoBlockCheck (k : Fin 3) (r b' d' : Fin 13) : Bool :=
  let wL := (vertBlockW 0)[r.val]'(by simp [vertBlockW])
  let mL := (vertBlockM 0)[b'.val]'(by simp [vertBlockM])
  let dL := (vertBlockD 0)[d'.val]'(by simp [vertBlockD])
  !(wL.contains (b'.val, d'.val)) ||
  !(wL.idxOf (b'.val, d'.val) < wL.idxOf ((blockMu k r).val, (blockNu k r).val)) ||
  (mL.contains (r.val, d'.val) &&
   mL.contains ((blockMu k b').val, (blockNu k (blockMu k b')).val) &&
   mL.idxOf ((blockMu k b').val, (blockNu k (blockMu k b')).val) ≤ mL.idxOf (r.val, d'.val)) ||
  (dL.contains (r.val, b'.val) &&
   dL.contains ((blockNuInv k d').val, (blockMu k (blockNuInv k d')).val) &&
   dL.idxOf ((blockNuInv k d').val, (blockMu k (blockNuInv k d')).val) ≤ dL.idxOf (r.val, b'.val))

private theorem vertNoBlockCheck_true : ∀ k r b' d', vertNoBlockCheck k r b' d' = true := by
  decide

private theorem vert_no_block_local (k : Fin 3) (r b' d' : Fin 13)
    (hmem : (b'.val, d'.val) ∈ (vertBlockW 0)[r.val]'(by simp [vertBlockW]))
    (hlt : ((vertBlockW 0)[r.val]'(by simp [vertBlockW])).idxOf (b'.val, d'.val) <
      ((vertBlockW 0)[r.val]'(by simp [vertBlockW])).idxOf
        ((blockMu k r).val, (blockNu k r).val)) :
    ( ((r.val, d'.val) ∈ (vertBlockM 0)[b'.val]'(by simp [vertBlockM]) ∧
       ((blockMu k b').val, (blockNu k (blockMu k b')).val) ∈
         (vertBlockM 0)[b'.val]'(by simp [vertBlockM]) ∧
       ((vertBlockM 0)[b'.val]'(by simp [vertBlockM])).idxOf
         ((blockMu k b').val, (blockNu k (blockMu k b')).val) ≤
         ((vertBlockM 0)[b'.val]'(by simp [vertBlockM])).idxOf (r.val, d'.val)) ∨
      ((r.val, b'.val) ∈ (vertBlockD 0)[d'.val]'(by simp [vertBlockD]) ∧
       ((blockNuInv k d').val, (blockMu k (blockNuInv k d')).val) ∈
         (vertBlockD 0)[d'.val]'(by simp [vertBlockD]) ∧
       ((vertBlockD 0)[d'.val]'(by simp [vertBlockD])).idxOf
         ((blockNuInv k d').val, (blockMu k (blockNuInv k d')).val) ≤
         ((vertBlockD 0)[d'.val]'(by simp [vertBlockD])).idxOf (r.val, b'.val)) ) := by
  have h := vertNoBlockCheck_true k r b' d'
  unfold vertNoBlockCheck at h
  have hmc : ((vertBlockW 0)[r.val]'(by simp [vertBlockW])).contains (b'.val, d'.val) = true :=
    List.contains_iff_mem.mpr hmem
  have hltc : decide (((vertBlockW 0)[r.val]'(by simp [vertBlockW])).idxOf (b'.val, d'.val) <
      ((vertBlockW 0)[r.val]'(by simp [vertBlockW])).idxOf
        ((blockMu k r).val, (blockNu k r).val)) = true :=
    decide_eq_true hlt
  simp only [hmc, hltc, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    List.contains_iff_mem, decide_eq_true_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h2, h3⟩

private theorem feasible_of_colProper {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {c : ℕ → Fin 3} (hc : ColProper c es) :
    ThreeDimensionalStableMatchingFeasible (to3GSM n es) := by
  refine ⟨colMu c, colNu c, fun a b d huns => ?_⟩
  obtain ⟨hw, hm, hd⟩ := huns
  by_cases ha : a.val < 13 * n
  · let u := a.val / 13
    let r : Fin 13 := ⟨a.val % 13, Nat.mod_lt _ (by omega)⟩
    have hu : u < n := by omega
    have haeq : a = ⟨13 * u + r.val, by
        change 13 * u + r.val < 13 * n + 3 * es.length; have := r.isLt; omega⟩ := by
      ext; simp [u, r]; omega
    rw [haeq, women_getD_vert n es u r.val hu r.isLt] at hw
    have hμa : (colMu c a : ℕ) = 13 * u + (blockMu (c u) r).val := by
      rw [haeq]; exact congrArg Fin.val (liftBlock_vert c blockMu u hu r)
    have hνa : (colNu c a : ℕ) = 13 * u + (blockNu (c u) r).val := by
      rw [haeq]; exact congrArg Fin.val (liftBlock_vert c blockNu u hu r)
    rw [← haeq, hμa, hνa] at hw
    have hsh : Function.Injective (fun q : ℕ × ℕ => (13 * u + q.1, 13 * u + q.2)) :=
      fun _ _ h => Prod.ext (by simp_all) (by simp_all)
    have hassW : (13 * u + (blockMu (c u) r).val, 13 * u + (blockNu (c u) r).val) ∈
        (vertBlockW (13 * u))[r.val]'(by simp [vertBlockW]) := by
      rw [vertBlockW_shift]
      exact (List.mem_map_of_injective hsh).mpr (vert_assigned_mem (c u) r)
    have hbdmem : ((b : ℕ), (d : ℕ)) ∈ (vertBlockW (13 * u))[r.val]'(by simp [vertBlockW]) := by
      by_contra hnot
      have hlt := prefers_of_mem_not_mem (N := 13 * n + 3 * es.length) hassW hnot
      unfold Prefers at hw hlt
      omega
    rw [vertBlockW_shift] at hbdmem
    obtain ⟨q, hqmem, hqeq⟩ := List.mem_map.mp hbdmem
    have hqlt := vertBlockW_zero_lt r q hqmem
    let b' : Fin 13 := ⟨q.1, hqlt.1⟩
    let d' : Fin 13 := ⟨q.2, hqlt.2⟩
    have hqmem' : (b'.val, d'.val) ∈ (vertBlockW 0)[r.val]'(by simp [vertBlockW]) := hqmem
    have hqeq' : (13 * u + b'.val, 13 * u + d'.val) = ((b : ℕ), (d : ℕ)) := hqeq
    have hidxW : ((vertBlockW 0)[r.val]'(by simp [vertBlockW])).idxOf (b'.val, d'.val) <
        ((vertBlockW 0)[r.val]'(by simp [vertBlockW])).idxOf
          ((blockMu (c u) r).val, (blockNu (c u) r).val) := by
      rw [← hqeq'] at hw
      have h1 := (prefers_of_mem_mem
        (by rw [vertBlockW_shift]; exact (List.mem_map_of_injective hsh).mpr hqmem') hassW).mp hw
      rw [vertBlockW_shift, vert_pair_shift_idxOf, vert_pair_shift_idxOf] at h1
      exact h1
    rcases vert_no_block_local (c u) r b' d' hqmem' hidxW with hM | hD
    · have hbeq : b = ⟨13 * u + b'.val, by
          change 13 * u + b'.val < 13 * n + 3 * es.length; have := b'.isLt; omega⟩ := by
        ext; exact (congrArg Prod.fst hqeq').symm
      have hdeq : d = ⟨13 * u + d'.val, by
          change 13 * u + d'.val < 13 * n + 3 * es.length; have := d'.isLt; omega⟩ := by
        ext; exact (congrArg Prod.snd hqeq').symm
      have hμb : ((colMu c).symm b : ℕ) = 13 * u + (blockMu (c u) b').val := by
        rw [hbeq]; exact congrArg Fin.val (liftBlock_vert c blockMu u hu b')
      have hνμb : (colNu c ((colMu c).symm b) : ℕ) =
          13 * u + (blockNu (c u) (blockMu (c u) b')).val := by
        have h1 : (colMu c).symm b =
            ⟨13 * u + (blockMu (c u) b').val, by
              have := (blockMu (c u) b').isLt; omega⟩ := by
          ext; exact hμb
        rw [h1]; exact congrArg Fin.val (liftBlock_vert c blockNu u hu (blockMu (c u) b'))
      rw [hbeq, men_getD_vert n es u b'.val hu b'.isLt, ← hbeq, hμb, hνμb, haeq, hdeq] at hm
      simp only at hm
      obtain ⟨h1, h2, h3⟩ := hM
      have hm' := (prefers_of_mem_mem
        (by rw [vertBlockM_shift]; exact (List.mem_map_of_injective hsh).mpr h1)
        (by rw [vertBlockM_shift]; exact (List.mem_map_of_injective hsh).mpr h2)).mp hm
      rw [vertBlockM_shift, vert_pair_shift_idxOf, vert_pair_shift_idxOf] at hm'
      omega
    · have hbeq : b = ⟨13 * u + b'.val, by
          change 13 * u + b'.val < 13 * n + 3 * es.length; have := b'.isLt; omega⟩ := by
        ext; exact (congrArg Prod.fst hqeq').symm
      have hdeq : d = ⟨13 * u + d'.val, by
          change 13 * u + d'.val < 13 * n + 3 * es.length; have := d'.isLt; omega⟩ := by
        ext; exact (congrArg Prod.snd hqeq').symm
      have hνd : ((colNu c).symm d : ℕ) = 13 * u + (blockNuInv (c u) d').val := by
        rw [hdeq]; exact congrArg Fin.val (liftBlock_vert c blockNuInv u hu d')
      have hμνd : (colMu c ((colNu c).symm d) : ℕ) =
          13 * u + (blockMu (c u) (blockNuInv (c u) d')).val := by
        have h1 : (colNu c).symm d =
            ⟨13 * u + (blockNuInv (c u) d').val, by
              have := (blockNuInv (c u) d').isLt; omega⟩ := by
          ext; exact hνd
        rw [h1]; exact congrArg Fin.val (liftBlock_vert c blockMu u hu (blockNuInv (c u) d'))
      rw [hdeq, dogs_getD_vert n es u d'.val hu d'.isLt, ← hdeq, hνd, hμνd, haeq, hbeq] at hd
      simp only at hd
      obtain ⟨h1, h2, h3⟩ := hD
      have hd' := (prefers_of_mem_mem
        (by rw [vertBlockD_shift]; exact (List.mem_map_of_injective hsh).mpr h1)
        (by rw [vertBlockD_shift]; exact (List.mem_map_of_injective hsh).mpr h2)).mp hd
      rw [vertBlockD_shift, vert_pair_shift_idxOf, vert_pair_shift_idxOf] at hd'
      omega
  · let i := (a.val - 13 * n) / 3
    let k : Fin 3 := ⟨(a.val - 13 * n) % 3, Nat.mod_lt _ (by omega)⟩
    have haLt : a.val < 13 * n + 3 * es.length := a.isLt
    have hi : i < es.length := by omega
    have haeq : a = ⟨13 * n + 3 * i + k.val, by
        change 13 * n + 3 * i + k.val < 13 * n + 3 * es.length
        have := k.isLt; omega⟩ := by
      ext; simp [i, k]; omega
    have hμa : colMu c a = a := liftBlock_edge c blockMu a (by omega)
    have hνa : colNu c a = a := liftBlock_edge c blockNu a (by omega)
    rw [hμa, hνa, haeq, women_getD_edge n es i k.val hi k.isLt] at hw
    let u := es[i].1
    let v := es[i].2
    have huv := hb es[i] (List.getElem_mem hi)
    have hu : u < n := huv.1
    have hv : v < n := huv.2
    have hne : c u ≠ c v := hc es[i] (List.getElem_mem hi)
    rw [edgeBlockW_getElem (13 * u) (13 * v) (13 * n + 3 * i) k] at hw
    have hbd : ((b : ℕ), (d : ℕ)) = (13 * v + k.val, 13 * u + k.val) := by
      by_contra hneq
      have hidx2 : (completeRanking (13 * n + 3 * es.length)
          [(13 * v + k.val, 13 * u + k.val),
            (13 * n + 3 * i + k.val, 13 * n + 3 * i + k.val)]).idxOf
          (13 * n + 3 * i + k.val, 13 * n + 3 * i + k.val) = 1 := by
        rw [idxOf_completeRanking_of_mem (by simp)]
        have hdiff : (13 * v + k.val, 13 * u + k.val) ≠
            (13 * n + 3 * i + k.val, 13 * n + 3 * i + k.val) := by
          intro h; have := congrArg Prod.fst h; omega
        simp [List.idxOf_cons_ne _ hdiff]
      have hidx1 : 1 ≤ (completeRanking (13 * n + 3 * es.length)
          [(13 * v + k.val, 13 * u + k.val),
            (13 * n + 3 * i + k.val, 13 * n + 3 * i + k.val)]).idxOf ((b : ℕ), (d : ℕ)) := by
        unfold completeRanking
        simp only [List.cons_append, List.idxOf_cons_ne _ (Ne.symm hneq)]
        omega
      unfold Prefers at hw
      simp only at hw
      omega
    have hbv : (b : ℕ) = 13 * v + k.val := congrArg Prod.fst hbd
    have hdu : (d : ℕ) = 13 * u + k.val := congrArg Prod.snd hbd
    by_cases hku : k = c u
    · have hkv : k ≠ c v := hku ▸ hne
      have hbeq : b = ⟨13 * v + k.val, by have := k.isLt; omega⟩ := Fin.ext hbv
      rw [hbeq, men_getD_vert n es v k.val hv (by omega), ← hbeq,
        vertBlockM_getElem_lt3 (13 * v) k] at hm
      have hnot : ((a : ℕ), (d : ℕ)) ∉ [(13 * v + 3, 13 * v + 5), (13 * v + 4, 13 * v + 6)] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
        omega
      have hmem : (((colMu c).symm b : ℕ), (colNu c ((colMu c).symm b) : ℕ)) ∈
          [(13 * v + 3, 13 * v + 5), (13 * v + 4, 13 * v + 6)] := by
        have h1 : (colMu c).symm b =
            ⟨13 * v + (blockMu (c v) ⟨k.val, by omega⟩).val, by
              have := (blockMu (c v) ⟨k.val, by omega⟩).isLt; omega⟩ := by
          have := liftBlock_vert (n := n) (m := es.length) c blockMu v hv ⟨k.val, by omega⟩
          rwa [← hbeq] at this
        have h2 : colNu c ((colMu c).symm b) =
            ⟨13 * v + (blockNu (c v) (blockMu (c v) ⟨k.val, by omega⟩)).val, by
              have := (blockNu (c v) (blockMu (c v) ⟨k.val, by omega⟩)).isLt; omega⟩ := by
          rw [h1]; exact liftBlock_vert (n := n) (m := es.length) c blockNu v hv _
        rw [h2, h1]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        rcases blockMu_ne_color k (c v) hkv with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      have hlt := prefers_of_mem_not_mem (N := 13 * n + 3 * es.length) hmem hnot
      unfold Prefers at hm hlt
      omega
    · have hdeq : d = ⟨13 * u + k.val, by have := k.isLt; omega⟩ := Fin.ext hdu
      rw [hdeq, dogs_getD_vert n es u k.val hu (by omega), ← hdeq,
        vertBlockD_getElem_lt3 (13 * u) k] at hd
      have hnot : ((a : ℕ), (b : ℕ)) ∉ [(13 * u + 5, 13 * u + 5), (13 * u + 6, 13 * u + 6)] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
        omega
      have hmem : (((colNu c).symm d : ℕ), (colMu c ((colNu c).symm d) : ℕ)) ∈
          [(13 * u + 5, 13 * u + 5), (13 * u + 6, 13 * u + 6)] := by
        have h1 : (colNu c).symm d =
            ⟨13 * u + (blockNuInv (c u) ⟨k.val, by omega⟩).val, by
              have := (blockNuInv (c u) ⟨k.val, by omega⟩).isLt; omega⟩ := by
          have := liftBlock_vert (n := n) (m := es.length) c blockNuInv u hu ⟨k.val, by omega⟩
          rwa [← hdeq] at this
        have h2 : colMu c ((colNu c).symm d) =
            ⟨13 * u + (blockMu (c u) (blockNuInv (c u) ⟨k.val, by omega⟩)).val, by
              have := (blockMu (c u) (blockNuInv (c u) ⟨k.val, by omega⟩)).isLt; omega⟩ := by
          rw [h1]; exact liftBlock_vert (n := n) (m := es.length) c blockMu u hu _
        rw [h2, h1]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        rcases blockNuInv_ne_color k (c u) hku with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      have hlt := prefers_of_mem_not_mem (N := 13 * n + 3 * es.length) hmem hnot
      unfold Prefers at hd hlt
      omega

/-! ### Soundness: stable marriage implies proper 3-coloring -/

private theorem lock_forces_allowed {n : ℕ} {es : List (ℕ × ℕ)}
    {μ ν : Fin (13 * n + 3 * es.length) ≃ Fin (13 * n + 3 * es.length)}
    (hstab : ∀ a b d, ¬ IsUnstableTriple (to3GSM n es) μ ν a b d)
    (u : ℕ) (hu : u < n) (k : Fin 3) :
    let a : Fin (13 * n + 3 * es.length) := ⟨13 * u + k.val, by omega⟩
    ((μ a : ℕ), (ν a : ℕ)) = (13 * u + 3, 13 * u + 3) ∨
      ((μ a : ℕ), (ν a : ℕ)) = (13 * u + 4, 13 * u + 4) ∨
      ((μ a : ℕ), (ν a : ℕ)) = (13 * u + k.val, 13 * u + k.val) := by
  intro a
  set b := 13 * u
  let wP1 : Fin (13 * n + 3 * es.length) := ⟨b + 7 + k.val, by omega⟩
  let mQ0 : Fin (13 * n + 3 * es.length) := ⟨b + 7 + k.val, by omega⟩
  let mQ1 : Fin (13 * n + 3 * es.length) := ⟨b + 10 + k.val, by omega⟩
  let dP0 : Fin (13 * n + 3 * es.length) := ⟨b + 7 + k.val, by omega⟩
  let dP1 : Fin (13 * n + 3 * es.length) := ⟨b + 10 + k.val, by omega⟩
  have hwa : (to3GSM n es).2.1.getD a [] =
      completeRanking (13 * n + 3 * es.length)
        [(b + 3, b + 3), (b + 4, b + 4), (b + k.val, b + k.val),
         (b + 7 + k.val, b + 7 + k.val), (b + 10 + k.val, b + 10 + k.val)] := by
    have h := women_getD_vert n es u k.val hu (by omega)
    have hp : (vertBlockW b)[k.val]'(by simp [vertBlockW]; omega) =
        [(b + 3, b + 3), (b + 4, b + 4), (b + k.val, b + k.val),
         (b + 7 + k.val, b + 7 + k.val), (b + 10 + k.val, b + 10 + k.val)] := by
      fin_cases k <;> rfl
    simpa [a, b, hp] using h
  have hwp1 : (to3GSM n es).2.1.getD wP1 [] =
      completeRanking (13 * n + 3 * es.length) [(b + 10 + k.val, b + 7 + k.val)] := by
    have h := women_getD_vert n es u (7 + k.val) hu (by omega)
    have hp : (vertBlockW b)[7 + k.val]'(by simp [vertBlockW]; omega) =
        [(b + 10 + k.val, b + 7 + k.val)] := by
      fin_cases k <;> rfl
    simpa [wP1, b, Nat.add_assoc, hp] using h
  have hmq0 : (to3GSM n es).2.2.1.getD mQ0 [] =
      completeRanking (13 * n + 3 * es.length)
        [(b + k.val, b + 7 + k.val), (b + 10 + k.val, b + 10 + k.val)] := by
    have h := men_getD_vert n es u (7 + k.val) hu (by omega)
    have hp : (vertBlockM b)[7 + k.val]'(by simp [vertBlockM]; omega) =
        [(b + k.val, b + 7 + k.val), (b + 10 + k.val, b + 10 + k.val)] := by
      fin_cases k <;> rfl
    simpa [mQ0, b, Nat.add_assoc, hp] using h
  have hmq1 : (to3GSM n es).2.2.1.getD mQ1 [] =
      completeRanking (13 * n + 3 * es.length)
        [(b + k.val, b + 10 + k.val), (b + 7 + k.val, b + 7 + k.val)] := by
    have h := men_getD_vert n es u (10 + k.val) hu (by omega)
    have hp : (vertBlockM b)[10 + k.val]'(by simp [vertBlockM]; omega) =
        [(b + k.val, b + 10 + k.val), (b + 7 + k.val, b + 7 + k.val)] := by
      fin_cases k <;> rfl
    simpa [mQ1, b, Nat.add_assoc, hp] using h
  have hdp0 : (to3GSM n es).2.2.2.getD dP0 [] =
      completeRanking (13 * n + 3 * es.length)
        [(b + 7 + k.val, b + 10 + k.val), (b + k.val, b + 7 + k.val)] := by
    have h := dogs_getD_vert n es u (7 + k.val) hu (by omega)
    have hp : (vertBlockD b)[7 + k.val]'(by simp [vertBlockD]; omega) =
        [(b + 7 + k.val, b + 10 + k.val), (b + k.val, b + 7 + k.val)] := by
      fin_cases k <;> rfl
    simpa [dP0, b, Nat.add_assoc, hp] using h
  have hdp1 : (to3GSM n es).2.2.2.getD dP1 [] =
      completeRanking (13 * n + 3 * es.length)
        [(b + k.val, b + 10 + k.val), (b + 10 + k.val, b + 7 + k.val)] := by
    have h := dogs_getD_vert n es u (10 + k.val) hu (by omega)
    have hp : (vertBlockD b)[10 + k.val]'(by simp [vertBlockD]; omega) =
        [(b + k.val, b + 10 + k.val), (b + 10 + k.val, b + 7 + k.val)] := by
      fin_cases k <;> rfl
    simpa [dP1, b, Nat.add_assoc, hp] using h
  by_contra hnot
  push Not at hnot
  obtain ⟨hn3, hn4, hnk⟩ := hnot
  by_cases h0 : ((μ a : ℕ), (ν a : ℕ)) = (b + 7 + k.val, b + 7 + k.val)
  · apply hstab wP1 mQ1 dP0
    have hμa : μ a = mQ0 := Fin.ext (congrArg Prod.fst h0)
    have hνa : ν a = dP0 := Fin.ext (congrArg Prod.snd h0)
    refine ⟨?_, ?_, ?_⟩
    · rw [hwp1]
      apply prefers_head_of_ne
      intro heq
      have hνp : ν wP1 = dP0 := Fin.ext (congrArg Prod.snd heq)
      have := ν.injective (hνp.trans hνa.symm)
      have : wP1.val = a.val := congrArg Fin.val this
      simp [wP1, a, b] at this
    · rw [hmq1]
      apply prefers_of_mem_not_mem (by simp [wP1, dP0])
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 : μ.symm mQ1 = a := Fin.ext h.1
        have h2 : mQ1 = μ a := (μ.symm_apply_eq).mp h1
        rw [hμa] at h2
        have := congrArg Fin.val h2
        simp [mQ1, mQ0, b] at this
      · have h1 : ν (μ.symm mQ1) = dP0 := Fin.ext h.2
        have h2 : μ.symm mQ1 = a := ν.injective (h1.trans hνa.symm)
        have h3 : (μ.symm mQ1 : ℕ) = a.val := congrArg Fin.val h2
        have h4 := h.1
        rw [h3] at h4
        simp [a, b] at h4
    · rw [hdp0]
      have hν0 : ν.symm dP0 = a := (ν.symm_apply_eq).mpr hνa.symm
      rw [hν0, hμa]
      apply prefers_head_of_ne
      intro h
      have := congrArg Prod.fst h
      simp [a, b] at this
  · by_cases h1 : ((μ a : ℕ), (ν a : ℕ)) = (b + 10 + k.val, b + 10 + k.val)
    · apply hstab a mQ0 dP0
      have hμa : μ a = mQ1 := Fin.ext (congrArg Prod.fst h1)
      have hνa : ν a = dP1 := Fin.ext (congrArg Prod.snd h1)
      refine ⟨?_, ?_, ?_⟩
      · rw [hwa, h1]
        apply (prefers_of_mem_mem (by simp [mQ0, dP0]) (by simp)).mpr
        have : ∀ x : ℕ, [(x + 3, x + 3), (x + 4, x + 4), (x + k.val, x + k.val),
            (x + 7 + k.val, x + 7 + k.val), (x + 10 + k.val, x + 10 + k.val)].idxOf
              (x + 7 + k.val, x + 7 + k.val) <
            [(x + 3, x + 3), (x + 4, x + 4), (x + k.val, x + k.val),
            (x + 7 + k.val, x + 7 + k.val), (x + 10 + k.val, x + 10 + k.val)].idxOf
              (x + 10 + k.val, x + 10 + k.val) := by
          intro x
          simp only [List.idxOf_cons_ne _ (show (x + 3, x + 3) ≠ (x + 7 + k.val, x + 7 + k.val) by
            intro h; have := congrArg Prod.fst h; omega),
            List.idxOf_cons_ne _ (show (x + 4, x + 4) ≠ (x + 7 + k.val, x + 7 + k.val) by
            intro h; have := congrArg Prod.fst h; omega),
            List.idxOf_cons_ne _ (show (x + k.val, x + k.val) ≠ (x + 7 + k.val, x + 7 + k.val) by
            intro h; have := congrArg Prod.fst h; omega),
            List.idxOf_cons_self,
            List.idxOf_cons_ne _ (show (x + 3, x + 3) ≠ (x + 10 + k.val, x + 10 + k.val) by
            intro h; have := congrArg Prod.fst h; omega),
            List.idxOf_cons_ne _ (show (x + 4, x + 4) ≠ (x + 10 + k.val, x + 10 + k.val) by
            intro h; have := congrArg Prod.fst h; omega),
            List.idxOf_cons_ne _ (show (x + k.val, x + k.val) ≠ (x + 10 + k.val, x + 10 + k.val) by
            intro h; have := congrArg Prod.fst h; omega),
            List.idxOf_cons_ne _
              (show (x + 7 + k.val, x + 7 + k.val) ≠ (x + 10 + k.val, x + 10 + k.val) by
                intro h; have := congrArg Prod.fst h; omega)]
          omega
        exact this b
      · rw [hmq0]
        apply prefers_head_of_ne
        intro h
        have hμ0 : μ.symm mQ0 = a := Fin.ext (congrArg Prod.fst h)
        have h2 : mQ0 = μ a := (μ.symm_apply_eq).mp hμ0
        rw [hμa] at h2
        have := congrArg Fin.val h2
        simp [mQ0, mQ1, b] at this
      · rw [hdp0]
        apply prefers_of_mem_not_mem (by simp [a, mQ0, b])
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h2 : μ (ν.symm dP0) = mQ1 := Fin.ext h.2
          have h3 : ν.symm dP0 = a := μ.injective (h2.trans hμa.symm)
          have h4 : dP0 = ν a := (ν.symm_apply_eq).mp h3
          rw [hνa] at h4
          have := congrArg Fin.val h4
          simp [dP0, dP1, b] at this
        · have h2 : ν.symm dP0 = a := Fin.ext h.1
          have h3 : dP0 = ν a := (ν.symm_apply_eq).mp h2
          rw [hνa] at h3
          have := congrArg Fin.val h3
          simp [dP0, dP1, b] at this
    · apply hstab a mQ1 dP1
      refine ⟨?_, ?_, ?_⟩
      · rw [hwa]
        apply prefers_of_mem_not_mem (by simp [mQ1, dP1])
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hn3, hn4, hnk, h0, h1⟩
      · rw [hmq1]
        apply prefers_head_of_ne
        intro h
        have h2 : μ.symm mQ1 = a := Fin.ext (congrArg Prod.fst h)
        have h3 : mQ1 = μ a := (μ.symm_apply_eq).mp h2
        have h4 : ν a = dP1 := by
          have hsnd : (ν (μ.symm mQ1) : ℕ) = b + 10 + k.val := congrArg Prod.snd h
          rw [h2] at hsnd
          exact Fin.ext hsnd
        exact h1 (Prod.ext (congrArg Fin.val h3.symm) (congrArg Fin.val h4))
      · rw [hdp1]
        apply prefers_head_of_ne
        intro h
        have h2 : ν.symm dP1 = a := Fin.ext (congrArg Prod.fst h)
        have h3 : dP1 = ν a := (ν.symm_apply_eq).mp h2
        have h4 : μ a = mQ1 := by
          have hsnd : (μ (ν.symm dP1) : ℕ) = b + 10 + k.val := congrArg Prod.snd h
          rw [h2] at hsnd
          exact Fin.ext hsnd
        exact h1 (Prod.ext (congrArg Fin.val h4) (congrArg Fin.val h3.symm))

private theorem colProper_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hf : ThreeDimensionalStableMatchingFeasible (to3GSM n es)) :
    ∃ c : ℕ → Fin 3, ColProper c es := by
  classical
  obtain ⟨μ, ν, hstab⟩ := hf
  have hex : ∀ u (hu : u < n), ∃ k : Fin 3,
      let a : Fin (13 * n + 3 * es.length) := ⟨13 * u + k.val, by have := k.isLt; omega⟩
      ((μ a : ℕ), (ν a : ℕ)) = (13 * u + k.val, 13 * u + k.val) := by
    intro u hu
    by_contra hall
    push Not at hall
    have hlock (k : Fin 3) :
        (μ ⟨13 * u + k.val, by
          change 13 * u + k.val < 13 * n + 3 * es.length; have := k.isLt; omega⟩ : ℕ) =
          13 * u + 3 ∨
        (μ ⟨13 * u + k.val, by
          change 13 * u + k.val < 13 * n + 3 * es.length; have := k.isLt; omega⟩ : ℕ) =
          13 * u + 4 := by
      rcases lock_forces_allowed hstab u hu k with h | h | h
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (congrArg Prod.fst h)
      · exact absurd h (hall k)
    have hinj {k₁ k₂ : Fin 3}
        (h : (μ ⟨13 * u + k₁.val, by
            change 13 * u + k₁.val < 13 * n + 3 * es.length; have := k₁.isLt; omega⟩ : ℕ) =
          (μ ⟨13 * u + k₂.val, by
            change 13 * u + k₂.val < 13 * n + 3 * es.length; have := k₂.isLt; omega⟩ : ℕ)) :
        k₁ = k₂ := by
      have hval : 13 * u + k₁.val = 13 * u + k₂.val :=
        congrArg Fin.val (μ.injective (Fin.ext h))
      exact Fin.ext (by omega)
    rcases hlock 0 with h0 | h0 <;> rcases hlock 1 with h1 | h1 <;> rcases hlock 2 with h2 | h2
    · exact absurd (hinj (h0.trans h1.symm)) (by decide)
    · exact absurd (hinj (h0.trans h1.symm)) (by decide)
    · exact absurd (hinj (h0.trans h2.symm)) (by decide)
    · exact absurd (hinj (h1.trans h2.symm)) (by decide)
    · exact absurd (hinj (h1.trans h2.symm)) (by decide)
    · exact absurd (hinj (h0.trans h2.symm)) (by decide)
    · exact absurd (hinj (h0.trans h1.symm)) (by decide)
    · exact absurd (hinj (h0.trans h1.symm)) (by decide)
  let c : ℕ → Fin 3 := fun u => if hu : u < n then Classical.choose (hex u hu) else 0
  have hcspec (u : ℕ) (hu : u < n) :
      let a : Fin (13 * n + 3 * es.length) := ⟨13 * u + (c u).val, by have := (c u).isLt; omega⟩
      ((μ a : ℕ), (ν a : ℕ)) = (13 * u + (c u).val, 13 * u + (c u).val) := by
    simp only [c, dite_true, hu]
    exact Classical.choose_spec (hex u hu)
  refine ⟨c, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  let u := es[i].1
  let v := es[i].2
  have huv := hb es[i] (List.getElem_mem hi)
  have hu : u < n := huv.1
  have hv : v < n := huv.2
  intro heq
  set k := c u
  have hkv : c v = k := heq.symm
  let au : Fin (13 * n + 3 * es.length) := ⟨13 * u + k.val, by have := k.isLt; omega⟩
  let av : Fin (13 * n + 3 * es.length) := ⟨13 * v + k.val, by have := k.isLt; omega⟩
  let wE : Fin (13 * n + 3 * es.length) := ⟨13 * n + 3 * i + k.val, by have := k.isLt; omega⟩
  have hspecu : ((μ au : ℕ), (ν au : ℕ)) = (13 * u + k.val, 13 * u + k.val) := hcspec u hu
  have hspecv : ((μ av : ℕ), (ν av : ℕ)) = (13 * v + k.val, 13 * v + k.val) := by
    have h := hcspec v hv
    have hav : (⟨13 * v + (c v).val, by have := (c v).isLt; omega⟩ : Fin (13 * n + 3 * es.length)) =
        av := by
      ext; simp [av, hkv]
    simpa only [hav, hkv] using h
  have hνau : ν au = au := Fin.ext (congrArg Prod.snd hspecu)
  have hμau : μ au = au := Fin.ext (congrArg Prod.fst hspecu)
  have hμav : μ av = av := Fin.ext (congrArg Prod.fst hspecv)
  have hνav : ν av = av := Fin.ext (congrArg Prod.snd hspecv)
  apply hstab wE av au
  refine ⟨?_, ?_, ?_⟩
  · rw [women_getD_edge n es i k.val hi k.isLt,
      edgeBlockW_getElem (13 * u) (13 * v) (13 * n + 3 * i) k]
    apply prefers_head_of_ne
    intro h
    have hνw : ν wE = au := Fin.ext (congrArg Prod.snd h)
    have := ν.injective (hνw.trans hνau.symm)
    have : wE.val = au.val := congrArg Fin.val this
    simp [wE, au] at this
    omega
  · rw [men_getD_vert n es v k.val hv (by omega), vertBlockM_getElem_lt3 (13 * v) k]
    have hsym : μ.symm av = av := (μ.symm_apply_eq).mpr hμav.symm
    rw [hsym, hνav]
    apply prefers_basePairs_of_fst_gt
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or, wE]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or, av]; omega
    · exact wE.isLt
    · exact au.isLt
    · exact av.isLt
    · exact av.isLt
    · simp only [wE, av]; omega
  · rw [dogs_getD_vert n es u k.val hu (by omega), vertBlockD_getElem_lt3 (13 * u) k]
    have hsym : ν.symm au = au := (ν.symm_apply_eq).mpr hνau.symm
    rw [hsym, hμau]
    apply prefers_basePairs_of_fst_gt
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or, wE]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or, au]; omega
    · exact wE.isLt
    · exact av.isLt
    · exact au.isLt
    · exact au.isLt
    · simp only [wE, au]; omega

private theorem to3GSM_feasible_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ThreeDimensionalStableMatchingFeasible (to3GSM n es) ↔ ∃ c, ColProper c es :=
  ⟨colProper_of_feasible hb, fun ⟨_, hc⟩ => feasible_of_colProper hb hc⟩

/-! ### Core polynomial-time bit-string primitives -/

private theorem polyIterBits {f : List Bool → List Bool} (hf : IsPolyTime f) (d : ℕ)
    (hd : ∀ s, (f s).length ≤ s.length + d) :
    IsPolyTime fun s => f^[(bitEncode s).length + 1] s :=
  IsPolyTime.iterate hf (3 * d) fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := hd s
    omega

/-! #### Quadratic string repetition (`repeatBits`) -/

private def repeatBits (x : List Bool) : List Bool :=
  match undelimit x with
  | some (s, u) => (List.replicate u.length s).flatten
  | none => []

private theorem repeatBits_delimit (s u : List Bool) :
    repeatBits (delimit s ++ u) = (List.replicate u.length s).flatten := by
  simp [repeatBits, undelimit_delimit]

private def repProg : Fin 6 → TM2.Stmt (fun _ : Fin 5 => Bool) (Fin 6) Bool
  | 0 => FramedCNF.Block.read 0 1 some id 0 1 5
  | 1 => .peek 0 (fun _ o => o.isSome) <| .branch id
      (.pop 0 (fun _ _ => false) <| .goto fun _ => 2)
      (.goto fun _ => 4)
  | 2 => moveB 1 2 some id 2 3
  | 3 => splitB 2 1 3 some id id 3 1
  | 4 => moveB 3 4 some id 4 5
  | 5 => .halt

private theorem repProg_read_none :
    ∀ (x : List Bool) (v : Bool) (S : Fin 5 → List Bool),
      S 0 = x → S 4 = [] → undelimit x = none →
      ∃ v' S', RunLe repProg (x.length + 1) ⟨some 0, v, S⟩ ⟨some 5, v', S'⟩ ∧ S' 4 = []
  | [], v, S, h0, h4, _ => by
    refine ⟨false, S, ⟨1, by simp, Run.single ?_⟩, h4⟩
    simp [repProg, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, h0]
  | false :: _, _, _, _, _, hn => by simp [undelimit] at hn
  | [true], v, S, h0, h4, _ => by
    refine ⟨false, update S 0 [], ⟨1, by simp, Run.single ?_⟩, by simp [h4]⟩
    simp [repProg, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, h0]
  | true :: c' :: xs', v, S, h0, h4, hn => by
    let S₁ := update (update S 0 xs') 1 (c' :: S 1)
    have r₁ : Run repProg 1 ⟨some 0, v, S⟩ ⟨some 0, c', S₁⟩ := by
      apply Run.single
      simp [repProg, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, h0, S₁]
    have hn' : undelimit xs' = none := by simpa [undelimit] using hn
    obtain ⟨v', S', hr, h4'⟩ := repProg_read_none xs' c' S₁
      (by simp [S₁]) (by simp [S₁, h4]) hn'
    exact ⟨v', S', ((r₁.le le_rfl).trans hr).mono (by simp; omega), h4'⟩
termination_by x => x.length

private theorem repProg_loop (s : List Bool) :
    ∀ (u acc : List Bool) (v : Bool) (S : Fin 5 → List Bool),
      S 0 = u → S 1 = s.reverse → S 2 = [] → S 3 = acc → S 4 = [] →
      ∃ v' S', Run repProg (u.length * (2 * s.length + 3) + 1) ⟨some 1, v, S⟩ ⟨some 4, v', S'⟩ ∧
        S' 3 = (List.replicate u.length s.reverse).flatten ++ acc ∧ S' 4 = [] := by
  intro u
  induction u with
  | nil =>
    intro acc v S h0 _ _ h3 h4
    refine ⟨false, S, (Run.single ?_).of_eq (by simp), by simpa using h3, h4⟩
    simp [repProg, TM2.stepAux, h0]
  | cons b u ih =>
    intro acc v S h0 h1 h2 h3 h4
    let S₁ := update S 0 u
    have r₁ : Run repProg 1 ⟨some 1, v, S⟩ ⟨some 2, false, S₁⟩ := by
      apply Run.single
      simp [repProg, TM2.stepAux, h0, S₁]
    obtain ⟨S₂, r₂, hs1, hs2, hs3, hk⟩ := copyB_run (M := repProg)
      (a := (1 : Fin 5)) (b := 3) (t := 2) (da := some) (dt := some)
      (ga := id) (gb := id) (gt := id) (first := 2) (second := 3) (next := 1)
      rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
      s.reverse [] false S₁ (by simp [S₁, h1]) rfl (by simp [S₁, h2, EndsBitBlock])
    obtain ⟨v', S', r₃, h3', h4'⟩ := ih (s.reverse ++ acc) false S₂
      (by rw [hk 0 (by decide) (by decide) (by decide)]; simp [S₁])
      (by rw [hs1]; simp [S₁, h1])
      (by rw [hs2]; simp [S₁, h2])
      (by simpa [S₁, h3] using hs3)
      (by rw [hk 4 (by decide) (by decide) (by decide)]; simp [S₁, h4])
    refine ⟨v', S', ((r₁.trans r₂).trans r₃).of_eq (by
      simp only [List.length_cons, List.length_reverse, Nat.succ_mul]; omega), ?_, h4'⟩
    rw [h3', ← List.append_assoc, List.length_cons, List.replicate_succ', List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil]

private theorem isPolyTime_repeatBits : IsPolyTime repeatBits := by
  let comp : Host.Comp := {
    K := Fin 5, Γ := fun _ => Bool, L := Fin 6, prog := repProg,
    ks := [0, 1, 2, 3, 4], ks_nodup := by decide, mem_ks := by decide }
  apply Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 4)
    (gX := id) (start := 0) (done := 5) (Equiv.refl Bool) repeatBits
    (Polynomial.C 4 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  let S₀ : Fin 5 → List Bool := update (fun _ => []) 0 (x.map id)
  have hS0 : S₀ 0 = x := by simp [S₀]
  have hS1 : S₀ 1 = [] := by simp [S₀]
  have hS2 : S₀ 2 = [] := by simp [S₀]
  have hS3 : S₀ 3 = [] := by simp [S₀]
  have hS4 : S₀ 4 = [] := by simp [S₀]
  cases hu : undelimit x with
  | none =>
    obtain ⟨v', S', hr, h4'⟩ := repProg_read_none x false S₀ hS0 hS4 hu
    refine ⟨v', S', hr.mono ?_, ?_⟩
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      nlinarith
    · simp [repeatBits, hu, h4']
  | some pr =>
    obtain ⟨s, u⟩ := pr
    have hx : x = delimit s ++ u := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    obtain ⟨S₁, r₁, h10, h11, hk1⟩ := FramedCNF.Block.run_delimit (M := repProg)
      (a := (0 : Fin 5)) (b := 1) (d := some) (g := id) (self := 0) (good := 1) (bad := 5)
      rfl (by decide) id (fun _ => rfl) s u false S₀ (by simpa [hS0] using hx)
    obtain ⟨v₂, S₂, r₂, h23, h24⟩ := repProg_loop s u [] false S₁
      h10 (by simpa [hS1] using h11) (by rw [hk1 2 (by decide) (by decide), hS2])
      (by rw [hk1 3 (by decide) (by decide), hS3]) (by rw [hk1 4 (by decide) (by decide), hS4])
    simp only [List.append_nil] at h23
    let y := (List.replicate u.length s.reverse).flatten
    obtain ⟨v₃, S₃, r₃, -, h34, -⟩ := moveB_run (M := repProg)
      (a := (3 : Fin 5)) (b := 4) (d := some) (g := id) (self := 4) (next := 5)
      rfl (by decide) y y [] v₂ S₂ (by simpa [y] using h23) (by simp [IsBitBlock]) rfl
    refine ⟨v₃, S₃, (((r₁.trans r₂).trans r₃).le ?_), ?_⟩
    · have hlen : x.length = 2 * s.length + 1 + u.length := by
        rw [hx, List.length_append, length_delimit]
      have hylen : y.length = u.length * s.length := by
        simp [y]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, hylen]
      nlinarith
    · change S₃ 4 = (repeatBits x).map id
      rw [List.map_id, repeatBits, hu]
      simpa [h24, y, List.reverse_flatten] using h34

private theorem polyRepeat {s u : List Bool → List Bool} (hs : IsPolyTime s) (hu : IsPolyTime u) :
    IsPolyTime fun x => (List.replicate (u x).length (s x)).flatten := by
  have h := (polyPack hs hu).comp isPolyTime_repeatBits
  simpa [Function.comp_def, repeatBits_delimit] using h

/-! #### Binary successor (`incBits`) and constant addition (`addKBits`) -/

private theorem polyIncBits : IsPolyTime incBits := by
  let step : Bool → Bool → Bool × List Bool
    | true, true => (true, [false])
    | true, false => (false, [true])
    | false, b => (false, [b])
  let finish : Bool → List Bool
    | true => [true]
    | false => []
  have hfalse : ∀ l : List Bool, scan step finish false l = l := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => simp [scan, step, ih]
  have heq : scan step finish true = incBits := by
    funext l
    induction l with
    | nil => rfl
    | cons b l ih =>
      cases b
      · simp [scan, step, incBits, hfalse]
      · simpa [scan, step, incBits] using ih
  exact heq ▸ polyScan step finish true

private theorem length_incBits_le (l : List Bool) : (incBits l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [incBits]
  | cons b l ih =>
    cases b
    · simp [incBits]
    · simp [incBits]; omega

private def addKBits (k : ℕ) (l : List Bool) : List Bool := incBits^[k] l

private theorem polyAddKBits (k : ℕ) : IsPolyTime (addKBits k) := by
  induction k with
  | zero => exact ⟨Turing.idComputableInPolyTime _⟩
  | succ k ih =>
    have h : addKBits (k + 1) = incBits ∘ addKBits k := by
      funext l; exact Function.iterate_succ_apply' incBits k l
    rw [h]
    exact ih.comp polyIncBits

private theorem addKBits_encodeNat (k n : ℕ) : addKBits k (encodeNat n) = encodeNat (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [addKBits, Function.iterate_succ_apply', ← addKBits, ih, incBits_encodeNat, Nat.add_assoc]

private theorem length_addKBits_le (k : ℕ) (l : List Bool) :
    (addKBits k l).length ≤ l.length + k := by
  induction k with
  | zero => simp [addKBits]
  | succ k ih =>
    rw [addKBits, Function.iterate_succ_apply', ← addKBits]
    have := length_incBits_le (addKBits k l)
    omega

/-! #### Pair equality (`polyPairEqRaw`) -/

private def pairEqRaw (p q : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

private theorem polyPairEqRaw :
    IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
  IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem anyF_pairEqRaw_bitEncode (p : ℕ × ℕ) (pref : List (ℕ × ℕ)) :
    anyF pairEqRaw (bitEncode p) (bitEncode pref) = pref.contains p := by
  rw [anyF_decode (bitDecode_bitEncode pref) (Q := fun q => decide (p = q))]
  · rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, decide_eq_true_eq, List.contains_iff_mem]
    exact ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩
  · intro b a hba
    obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hba
    have ha1 : decodeNat u = a.1 := Option.some.inj hu
    have ha2 : decodeNat v = a.2 := Option.some.inj hv
    have hp : bitEncode p = delimit (encodeNat p.1) ++ encodeNat p.2 := rfl
    rw [pairEqRaw, hp, firstFrame_delimit, firstFrame_delimit, afterFrame_delimit,
      afterFrame_delimit, decode_encodeNat, decode_encodeNat, ha1, ha2]
    rw [Bool.eq_iff_iff]
    simp [Prod.ext_iff]

/-! #### Reversing a framed list (`revFrames`) -/

private def revStep (s : List Bool) : List Bool :=
  let todo := firstFrame s
  let acc := afterFrame s
  if todo.isEmpty then s
  else delimit (afterFrame todo) ++ (delimit (firstFrame todo) ++ acc)

private theorem length_revStep (s : List Bool) : (revStep s).length ≤ s.length + 2 := by
  have h1 := length_frames s
  have h2 := length_frames (firstFrame s)
  simp only [revStep]
  split
  · omega
  · simp only [List.length_append, length_delimit]; omega

private theorem polyRevStep : IsPolyTime revStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyIte (hF.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩
    (polyPack (hF.comp hA) (polyPack (hF.comp hF) hA))

private theorem revStep_iterate :
    ∀ (k : ℕ) (ps qs : List (List Bool)), ps.length ≤ k →
      revStep^[k] (delimit (ps.map delimit).flatten ++ (qs.map delimit).flatten) =
        delimit [] ++ ((ps.reverse ++ qs).map delimit).flatten := by
  intro k
  induction k with
  | zero =>
    intro ps qs h
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp
  | succ k ih =>
    intro ps qs h
    cases ps with
    | nil =>
      have hfix : revStep (delimit [] ++ (qs.map delimit).flatten) =
          delimit [] ++ (qs.map delimit).flatten := by simp [revStep]
      simp only [List.map_nil, List.flatten_nil, List.reverse_nil, List.nil_append]
      exact Function.iterate_fixed hfix _
    | cons p ps =>
      rw [Function.iterate_succ_apply]
      have hne : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by
        cases p <;> simp [delimit]
      have hs : revStep (delimit ((p :: ps).map delimit).flatten ++ (qs.map delimit).flatten) =
          delimit (ps.map delimit).flatten ++ ((p :: qs).map delimit).flatten := by
        simp [revStep, hne]
      rw [hs, ih ps (p :: qs) (by simp at h; omega)]
      simp [List.reverse_cons, List.append_assoc]

private def revFrames (x : List Bool) : List Bool :=
  afterFrame (revStep^[(bitEncode (delimit x)).length + 1] (delimit x))

private theorem polyRevFrames : IsPolyTime revFrames :=
  (polyDelimit.comp (polyIterBits polyRevStep 2 length_revStep)).comp polyAfterFrame

private theorem revFrames_frames (ps : List (List Bool)) :
    revFrames (ps.map delimit).flatten = (ps.reverse.map delimit).flatten := by
  unfold revFrames
  have hlen : ps.length ≤ (bitEncode (delimit (ps.map delimit).flatten)).length + 1 := by
    have := blocks_length_le (fuel := ((ps.map delimit).flatten).length)
      (undelimitBlocks_flatten_delimit ps)
    rw [length_bitEncode_bits, length_delimit]
    omega
  have h := revStep_iterate ((bitEncode (delimit (ps.map delimit).flatten)).length + 1) ps [] hlen
  simp only [List.map_nil, List.flatten_nil, List.append_nil] at h
  rw [h, afterFrame_delimit]

/-! #### Converting a list of framed unary numbers to canonical binary (`unaryListToBin`) -/

private def stU (act : Bool) (todo curU curB acc : List Bool) : List Bool :=
  delimit [act] ++ (delimit todo ++ (delimit curU ++ (delimit curB ++ acc)))

private def stepU (s : List Bool) : List Bool :=
  let act := (firstFrame s).headD false
  let s1 := afterFrame s
  let todo := firstFrame s1
  let s2 := afterFrame s1
  let curU := firstFrame s2
  let s3 := afterFrame s2
  let curB := firstFrame s3
  let acc := afterFrame s3
  if act then
    if curU.isEmpty then stU false todo [] [] (acc ++ delimit curB)
    else stU true todo curU.tail (incBits curB) acc
  else
    if todo.isEmpty then stU false todo curU curB acc
    else stU true (afterFrame todo) (firstFrame todo) [] acc

private theorem length_stepU (s : List Bool) : (stepU s).length ≤ s.length + 7 := by
  have h0 := length_frames s
  have h1 := length_frames (afterFrame s)
  have h2 := length_frames (afterFrame (afterFrame s))
  have h3 := length_frames (afterFrame (afterFrame (afterFrame s)))
  have htodo := length_frames (firstFrame (afterFrame s))
  have hinc := length_incBits_le (firstFrame (afterFrame (afterFrame (afterFrame s))))
  simp only [stepU, stU]
  split
  · split
    · simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]; omega
    · rename_i hne
      have hpos : 0 < (firstFrame (afterFrame (afterFrame s))).length := by
        cases hc : firstFrame (afterFrame (afterFrame s)) with
        | nil => simp [hc] at hne
        | cons _ _ => simp
      simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
        List.length_tail]
      omega
  · split
    · simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]; omega
    · simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]; omega

private theorem polyStepU : IsPolyTime stepU := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hact := polyHead hF
  have hs1 := hA
  have htodo := hs1.comp hF
  have hs2 := hs1.comp hA
  have hcurU := hs2.comp hF
  have hs3 := hs2.comp hA
  have hcurB := hs3.comp hF
  have hacc := hs3.comp hA
  have hpack {a t u b c : List Bool → List Bool}
      (ha : IsPolyTime a) (ht : IsPolyTime t) (hu : IsPolyTime u) (hb : IsPolyTime b)
      (hc : IsPolyTime c) :
      IsPolyTime fun s =>
        delimit (a s) ++ (delimit (t s) ++ (delimit (u s) ++ (delimit (b s) ++ c s))) :=
    polyPack ha (polyPack ht (polyPack hu (polyPack hb hc)))
  exact polyIte hact
    (polyIte (hcurU.comp polyIsEmpty)
      (hpack (polyConst [false]) htodo (polyConst []) (polyConst [])
        (polyAppend hacc (hcurB.comp polyDelimit)))
      (hpack (polyConst [true]) htodo (hcurU.comp polyTail) (hcurB.comp polyIncBits) hacc))
    (polyIte (htodo.comp polyIsEmpty)
      (hpack (polyConst [false]) htodo hcurU hcurB hacc)
      (hpack (polyConst [true]) (htodo.comp hA) (htodo.comp hF) (polyConst []) hacc))

private theorem stepU_st (act : Bool) (todo curU curB acc : List Bool) :
    stepU (stU act todo curU curB acc) =
      if act then
        if curU.isEmpty then stU false todo [] [] (acc ++ delimit curB)
        else stU true todo curU.tail (incBits curB) acc
      else
        if todo.isEmpty then stU false todo curU curB acc
        else stU true (afterFrame todo) (firstFrame todo) [] acc := by
  simp [stepU, stU]

private theorem stepU_count :
    ∀ (m n : ℕ) (todo acc : List Bool),
      stepU^[m + 1] (stU true todo (List.replicate m true) (encodeNat n) acc) =
        stU false todo [] [] (acc ++ delimit (encodeNat (n + m))) := by
  intro m
  induction m with
  | zero =>
    intro n todo acc
    simp [stepU_st]
  | succ m ih =>
    intro n todo acc
    rw [show m + 1 + 1 = (m + 1) + 1 by omega, Function.iterate_succ_apply, stepU_st]
    simp only [ite_true, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      List.tail_cons, incBits_encodeNat]
    rw [ih (n + 1) todo acc]
    congr 4
    omega

private theorem stepU_list :
    ∀ (as : List ℕ) (k : ℕ) (acc : List Bool), (as.map (· + 2)).sum ≤ k →
      stepU^[k] (stU false ((as.map fun a => delimit (List.replicate a true)).flatten) [] [] acc) =
        stU false [] [] [] (acc ++ bitEncode as) := by
  intro as
  induction as with
  | nil =>
    intro k acc _
    have hfix : stepU (stU false [] [] [] acc) = stU false [] [] [] acc := by simp [stepU_st]
    have hnil : bitEncode ([] : List ℕ) = [] := rfl
    simp only [List.map_nil, List.flatten_nil, hnil, List.append_nil]
    exact Function.iterate_fixed hfix k
  | cons a as ih =>
    intro k acc hk
    simp only [List.map_cons, List.sum_cons] at hk
    have hk' : k = (k - (a + 2)) + (a + 1) + 1 := by omega
    rw [hk', Function.iterate_add_apply, Function.iterate_add_apply]
    have hne : (delimit (List.replicate a true) ++
        (as.map fun x => delimit (List.replicate x true)).flatten).isEmpty = false := by
      cases a with
      | zero => rfl
      | succ a => simp [List.replicate_succ, delimit]
    have h0 : encodeNat 0 = [] := rfl
    have h1 : stepU^[1]
        (stU false (((a :: as).map fun x => delimit (List.replicate x true)).flatten) [] [] acc) =
        stU true ((as.map fun x => delimit (List.replicate x true)).flatten)
          (List.replicate a true) (encodeNat 0) acc := by
      rw [Function.iterate_one, stepU_st]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.flatten_cons, hne,
        firstFrame_delimit, afterFrame_delimit, h0]
    rw [h1, stepU_count a 0, Nat.zero_add]
    rw [ih (k - (a + 2)) (acc ++ delimit (encodeNat a)) (by omega)]
    have hcons : bitEncode (a :: as) = delimit (encodeNat a) ++ bitEncode as := rfl
    rw [hcons, List.append_assoc]

private def unaryListToBin (x : List Bool) : List Bool :=
  let init := stU false x [] [] []
  afterFrame (afterFrame (afterFrame (afterFrame (stepU^[(bitEncode init).length + 1] init))))

private theorem polyUnaryListToBin : IsPolyTime unaryListToBin := by
  have hinit : IsPolyTime fun x => stU false x [] [] [] :=
    polyPack (polyConst [false])
      (polyPack ⟨Turing.idComputableInPolyTime _⟩
        (polyPack (polyConst []) (polyPack (polyConst []) (polyConst []))))
  exact (hinit.comp (polyIterBits polyStepU 7 length_stepU)).comp
    (((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame)

private theorem sum_unary_le_len (as : List ℕ) :
    (as.map (· + 2)).sum ≤
      2 * ((as.map fun a => delimit (List.replicate a true)).flatten).length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
      length_delimit, List.length_replicate] at ih ⊢
    omega

private theorem unaryListToBin_eq (as : List ℕ) :
    unaryListToBin ((as.map fun a => delimit (List.replicate a true)).flatten) = bitEncode as := by
  dsimp only [unaryListToBin]
  rw [stepU_list as]
  · simp [stU]
  · have hs := sum_unary_le_len as
    rw [length_bitEncode_bits]
    simp only [stU, List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega

private def unaryToBin (u : List Bool) : List Bool :=
  firstFrame (unaryListToBin (delimit u))

private theorem polyUnaryToBin : IsPolyTime unaryToBin :=
  (polyDelimit.comp polyUnaryListToBin).comp polyFirstFrame

private theorem unaryToBin_replicate (n : ℕ) :
    unaryToBin (List.replicate n true) = encodeNat n := by
  have h := unaryListToBin_eq [n]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] at h
  have henc : bitEncode [n] = delimit (encodeNat n) ++ [] := rfl
  rw [unaryToBin, h, henc, firstFrame_delimit]

/-! ### Extracting counts and edge coordinates from `encodeE` -/

private theorem bitEncode_list_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change delimit (bitEncode a) ++ bitEncode (xs ++ ys) =
      (delimit (bitEncode a) ++ bitEncode xs) ++ bitEncode ys
    rw [ih, List.append_assoc]

private def extractNStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [true])
  | true, false => (false, [])
  | false, _ => (false, [])

private def extractN : List Bool → List Bool := scan extractNStep (fun _ => []) true

private theorem polyExtractN : IsPolyTime extractN := polyScan _ _ _

private theorem extractN_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    extractN (encodeE n es) = List.replicate n true := by
  have hfalse (r : List Bool) : scan extractNStep (fun _ => []) false r = [] := by
    induction r with
    | nil => rfl
    | cons _ _ ih => simpa [scan, extractNStep] using ih
  unfold extractN encodeE
  induction n with
  | zero => simpa [scan, extractNStep] using hfalse _
  | succ n ih => simpa [List.replicate_succ, scan, extractNStep] using ih

private def extractMStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [])
  | 1, false => (2, [])
  | 2, true => (2, [])
  | 2, false => (1, [true])

private def extractM : List Bool → List Bool := scan extractMStep (fun _ => []) 0

private theorem polyExtractM : IsPolyTime extractM := polyScan _ _ _

private theorem scan_skip_unary (q q' : Fin 3) (out : List Bool)
    (ht : extractMStep q true = (q, [])) (hf : extractMStep q false = (q', out))
    (k : ℕ) (r : List Bool) :
    scan extractMStep (fun _ => []) q (List.replicate k true ++ false :: r) =
      out ++ scan extractMStep (fun _ => []) q' r := by
  induction k with
  | zero => simp [scan, hf]
  | succ k ih => simpa [List.replicate_succ, scan, ht] using ih

private theorem extractM_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    extractM (encodeE n es) = List.replicate es.length true := by
  unfold extractM encodeE
  rw [scan_skip_unary 0 1 [] rfl rfl n, List.nil_append]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_cons, List.replicate_succ, List.append_assoc,
      List.cons_append, List.nil_append]
    rw [scan_skip_unary 1 2 [] rfl rfl e.1, List.nil_append,
      scan_skip_unary 2 1 [true] rfl rfl e.2, List.singleton_append, ih]

private def scaleUnary (k : ℕ) : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), List.replicate k true)) (fun _ => []) ()

private theorem polyScaleUnary (k : ℕ) : IsPolyTime (scaleUnary k) := polyScan _ _ _

private theorem scaleUnary_replicate (k m : ℕ) :
    scaleUnary k (List.replicate m true) = List.replicate (k * m) true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, scaleUnary, scan, ← scaleUnary, ih, ← List.replicate_add,
      Nat.mul_succ, Nat.add_comm]

private def extractN13 (x : List Bool) : List Bool := scaleUnary 13 (extractN x)
private def extractM3 (x : List Bool) : List Bool := scaleUnary 3 (extractM x)
private def extractTotN (x : List Bool) : List Bool := extractN13 x ++ extractM3 x

private theorem polyExtractN13 : IsPolyTime extractN13 := polyExtractN.comp (polyScaleUnary 13)
private theorem polyExtractM3 : IsPolyTime extractM3 := polyExtractM.comp (polyScaleUnary 3)
private theorem polyExtractTotN : IsPolyTime extractTotN := polyAppend polyExtractN13 polyExtractM3

private theorem extractN13_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    extractN13 (encodeE n es) = List.replicate (13 * n) true := by
  rw [extractN13, extractN_encodeE, scaleUnary_replicate]

private theorem extractM3_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    extractM3 (encodeE n es) = List.replicate (3 * es.length) true := by
  rw [extractM3, extractM_encodeE, scaleUnary_replicate]

private theorem extractTotN_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    extractTotN (encodeE n es) = List.replicate (13 * n + 3 * es.length) true := by
  rw [extractTotN, extractN13_encodeE, extractM3_encodeE, List.replicate_add]

private def edgeEmptyPrefs (x : List Bool) : List Bool :=
  scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) () (extractM3 x)

private theorem polyEdgeEmptyPrefs : IsPolyTime edgeEmptyPrefs :=
  polyExtractM3.comp (polyScan _ _ _)

private theorem edgeEmptyPrefs_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeEmptyPrefs (encodeE n es) =
      bitEncode (List.replicate (3 * es.length) ([] : List (ℕ × ℕ))) := by
  rw [edgeEmptyPrefs, extractM3_encodeE]
  generalize 3 * es.length = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, scan, ih]
    rfl

private def edges13Step : Bool → Bool → Bool × List Bool
  | false, true => (false, [])
  | false, false => (true, [])
  | true, true => (true, List.replicate 26 true)
  | true, false => (true, [false])

private def extractEdges13U : List Bool → List Bool := scan edges13Step (fun _ => []) false

private theorem polyExtractEdges13U : IsPolyTime extractEdges13U := polyScan _ _ _

private theorem edges13_one (u : ℕ) (r : List Bool) :
    scan edges13Step (fun _ => []) true (List.replicate u true ++ false :: r) =
      delimit (List.replicate (13 * u) true) ++ scan edges13Step (fun _ => []) true r := by
  have hdel (k : ℕ) : delimit (List.replicate k true) = List.replicate (2 * k) true ++ [false] := by
    rw [DenseSAT.ToBinary.delimit_replicate]
    change (List.replicate k (List.replicate 2 true)).flatten ++ [false] = _
    rw [List.flatten_replicate_replicate, Nat.mul_comm]
  rw [hdel]
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [List.replicate_succ, List.cons_append, scan]
    simp only [edges13Step, ih]
    rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add]
    have hmul : 26 + 2 * (13 * u) = 2 * (13 * (u + 1)) := by omega
    rw [hmul]

private theorem extractEdges13U_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    extractEdges13U (encodeE n es) =
      ((es.flatMap fun e => [13 * e.1, 13 * e.2]).map
        fun k => delimit (List.replicate k true)).flatten := by
  have hskip (k : ℕ) (r : List Bool) :
      scan edges13Step (fun _ => []) false (List.replicate k true ++ false :: r) =
        scan edges13Step (fun _ => []) true r := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, scan, edges13Step] using ih
  unfold extractEdges13U encodeE
  rw [hskip]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    rw [edges13_one, edges13_one, ih]

/-! ### Building `List.range N` and `basePairs N` in polynomial time -/

private def stR (todoU pads cur acc : List Bool) : List Bool :=
  delimit todoU ++ (delimit pads ++ (delimit cur ++ acc))

private def stepR (s : List Bool) : List Bool :=
  let todoU := firstFrame s
  let s1 := afterFrame s
  let pads := firstFrame s1
  let s2 := afterFrame s1
  let cur := firstFrame s2
  let acc := afterFrame s2
  if todoU.isEmpty || pads.isEmpty || !decide (cur.length ≤ (firstFrame pads).length) then s
  else stR todoU.tail (afterFrame pads) (incBits cur) (delimit cur ++ acc)

private theorem length_stepR (s : List Bool) : (stepR s).length ≤ s.length + 6 := by
  have h0 := length_frames s
  have h1 := length_frames (afterFrame s)
  have h2 := length_frames (afterFrame (afterFrame s))
  have hp := length_frames (firstFrame (afterFrame s))
  have hinc := length_incBits_le (firstFrame (afterFrame (afterFrame s)))
  simp only [stepR]
  split
  · omega
  · rename_i hcond
    have hle : (firstFrame (afterFrame (afterFrame s))).length ≤
        (firstFrame (firstFrame (afterFrame s))).length := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
        not_not] at hcond
      exact hcond.2
    simp only [stR, List.length_append, length_delimit, List.length_tail]
    omega

private theorem polyStepR : IsPolyTime stepR := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have htodo := hF
  have hs1 := hA
  have hpads := hs1.comp hF
  have hs2 := hs1.comp hA
  have hcur := hs2.comp hF
  have hacc := hs2.comp hA
  have hcond := IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or (htodo.comp polyIsEmpty) (hpads.comp polyIsEmpty))
    (polyNotB ((polyPair (hpads.comp hF) hcur).comp polyLengthLe))
  exact polyIte hcond ⟨Turing.idComputableInPolyTime _⟩
    (polyPack (htodo.comp polyTail)
      (polyPack (hpads.comp hA)
        (polyPack (hcur.comp polyIncBits) (polyAppend (hcur.comp polyDelimit) hacc))))

private theorem stepR_st (todoU pads cur acc : List Bool) :
    stepR (stR todoU pads cur acc) =
      if todoU.isEmpty || pads.isEmpty || !decide (cur.length ≤ (firstFrame pads).length) then
        stR todoU pads cur acc
      else stR todoU.tail (afterFrame pads) (incBits cur) (delimit cur ++ acc) := by
  simp [stepR, stR]

private theorem stepR_iterate (N : ℕ) :
    ∀ (m k c : ℕ) (acc : List Bool), m ≤ k → c + m ≤ N →
      stepR^[k] (stR (List.replicate m true)
        (List.replicate m (delimit (List.replicate N true))).flatten (encodeNat c) acc) =
        stR [] [] (encodeNat (c + m))
          ((((List.range m).map (c + ·)).reverse.map (fun x => delimit (encodeNat x))).flatten
            ++ acc) := by
  intro m
  induction m with
  | zero =>
    intro k c acc _ _
    have hfix : stepR (stR [] [] (encodeNat c) acc) = stR [] [] (encodeNat c) acc := by
      simp [stepR_st]
    simp only [List.replicate_zero, List.flatten_nil, Nat.add_zero, List.range_zero, List.map_nil,
      List.reverse_nil, List.nil_append]
    exact Function.iterate_fixed hfix k
  | succ m ih =>
    intro k c acc hmk hcN
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, stepR_st]
      have hne : (delimit (List.replicate N true) ++
          (List.replicate m (delimit (List.replicate N true))).flatten).isEmpty = false := by
        cases N with
        | zero => rfl
        | succ N => simp [List.replicate_succ, delimit]
      have hle : (encodeNat c).length ≤ (List.replicate N true).length := by
        rw [BinaryNatEncoding.length_encodeNat, List.length_replicate]
        exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
      simp only [List.replicate_succ, List.flatten_cons, List.isEmpty_cons, hne,
        firstFrame_delimit, afterFrame_delimit, hle, decide_true, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, incBits_encodeNat]
      rw [ih k (c + 1) (delimit (encodeNat c) ++ acc) (by omega) (by omega)]
      congr 1
      · congr 1; omega
      · rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
          List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.append_assoc, Nat.add_zero]
        have hfun : (fun x => c + 1 + x) = (c + ·) ∘ Nat.succ := by
          funext x; simp only [Function.comp_apply, Nat.succ_eq_add_one]; omega
        rw [hfun, Nat.add_zero]

private def rangeRevBits (u : List Bool) : List Bool :=
  let pads := (List.replicate u.length (delimit u)).flatten
  let init := stR u pads [] []
  afterFrame (afterFrame (afterFrame (stepR^[(bitEncode init).length + 1] init)))

private theorem polyRangeRevBits : IsPolyTime rangeRevBits := by
  have hid : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime _⟩
  have hpads : IsPolyTime fun u => (List.replicate u.length (delimit u)).flatten :=
    polyRepeat polyDelimit hid
  have hinit : IsPolyTime fun u => stR u (List.replicate u.length (delimit u)).flatten [] [] :=
    polyPack hid (polyPack hpads (polyPack (polyConst []) (polyConst [])))
  exact (hinit.comp (polyIterBits polyStepR 6 length_stepR)).comp
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)

private theorem rangeRevBits_replicate (N : ℕ) :
    rangeRevBits (List.replicate N true) = bitEncode (List.range N).reverse := by
  dsimp only [rangeRevBits]
  rw [List.length_replicate]
  let init := stR (List.replicate N true)
    (List.replicate N (delimit (List.replicate N true))).flatten (encodeNat 0) []
  change afterFrame (afterFrame (afterFrame (stepR^[(bitEncode init).length + 1] init))) = _
  rw [show init = stR (List.replicate N true)
      (List.replicate N (delimit (List.replicate N true))).flatten (encodeNat 0) [] from rfl,
    stepR_iterate N N _ 0 [] (by
      rw [length_bitEncode_bits]
      simp only [stR, List.length_append, length_delimit, List.length_replicate]
      omega) (by omega)]
  simp only [stR, afterFrame_delimit, List.append_nil, Nat.zero_add]
  have hmap : (List.range N).map (fun x => x) = List.range N := List.map_id _
  rw [hmap]
  change (((List.range N).reverse.map fun x => delimit (encodeNat x)).flatten) =
    (((List.range N).reverse.map bitEncode).map delimit).flatten
  simp [List.map_map, Function.comp_def]

private def rangeFwdBits (u : List Bool) : List Bool := revFrames (rangeRevBits u)

private theorem polyRangeFwdBits : IsPolyTime rangeFwdBits :=
  polyRangeRevBits.comp polyRevFrames

private theorem rangeFwdBits_replicate (N : ℕ) :
    rangeFwdBits (List.replicate N true) = bitEncode (List.range N) := by
  rw [rangeFwdBits, rangeRevBits_replicate]
  have h := revFrames_frames ((List.range N).reverse.map encodeNat)
  rw [← List.map_reverse, List.reverse_reverse] at h
  exact h

/-! #### Cartesian product `basePairsBits` -/

private def stP (act : Bool) (as copiesB pads curA curBs acc : List Bool) : List Bool :=
  delimit [act] ++ (delimit as ++ (delimit copiesB ++ (delimit pads ++
    (delimit curA ++ (delimit curBs ++ acc)))))

private def stepP (s : List Bool) : List Bool :=
  let act := (firstFrame s).headD false
  let s1 := afterFrame s
  let as := firstFrame s1
  let s2 := afterFrame s1
  let copiesB := firstFrame s2
  let s3 := afterFrame s2
  let pads := firstFrame s3
  let s4 := afterFrame s3
  let curA := firstFrame s4
  let s5 := afterFrame s4
  let curBs := firstFrame s5
  let acc := afterFrame s5
  if act then
    if curBs.isEmpty then stP false as copiesB pads [] [] acc
    else if pads.isEmpty || !decide (curA.length ≤ (firstFrame pads).length) then s
    else
      let b := firstFrame curBs
      stP true as copiesB (afterFrame pads) curA (afterFrame curBs)
        (acc ++ delimit (delimit curA ++ b))
  else
    if as.isEmpty || copiesB.isEmpty then s
    else stP true (afterFrame as) (afterFrame copiesB) pads (firstFrame as) (firstFrame copiesB) acc

private theorem length_stepP (s : List Bool) : (stepP s).length ≤ s.length + 12 := by
  have h0 := length_frames s
  have h1 := length_frames (afterFrame s)
  have h2 := length_frames (afterFrame (afterFrame s))
  have h3 := length_frames (afterFrame (afterFrame (afterFrame s)))
  have h4 := length_frames (afterFrame (afterFrame (afterFrame (afterFrame s))))
  have h5 := length_frames (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))
  have has := length_frames (firstFrame (afterFrame s))
  have hcb := length_frames (firstFrame (afterFrame (afterFrame s)))
  have hpd := length_frames (firstFrame (afterFrame (afterFrame (afterFrame s))))
  have hcs :=
    length_frames (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))))
  simp only [stepP]
  split
  · split
    · simp only [stP, List.length_append, length_delimit, List.length_cons, List.length_nil]; omega
    · split
      · omega
      · rename_i hcond
        have hle : (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))).length ≤
            (firstFrame (firstFrame (afterFrame (afterFrame (afterFrame s))))).length := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
            not_not] at hcond
          exact hcond.2
        simp only [stP, List.length_append, length_delimit, List.length_cons, List.length_nil]
        omega
  · split
    · omega
    · simp only [stP, List.length_append, length_delimit, List.length_cons, List.length_nil]; omega

private theorem polyStepP : IsPolyTime stepP := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hact := polyHead hF
  have hs1 := hA
  have has := hs1.comp hF
  have hs2 := hs1.comp hA
  have hcb := hs2.comp hF
  have hs3 := hs2.comp hA
  have hpd := hs3.comp hF
  have hs4 := hs3.comp hA
  have hca := hs4.comp hF
  have hs5 := hs4.comp hA
  have hcs := hs5.comp hF
  have hacc := hs5.comp hA
  have hpack {a1 a2 a3 a4 a5 a6 a7 : List Bool → List Bool}
      (h1 : IsPolyTime a1) (h2 : IsPolyTime a2) (h3 : IsPolyTime a3) (h4 : IsPolyTime a4)
      (h5 : IsPolyTime a5) (h6 : IsPolyTime a6) (h7 : IsPolyTime a7) :
      IsPolyTime fun s =>
        delimit (a1 s) ++ (delimit (a2 s) ++ (delimit (a3 s) ++ (delimit (a4 s) ++
          (delimit (a5 s) ++ (delimit (a6 s) ++ a7 s))))) :=
    polyPack h1 (polyPack h2 (polyPack h3 (polyPack h4 (polyPack h5 (polyPack h6 h7)))))
  have hid : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime _⟩
  exact polyIte hact
    (polyIte (hcs.comp polyIsEmpty)
      (hpack (polyConst [false]) has hcb hpd (polyConst []) (polyConst []) hacc)
      (polyIte
        (IsPolyTime.combine Bool.or (hpd.comp polyIsEmpty)
          (polyNotB ((polyPair (hpd.comp hF) hca).comp polyLengthLe)))
        hid
        (hpack (polyConst [true]) has hcb (hpd.comp hA) hca (hcs.comp hA)
          (polyAppend hacc ((polyPack hca (hcs.comp hF)).comp polyDelimit)))))
    (polyIte (IsPolyTime.combine Bool.or (has.comp polyIsEmpty) (hcb.comp polyIsEmpty))
      hid
      (hpack (polyConst [true]) (has.comp hA) (hcb.comp hA) hpd (has.comp hF) (hcb.comp hF) hacc))

private theorem stepP_st (act : Bool) (as copiesB pads curA curBs acc : List Bool) :
    stepP (stP act as copiesB pads curA curBs acc) =
      if act then
        if curBs.isEmpty then stP false as copiesB pads [] [] acc
        else if pads.isEmpty || !decide (curA.length ≤ (firstFrame pads).length) then
          stP act as copiesB pads curA curBs acc
        else
          let b := firstFrame curBs
          stP true as copiesB (afterFrame pads) curA (afterFrame curBs)
            (acc ++ delimit (delimit curA ++ b))
      else
        if as.isEmpty || copiesB.isEmpty then stP act as copiesB pads curA curBs acc
        else stP true (afterFrame as) (afterFrame copiesB) pads (firstFrame as)
          (firstFrame copiesB) acc := by
  simp [stepP, stP]

private theorem stepP_inner (N a : ℕ) (ha : a < N) :
    ∀ (bs : List ℕ) (as copiesB padsRest acc : List Bool),
      stepP^[bs.length + 1]
        (stP true as copiesB
          ((List.replicate bs.length (delimit (List.replicate N true))).flatten ++ padsRest)
          (encodeNat a) (bitEncode bs) acc) =
        stP false as copiesB padsRest [] [] (acc ++ bitEncode (bs.map (a, ·))) := by
  intro bs
  induction bs with
  | nil =>
    intro as copiesB padsRest acc
    have hnil1 : bitEncode ([] : List ℕ) = [] := rfl
    have hnil2 : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
    simp [stepP_st, hnil1, hnil2]
  | cons b bs ih =>
    intro as copiesB padsRest acc
    rw [List.length_cons, show bs.length + 1 + 1 = (bs.length + 1) + 1 by omega,
      Function.iterate_succ_apply, stepP_st]
    have hneB : (bitEncode (b :: bs)).isEmpty = false := by
      change (delimit (encodeNat b) ++ bitEncode bs).isEmpty = false
      cases encodeNat b <;> simp [delimit]
    have hneP : (delimit (List.replicate N true) ++
        ((List.replicate bs.length (delimit (List.replicate N true))).flatten ++ padsRest)).isEmpty
        = false := by
      cases N with
      | zero => rfl
      | succ N => simp [List.replicate_succ, delimit]
    have hle : (encodeNat a).length ≤ (List.replicate N true).length := by
      rw [BinaryNatEncoding.length_encodeNat, List.length_replicate]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    have hbf : firstFrame (bitEncode (b :: bs)) = encodeNat b := by
      change firstFrame (delimit (encodeNat b) ++ bitEncode bs) = _
      exact firstFrame_delimit _ _
    have hba : afterFrame (bitEncode (b :: bs)) = bitEncode bs := by
      change afterFrame (delimit (encodeNat b) ++ bitEncode bs) = _
      exact afterFrame_delimit _ _
    simp only [↓reduceIte, hneB, Bool.false_eq_true, List.replicate_succ,
      List.flatten_cons, List.append_assoc, hneP, firstFrame_delimit, afterFrame_delimit,
      hle, decide_true, Bool.not_true, Bool.false_or, hbf, hba]
    rw [ih as copiesB padsRest (acc ++ delimit (delimit (encodeNat a) ++ encodeNat b))]
    have hpair : bitEncode ((a, b) :: bs.map (a, ·)) =
        delimit (delimit (encodeNat a) ++ encodeNat b) ++ bitEncode (bs.map (a, ·)) := rfl
    rw [List.map_cons, hpair, List.append_assoc]

private theorem stepP_outer (N : ℕ) (bs : List ℕ) :
    ∀ (as : List ℕ) (k : ℕ) (acc : List Bool),
      (∀ a ∈ as, a < N) → as.length * (bs.length + 2) ≤ k →
      stepP^[k]
        (stP false (bitEncode as)
          (List.replicate as.length (delimit (bitEncode bs))).flatten
          (List.replicate (as.length * bs.length) (delimit (List.replicate N true))).flatten
          [] [] acc) =
        stP false [] [] [] [] [] (acc ++ bitEncode (List.product as bs)) := by
  intro as
  induction as with
  | nil =>
    intro k acc _ _
    have hnil1 : bitEncode ([] : List ℕ) = [] := rfl
    have hnil2 : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
    have hfix : stepP (stP false [] [] [] [] [] acc) = stP false [] [] [] [] [] acc := by
      simp [stepP_st]
    simp only [hnil1, List.length_nil, List.replicate_zero, List.flatten_nil, Nat.zero_mul,
      List.product, List.flatMap_nil, hnil2, List.append_nil]
    exact Function.iterate_fixed hfix k
  | cons a as ih =>
    intro k acc ha hk
    simp only [List.length_cons, Nat.succ_mul] at hk
    have hk' : k = (k - (bs.length + 2)) + (bs.length + 1) + 1 := by omega
    rw [hk', Function.iterate_add_apply, Function.iterate_add_apply]
    have hneA : (bitEncode (a :: as)).isEmpty = false := by
      change (delimit (encodeNat a) ++ bitEncode as).isEmpty = false
      cases encodeNat a <;> simp [delimit]
    have hneC : (delimit (bitEncode bs) ++
        (List.replicate as.length (delimit (bitEncode bs))).flatten).isEmpty = false := by
      cases bitEncode bs <;> simp [delimit]
    have haf : firstFrame (bitEncode (a :: as)) = encodeNat a := by
      change firstFrame (delimit (encodeNat a) ++ bitEncode as) = _
      exact firstFrame_delimit _ _
    have haa : afterFrame (bitEncode (a :: as)) = bitEncode as := by
      change afterFrame (delimit (encodeNat a) ++ bitEncode as) = _
      exact afterFrame_delimit _ _
    have h1 : stepP^[1]
        (stP false (bitEncode (a :: as))
          (List.replicate (a :: as).length (delimit (bitEncode bs))).flatten
          (List.replicate ((a :: as).length * bs.length) (delimit (List.replicate N true))).flatten
          [] [] acc) =
        stP true (bitEncode as)
          (List.replicate as.length (delimit (bitEncode bs))).flatten
          ((List.replicate bs.length (delimit (List.replicate N true))).flatten ++
            (List.replicate (as.length * bs.length) (delimit (List.replicate N true))).flatten)
          (encodeNat a) (bitEncode bs) acc := by
      rw [Function.iterate_one, stepP_st]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.replicate_succ,
        List.flatten_cons, hneA, hneC, Bool.false_or, haf, haa, firstFrame_delimit,
        afterFrame_delimit]
      congr 2
      rw [show (as.length + 1) * bs.length = bs.length + as.length * bs.length by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm], List.replicate_add, List.flatten_append]
    rw [h1, stepP_inner N a (ha a List.mem_cons_self) bs,
      ih (k - (bs.length + 2)) (acc ++ bitEncode (bs.map (a, ·)))
        (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (by omega)]
    have hprod : List.product (a :: as) bs = bs.map (a, ·) ++ List.product as bs := rfl
    rw [hprod, bitEncode_list_append, List.append_assoc]

private def basePairsInit (u : List Bool) : List Bool :=
  stP false (rangeRevBits u) (List.replicate u.length (delimit (rangeFwdBits u))).flatten
    (List.replicate u.length (List.replicate u.length (delimit u)).flatten).flatten [] [] []

private theorem polyBasePairsInit : IsPolyTime basePairsInit := by
  unfold basePairsInit stP
  have hid : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime _⟩
  have hcb : IsPolyTime fun u => (List.replicate u.length (delimit (rangeFwdBits u))).flatten :=
    polyRepeat (polyRangeFwdBits.comp polyDelimit) hid
  have hnp : IsPolyTime fun u => (List.replicate u.length (delimit u)).flatten :=
    polyRepeat polyDelimit hid
  have hn2p : IsPolyTime fun u =>
      (List.replicate u.length (List.replicate u.length (delimit u)).flatten).flatten :=
    polyRepeat hnp hid
  have htail : IsPolyTime fun _ : List Bool =>
      delimit ([] : List Bool) ++ (delimit ([] : List Bool) ++ ([] : List Bool)) :=
    polyConst _
  exact polyPack (polyConst [false])
    (polyPack polyRangeRevBits (polyPack hcb (polyPack hn2p htail)))

private def basePairsBits (u : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
    (stepP^[(bitEncode (basePairsInit u)).length + 1] (basePairsInit u)))))))

private theorem polyBasePairsBits : IsPolyTime basePairsBits := by
  have h1 := polyBasePairsInit.comp (polyIterBits polyStepP 12 length_stepP)
  have h2 : IsPolyTime fun s => afterFrame (afterFrame (afterFrame
      (afterFrame (afterFrame (afterFrame s))))) := by
    have ha := polyAfterFrame
    have h := ((((ha.comp ha).comp ha).comp ha).comp ha).comp ha
    simpa only [Function.comp_def] using h
  have h3 := h1.comp h2
  convert h3 using 1
  funext x
  simp only [basePairsBits, Function.comp_def]

private theorem basePairsBits_replicate (N : ℕ) :
    basePairsBits (List.replicate N true) = bitEncode (basePairs N) := by
  unfold basePairsBits
  have hinit : basePairsInit (List.replicate N true) =
      stP false (bitEncode (List.range N).reverse)
        (List.replicate (List.range N).reverse.length (delimit (bitEncode (List.range N)))).flatten
        (List.replicate ((List.range N).reverse.length * (List.range N).length)
          (delimit (List.replicate N true))).flatten [] [] [] := by
    have hrep :
        (List.replicate N (List.replicate N (delimit (List.replicate N true))).flatten).flatten =
        (List.replicate (N * N) (delimit (List.replicate N true))).flatten := by
      rw [← List.map_replicate (f := List.flatten), ← List.flatten_flatten,
        List.flatten_replicate_replicate]
    simp [basePairsInit, rangeRevBits_replicate, rangeFwdBits_replicate, hrep]
  rw [hinit, stepP_outer N (List.range N) (List.range N).reverse]
  · simp [stP, basePairs]
  · intro a ha
    exact List.mem_range.mp (List.mem_reverse.mp ha)
  · cases N with
    | zero => simp
    | succ N =>
      rw [length_bitEncode_bits]
      simp only [stP, List.length_append, length_delimit, List.length_flatten, List.map_replicate,
        List.sum_replicate, List.length_replicate, List.length_reverse, List.length_range,
        smul_eq_mul]
      nlinarith

/-! ### Building vertex and edge preference prefixes in polynomial time -/

private def pairB (x y : List Bool) : List Bool := delimit (delimit x ++ y)

private theorem polyPairB {x y : List Bool → List Bool} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => pairB (x s) (y s) :=
  (polyPack hx hy).comp polyDelimit

private def pB (i j : ℕ) (b : List Bool) : List Bool :=
  pairB (addKBits i b) (addKBits j b)

private theorem polyPB (i j : ℕ) : IsPolyTime (pB i j) :=
  polyPairB (polyAddKBits i) (polyAddKBits j)

private theorem pB_encodeNat (i j n : ℕ) :
    pB i j (encodeNat n) = delimit (bitEncode (n + i, n + j)) := by
  simp only [pB, pairB, addKBits_encodeNat]
  rfl

private theorem length_pairB_encodeNat_le {N x y : ℕ} (hx : x < N) (hy : y < N) :
    (pairB (encodeNat x) (encodeNat y)).length ≤ 6 * N + 3 := by
  change (delimit (bitEncode (x, y))).length ≤ 6 * N + 3
  rw [length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
  dsimp only
  have h1 : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  have h2 : y.size ≤ y := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

private def list1B (p1 : List Bool) : List Bool := delimit p1
private def list2B (p1 p2 : List Bool) : List Bool := delimit (p1 ++ p2)
private def list3B (p1 p2 p3 : List Bool) : List Bool := delimit (p1 ++ (p2 ++ p3))
private def list5B (p1 p2 p3 p4 p5 : List Bool) : List Bool :=
  delimit (p1 ++ (p2 ++ (p3 ++ (p4 ++ p5))))

private theorem polyList1B {f1 : List Bool → List Bool} (h1 : IsPolyTime f1) :
    IsPolyTime fun s => list1B (f1 s) := h1.comp polyDelimit

private theorem polyList2B {f1 f2 : List Bool → List Bool}
    (h1 : IsPolyTime f1) (h2 : IsPolyTime f2) :
    IsPolyTime fun s => list2B (f1 s) (f2 s) := (polyAppend h1 h2).comp polyDelimit

private theorem polyList3B {f1 f2 f3 : List Bool → List Bool}
    (h1 : IsPolyTime f1) (h2 : IsPolyTime f2) (h3 : IsPolyTime f3) :
    IsPolyTime fun s => list3B (f1 s) (f2 s) (f3 s) :=
  (polyAppend h1 (polyAppend h2 h3)).comp polyDelimit

private theorem polyList5B {f1 f2 f3 f4 f5 : List Bool → List Bool}
    (h1 : IsPolyTime f1) (h2 : IsPolyTime f2) (h3 : IsPolyTime f3)
    (h4 : IsPolyTime f4) (h5 : IsPolyTime f5) :
    IsPolyTime fun s => list5B (f1 s) (f2 s) (f3 s) (f4 s) (f5 s) :=
  (polyAppend h1 (polyAppend h2 (polyAppend h3 (polyAppend h4 h5)))).comp polyDelimit

private def vertBlockWBits (b : List Bool) : List Bool :=
  list5B (pB 3 3 b) (pB 4 4 b) (pB 0 0 b) (pB 7 7 b) (pB 10 10 b) ++
  list5B (pB 3 3 b) (pB 4 4 b) (pB 1 1 b) (pB 8 8 b) (pB 11 11 b) ++
  list5B (pB 3 3 b) (pB 4 4 b) (pB 2 2 b) (pB 9 9 b) (pB 12 12 b) ++
  list3B (pB 0 5 b) (pB 1 5 b) (pB 2 5 b) ++
  list3B (pB 0 6 b) (pB 1 6 b) (pB 2 6 b) ++
  list3B (pB 5 0 b) (pB 5 1 b) (pB 5 2 b) ++
  list3B (pB 6 0 b) (pB 6 1 b) (pB 6 2 b) ++
  list1B (pB 10 7 b) ++
  list1B (pB 11 8 b) ++
  list1B (pB 12 9 b) ++
  list1B (pB 7 10 b) ++
  list1B (pB 8 11 b) ++
  list1B (pB 9 12 b)

private def vertBlockMBits (b : List Bool) : List Bool :=
  list2B (pB 3 5 b) (pB 4 6 b) ++
  list2B (pB 3 5 b) (pB 4 6 b) ++
  list2B (pB 3 5 b) (pB 4 6 b) ++
  list3B (pB 0 3 b) (pB 1 3 b) (pB 2 3 b) ++
  list3B (pB 0 4 b) (pB 1 4 b) (pB 2 4 b) ++
  list3B (pB 5 2 b) (pB 5 1 b) (pB 5 0 b) ++
  list3B (pB 6 2 b) (pB 6 1 b) (pB 6 0 b) ++
  list2B (pB 0 7 b) (pB 10 10 b) ++
  list2B (pB 1 8 b) (pB 11 11 b) ++
  list2B (pB 2 9 b) (pB 12 12 b) ++
  list2B (pB 0 10 b) (pB 7 7 b) ++
  list2B (pB 1 11 b) (pB 8 8 b) ++
  list2B (pB 2 12 b) (pB 9 9 b)

private def vertBlockDBits (b : List Bool) : List Bool :=
  list2B (pB 5 5 b) (pB 6 6 b) ++
  list2B (pB 5 5 b) (pB 6 6 b) ++
  list2B (pB 5 5 b) (pB 6 6 b) ++
  list3B (pB 2 3 b) (pB 1 3 b) (pB 0 3 b) ++
  list3B (pB 2 4 b) (pB 1 4 b) (pB 0 4 b) ++
  list3B (pB 3 2 b) (pB 3 1 b) (pB 3 0 b) ++
  list3B (pB 4 2 b) (pB 4 1 b) (pB 4 0 b) ++
  list2B (pB 7 10 b) (pB 0 7 b) ++
  list2B (pB 8 11 b) (pB 1 8 b) ++
  list2B (pB 9 12 b) (pB 2 9 b) ++
  list2B (pB 0 10 b) (pB 10 7 b) ++
  list2B (pB 1 11 b) (pB 11 8 b) ++
  list2B (pB 2 12 b) (pB 12 9 b)

private theorem bitEncode_list_cons {α : Type} [BitstringEncoding α] (a : α) (xs : List α) :
    bitEncode (a :: xs) = delimit (bitEncode a) ++ bitEncode xs := rfl

private theorem bitEncode_list_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

private theorem polyVertBlockWBits : IsPolyTime vertBlockWBits := by
  unfold vertBlockWBits
  have r0 := polyList5B (polyPB 3 3) (polyPB 4 4) (polyPB 0 0) (polyPB 7 7) (polyPB 10 10)
  have r1 := polyList5B (polyPB 3 3) (polyPB 4 4) (polyPB 1 1) (polyPB 8 8) (polyPB 11 11)
  have r2 := polyList5B (polyPB 3 3) (polyPB 4 4) (polyPB 2 2) (polyPB 9 9) (polyPB 12 12)
  have r3 := polyList3B (polyPB 0 5) (polyPB 1 5) (polyPB 2 5)
  have r4 := polyList3B (polyPB 0 6) (polyPB 1 6) (polyPB 2 6)
  have r5 := polyList3B (polyPB 5 0) (polyPB 5 1) (polyPB 5 2)
  have r6 := polyList3B (polyPB 6 0) (polyPB 6 1) (polyPB 6 2)
  have r7 := polyList1B (polyPB 10 7)
  have r8 := polyList1B (polyPB 11 8)
  have r9 := polyList1B (polyPB 12 9)
  have r10 := polyList1B (polyPB 7 10)
  have r11 := polyList1B (polyPB 8 11)
  have r12 := polyList1B (polyPB 9 12)
  exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
      r0 r1) r2) r3) r4) r5) r6) r7) r8) r9) r10) r11) r12

private theorem polyVertBlockMBits : IsPolyTime vertBlockMBits := by
  unfold vertBlockMBits
  have r0 := polyList2B (polyPB 3 5) (polyPB 4 6)
  have r3 := polyList3B (polyPB 0 3) (polyPB 1 3) (polyPB 2 3)
  have r4 := polyList3B (polyPB 0 4) (polyPB 1 4) (polyPB 2 4)
  have r5 := polyList3B (polyPB 5 2) (polyPB 5 1) (polyPB 5 0)
  have r6 := polyList3B (polyPB 6 2) (polyPB 6 1) (polyPB 6 0)
  have r7 := polyList2B (polyPB 0 7) (polyPB 10 10)
  have r8 := polyList2B (polyPB 1 8) (polyPB 11 11)
  have r9 := polyList2B (polyPB 2 9) (polyPB 12 12)
  have r10 := polyList2B (polyPB 0 10) (polyPB 7 7)
  have r11 := polyList2B (polyPB 1 11) (polyPB 8 8)
  have r12 := polyList2B (polyPB 2 12) (polyPB 9 9)
  exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
      r0 r0) r0) r3) r4) r5) r6) r7) r8) r9) r10) r11) r12

private theorem polyVertBlockDBits : IsPolyTime vertBlockDBits := by
  unfold vertBlockDBits
  have r0 := polyList2B (polyPB 5 5) (polyPB 6 6)
  have r3 := polyList3B (polyPB 2 3) (polyPB 1 3) (polyPB 0 3)
  have r4 := polyList3B (polyPB 2 4) (polyPB 1 4) (polyPB 0 4)
  have r5 := polyList3B (polyPB 3 2) (polyPB 3 1) (polyPB 3 0)
  have r6 := polyList3B (polyPB 4 2) (polyPB 4 1) (polyPB 4 0)
  have r7 := polyList2B (polyPB 7 10) (polyPB 0 7)
  have r8 := polyList2B (polyPB 8 11) (polyPB 1 8)
  have r9 := polyList2B (polyPB 9 12) (polyPB 2 9)
  have r10 := polyList2B (polyPB 0 10) (polyPB 10 7)
  have r11 := polyList2B (polyPB 1 11) (polyPB 11 8)
  have r12 := polyList2B (polyPB 2 12) (polyPB 12 9)
  exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
      r0 r0) r0) r3) r4) r5) r6) r7) r8) r9) r10) r11) r12

private theorem vertBlockWBits_encodeNat (b : ℕ) :
    vertBlockWBits (encodeNat b) = bitEncode (vertBlockW b) := by
  simp only [vertBlockWBits, vertBlockW, list5B, list3B, list1B, pB_encodeNat,
    bitEncode_list_cons, bitEncode_list_nil, List.append_nil, List.append_assoc]

private theorem vertBlockMBits_encodeNat (b : ℕ) :
    vertBlockMBits (encodeNat b) = bitEncode (vertBlockM b) := by
  simp only [vertBlockMBits, vertBlockM, list3B, list2B, pB_encodeNat,
    bitEncode_list_cons, bitEncode_list_nil, List.append_nil, List.append_assoc]

private theorem vertBlockDBits_encodeNat (b : ℕ) :
    vertBlockDBits (encodeNat b) = bitEncode (vertBlockD b) := by
  simp only [vertBlockDBits, vertBlockD, list3B, list2B, pB_encodeNat,
    bitEncode_list_cons, bitEncode_list_nil, List.append_nil, List.append_assoc]

private theorem length_bitEncode_pref_le {N : ℕ} {pref : List (ℕ × ℕ)}
    (hlen : pref.length ≤ 5) (hb : ∀ p ∈ pref, p.1 < N ∧ p.2 < N) :
    (delimit (bitEncode pref)).length ≤ 60 * N + 31 := by
  have h1 : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.1 < N ∧ p.2 < N) →
      (bitEncode l).length ≤ l.length * (6 * N + 3) := by
    intro l
    induction l with
    | nil => intro _; simp [bitEncode_list_nil]
    | cons p l ih =>
      intro hl
      have hp := hl p List.mem_cons_self
      have hpl : (delimit (bitEncode p)).length ≤ 6 * N + 3 :=
        length_pairB_encodeNat_le hp.1 hp.2
      have htl := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      change (delimit (bitEncode p) ++ bitEncode l).length ≤ _
      simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have h2 := h1 pref hb
  have h3 : pref.length * (6 * N + 3) ≤ 5 * (6 * N + 3) := Nat.mul_le_mul_right _ hlen
  simp only [length_delimit]
  omega

private theorem length_bitEncode_block_le {N : ℕ} {blk : List (List (ℕ × ℕ))}
    (h13 : blk.length = 13) (h5 : ∀ pref ∈ blk, pref.length ≤ 5)
    (hb : ∀ pref ∈ blk, ∀ p ∈ pref, p.1 < N ∧ p.2 < N) :
    (bitEncode blk).length ≤ 1000 * (N + 1) := by
  have haux : ∀ ls : List (List (ℕ × ℕ)),
      (∀ pref ∈ ls, pref.length ≤ 5) →
      (∀ pref ∈ ls, ∀ p ∈ pref, p.1 < N ∧ p.2 < N) →
      (bitEncode ls).length ≤ ls.length * (60 * N + 31) := by
    intro ls
    induction ls with
    | nil => intro _ _; simp [bitEncode_list_nil]
    | cons pref ls ih =>
      intro h5' hb'
      have hhd := length_bitEncode_pref_le (h5' pref List.mem_cons_self)
        (hb' pref List.mem_cons_self)
      have htl := ih (fun q hq => h5' q (List.mem_cons_of_mem _ hq))
        (fun q hq => hb' q (List.mem_cons_of_mem _ hq))
      change (delimit (bitEncode pref) ++ bitEncode ls).length ≤ _
      simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have h := haux blk h5 hb
  rw [h13] at h
  omega

private theorem length_vertBlockWBits_le {N b : ℕ} (hb : b + 13 ≤ N) :
    (vertBlockWBits (encodeNat b)).length ≤ 1000 * (N + 1) := by
  rw [vertBlockWBits_encodeNat]
  apply length_bitEncode_block_le (length_vertBlockW b)
  · intro pref hpref
    simp only [vertBlockW, List.mem_cons, List.not_mem_nil, or_false] at hpref
    rcases hpref with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> simp
  · intro pref hpref
    exact (vertBlockW_good N b hb pref hpref).2

private theorem length_vertBlockMBits_le {N b : ℕ} (hb : b + 13 ≤ N) :
    (vertBlockMBits (encodeNat b)).length ≤ 1000 * (N + 1) := by
  rw [vertBlockMBits_encodeNat]
  apply length_bitEncode_block_le (length_vertBlockM b)
  · intro pref hpref
    simp only [vertBlockM, List.mem_cons, List.not_mem_nil, or_false] at hpref
    rcases hpref with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> simp
  · intro pref hpref
    exact (vertBlockM_good N b hb pref hpref).2

private theorem length_vertBlockDBits_le {N b : ℕ} (hb : b + 13 ≤ N) :
    (vertBlockDBits (encodeNat b)).length ≤ 1000 * (N + 1) := by
  rw [vertBlockDBits_encodeNat]
  apply length_bitEncode_block_le (length_vertBlockD b)
  · intro pref hpref
    simp only [vertBlockD, List.mem_cons, List.not_mem_nil, or_false] at hpref
    rcases hpref with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> simp
  · intro pref hpref
    exact (vertBlockD_good N b hb pref hpref).2

private def bigPad (u : List Bool) : List Bool :=
  scaleUnary 10 (scaleUnary 10 (scaleUnary 10 (u ++ [true])))

private theorem polyBigPad : IsPolyTime bigPad := by
  have h := (polyAppend ⟨Turing.idComputableInPolyTime _⟩ (polyConst [true])).comp
    ((polyScaleUnary 10).comp ((polyScaleUnary 10).comp (polyScaleUnary 10)))
  convert h using 1
  funext x
  rfl

private theorem bigPad_replicate (N : ℕ) :
    bigPad (List.replicate N true) = List.replicate (1000 * (N + 1)) true := by
  unfold bigPad
  rw [← List.replicate_succ', scaleUnary_replicate, scaleUnary_replicate, scaleUnary_replicate]
  congr 1
  omega

private def stV (todoN pads b acc : List Bool) : List Bool :=
  delimit todoN ++ (delimit pads ++ (delimit b ++ acc))

private def stepV (blkBits : List Bool → List Bool) (s : List Bool) : List Bool :=
  let todoN := firstFrame s
  let s1 := afterFrame s
  let pads := firstFrame s1
  let s2 := afterFrame s1
  let b := firstFrame s2
  let acc := afterFrame s2
  let blk := blkBits b
  if todoN.isEmpty || pads.isEmpty || !decide (blk.length ≤ (firstFrame pads).length) then s
  else stV todoN.tail (afterFrame pads) (addKBits 13 b) (acc ++ blk)

private theorem length_stepV (blkBits : List Bool → List Bool) (s : List Bool) :
    (stepV blkBits s).length ≤ s.length + 30 := by
  have h0 := length_frames s
  have h1 := length_frames (afterFrame s)
  have h2 := length_frames (afterFrame (afterFrame s))
  have hp := length_frames (firstFrame (afterFrame s))
  have hadd := length_addKBits_le 13 (firstFrame (afterFrame (afterFrame s)))
  simp only [stepV]
  split
  · omega
  · rename_i hcond
    have hle : (blkBits (firstFrame (afterFrame (afterFrame s)))).length ≤
        (firstFrame (firstFrame (afterFrame s))).length := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
        not_not] at hcond
      exact hcond.2
    simp only [stV, List.length_append, length_delimit, List.length_tail]
    omega

private theorem polyStepV {blkBits : List Bool → List Bool} (hblk : IsPolyTime blkBits) :
    IsPolyTime (stepV blkBits) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have htodo := hF
  have hs1 := hA
  have hpads := hs1.comp hF
  have hs2 := hs1.comp hA
  have hb := hs2.comp hF
  have hacc := hs2.comp hA
  have hblk' := hb.comp hblk
  have hcond := IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or (htodo.comp polyIsEmpty) (hpads.comp polyIsEmpty))
    (polyNotB ((polyPair (hpads.comp hF) hblk').comp polyLengthLe))
  have hres := polyIte hcond ⟨Turing.idComputableInPolyTime _⟩
    (polyPack (htodo.comp polyTail)
      (polyPack (hpads.comp hA)
        (polyPack (hb.comp (polyAddKBits 13)) (polyAppend hacc hblk'))))
  convert hres using 1
  funext x
  simp only [stepV, stV, Function.comp_def, id_eq]

private theorem stepV_st (blkBits : List Bool → List Bool) (todoN pads b acc : List Bool) :
    stepV blkBits (stV todoN pads b acc) =
      if todoN.isEmpty || pads.isEmpty || !decide ((blkBits b).length ≤ (firstFrame pads).length)
      then stV todoN pads b acc
      else stV todoN.tail (afterFrame pads) (addKBits 13 b) (acc ++ blkBits b) := by
  simp [stepV, stV]

private theorem stepV_iterate (blk : ℕ → List (List (ℕ × ℕ))) (blkBits : List Bool → List Bool)
    (N : ℕ) (henc : ∀ b, blkBits (encodeNat b) = bitEncode (blk b))
    (hsz : ∀ b, b + 13 ≤ N → (blkBits (encodeNat b)).length ≤ 1000 * (N + 1)) :
    ∀ (m k u : ℕ) (acc : List Bool), m ≤ k → 13 * (u + m) ≤ N →
      (stepV blkBits)^[k] (stV (List.replicate m true)
        (List.replicate m (delimit (List.replicate (1000 * (N + 1)) true))).flatten
        (encodeNat (13 * u)) acc) =
        stV [] [] (encodeNat (13 * (u + m)))
          (acc ++ bitEncode (((List.range m).map (u + ·)).flatMap fun v => blk (13 * v))) := by
  intro m
  induction m with
  | zero =>
    intro k u acc _ _
    have hfix : stepV blkBits (stV [] [] (encodeNat (13 * u)) acc) =
        stV [] [] (encodeNat (13 * u)) acc := by
      simp [stepV_st]
    have hnil : bitEncode ([] : List (List (ℕ × ℕ))) = [] := rfl
    simp only [List.replicate_zero, List.flatten_nil, Nat.add_zero, List.range_zero, List.map_nil,
      List.flatMap_nil, hnil, List.append_nil]
    exact Function.iterate_fixed hfix k
  | succ m ih =>
    intro k u acc hmk hN
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, stepV_st]
      have hne : (delimit (List.replicate (1000 * (N + 1)) true) ++
          (List.replicate m (delimit (List.replicate (1000 * (N + 1)) true))).flatten).isEmpty =
          false := by
        rw [show 1000 * (N + 1) = (1000 * N + 999) + 1 by omega, List.replicate_succ, delimit]
        rfl
      have hle : (blkBits (encodeNat (13 * u))).length ≤
          (List.replicate (1000 * (N + 1)) true).length := by
        rw [List.length_replicate]
        exact hsz (13 * u) (by omega)
      simp only [List.replicate_succ, List.flatten_cons, List.isEmpty_cons, hne,
        firstFrame_delimit, afterFrame_delimit, hle, decide_true, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, addKBits_encodeNat]
      rw [show 13 * u + 13 = 13 * (u + 1) by omega,
        ih k (u + 1) (acc ++ blkBits (encodeNat (13 * u))) (by omega) (by omega)]
      congr 1
      · congr 1; omega
      · rw [henc, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons,
          Nat.add_zero, bitEncode_list_append, List.append_assoc]
        have hfun : (fun x => u + 1 + x) = (u + ·) ∘ Nat.succ := by
          funext x; simp only [Function.comp_apply, Nat.succ_eq_add_one]; omega
        rw [hfun, Nat.add_zero]

private def buildVertInit (nU totNU : List Bool) : List Bool :=
  stV nU (List.replicate nU.length (delimit (bigPad totNU))).flatten [] []

private theorem polyBuildVertInit {nU totNU : List Bool → List Bool}
    (hn : IsPolyTime nU) (ht : IsPolyTime totNU) :
    IsPolyTime fun x => buildVertInit (nU x) (totNU x) := by
  have hpads := polyRepeat ((ht.comp polyBigPad).comp polyDelimit) hn
  have h := polyPack hn (polyPack hpads (polyConst (delimit [] ++ [])))
  simpa only [Function.comp_def, buildVertInit, stV] using h

private def buildVertPrefs (blkBits : List Bool → List Bool) (nU totNU : List Bool) : List Bool :=
  let init := buildVertInit nU totNU
  afterFrame (afterFrame (afterFrame ((stepV blkBits)^[(bitEncode init).length + 1] init)))

private theorem polyBuildVertPrefs {blkBits : List Bool → List Bool} (hblk : IsPolyTime blkBits)
    {nU totNU : List Bool → List Bool} (hn : IsPolyTime nU) (ht : IsPolyTime totNU) :
    IsPolyTime fun x => buildVertPrefs blkBits (nU x) (totNU x) := by
  have h1 :=
    (polyBuildVertInit hn ht).comp (polyIterBits (polyStepV hblk) 30 (length_stepV blkBits))
  have h2 : IsPolyTime fun s => afterFrame (afterFrame (afterFrame s)) := by
    have h := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
    simpa only [Function.comp_def] using h
  have h3 := h1.comp h2
  simpa only [Function.comp_def, buildVertPrefs] using h3

private theorem buildVertPrefs_eq (blk : ℕ → List (List (ℕ × ℕ))) (blkBits : List Bool → List Bool)
    (n N : ℕ) (hN : 13 * n ≤ N)
    (henc : ∀ b, blkBits (encodeNat b) = bitEncode (blk b))
    (hsz : ∀ b, b + 13 ≤ N → (blkBits (encodeNat b)).length ≤ 1000 * (N + 1)) :
    buildVertPrefs blkBits (List.replicate n true) (List.replicate N true) =
      bitEncode (vertPrefs blk n) := by
  dsimp only [buildVertPrefs]
  have hinit : buildVertInit (List.replicate n true) (List.replicate N true) =
      stV (List.replicate n true)
        (List.replicate n (delimit (List.replicate (1000 * (N + 1)) true))).flatten
        (encodeNat (13 * 0)) [] := by
    simp [buildVertInit, bigPad_replicate, encodeNat, encodeNum]
  rw [hinit, stepV_iterate blk blkBits N henc hsz n _ 0 [] (by
    rw [length_bitEncode_bits]
    simp only [stV, List.length_append, length_delimit, List.length_replicate]
    omega) (by omega)]
  simp only [stV, afterFrame_delimit, List.nil_append, Nat.zero_add]
  have hmap : (List.range n).map (fun x => x) = List.range n := List.map_id _
  rw [hmap]
  rfl

/-! #### Edge woman prefixes (`buildEdgePrefsW`) -/

private def edgeBlockWBits (bu bv e : List Bool) : List Bool :=
  list2B (pairB (addKBits 0 bv) (addKBits 0 bu)) (pairB (addKBits 0 e) (addKBits 0 e)) ++
  list2B (pairB (addKBits 1 bv) (addKBits 1 bu)) (pairB (addKBits 1 e) (addKBits 1 e)) ++
  list2B (pairB (addKBits 2 bv) (addKBits 2 bu)) (pairB (addKBits 2 e) (addKBits 2 e))

private theorem polyEdgeBlockWBits {bu bv e : List Bool → List Bool}
    (hbu : IsPolyTime bu) (hbv : IsPolyTime bv) (he : IsPolyTime e) :
    IsPolyTime fun s => edgeBlockWBits (bu s) (bv s) (e s) := by
  unfold edgeBlockWBits
  have mk (k : ℕ) : IsPolyTime fun s =>
      list2B (pairB (addKBits k (bv s)) (addKBits k (bu s)))
        (pairB (addKBits k (e s)) (addKBits k (e s))) :=
    polyList2B
      (polyPairB (hbv.comp (polyAddKBits k)) (hbu.comp (polyAddKBits k)))
      (polyPairB (he.comp (polyAddKBits k)) (he.comp (polyAddKBits k)))
  exact polyAppend (polyAppend (mk 0) (mk 1)) (mk 2)

private theorem edgeBlockWBits_encodeNat (bu bv e : ℕ) :
    edgeBlockWBits (encodeNat bu) (encodeNat bv) (encodeNat e) =
      bitEncode (edgeBlockW bu bv e) := by
  simp only [edgeBlockWBits, edgeBlockW, list2B, pairB, addKBits_encodeNat,
    bitEncode_list_cons, bitEncode_list_nil, List.append_nil, List.append_assoc]
  rfl

private theorem length_edgeBlockWBits_le {N u v n e : ℕ} (hu : u < n) (hv : v < n)
    (he : 13 * n ≤ e) (heN : e + 3 ≤ N) :
    (edgeBlockWBits (encodeNat (13 * u)) (encodeNat (13 * v)) (encodeNat e)).length ≤
      1000 * (N + 1) := by
  have hp0 := length_pairB_encodeNat_le (N := N) (x := 13 * v + 0) (y := 13 * u + 0)
    (by omega) (by omega)
  have hp1 := length_pairB_encodeNat_le (N := N) (x := 13 * v + 1) (y := 13 * u + 1)
    (by omega) (by omega)
  have hp2 := length_pairB_encodeNat_le (N := N) (x := 13 * v + 2) (y := 13 * u + 2)
    (by omega) (by omega)
  have hq0 := length_pairB_encodeNat_le (N := N) (x := e + 0) (y := e + 0) (by omega) (by omega)
  have hq1 := length_pairB_encodeNat_le (N := N) (x := e + 1) (y := e + 1) (by omega) (by omega)
  have hq2 := length_pairB_encodeNat_le (N := N) (x := e + 2) (y := e + 2) (by omega) (by omega)
  simp only [edgeBlockWBits, list2B, addKBits_encodeNat, List.length_append, length_delimit]
  omega

private def stE (todoEs pads e acc : List Bool) : List Bool :=
  delimit todoEs ++ (delimit pads ++ (delimit e ++ acc))

private def stepE (s : List Bool) : List Bool :=
  let todoEs := firstFrame s
  let s1 := afterFrame s
  let pads := firstFrame s1
  let s2 := afterFrame s1
  let e := firstFrame s2
  let acc := afterFrame s2
  let bu := firstFrame todoEs
  let tail1 := afterFrame todoEs
  let bv := firstFrame tail1
  let rest := afterFrame tail1
  let blk := edgeBlockWBits bu bv e
  if todoEs.isEmpty || tail1.isEmpty || pads.isEmpty ||
      !decide (blk.length ≤ (firstFrame pads).length) then s
  else stE rest (afterFrame pads) (addKBits 3 e) (acc ++ blk)

private theorem length_stepE (s : List Bool) : (stepE s).length ≤ s.length + 12 := by
  have h0 := length_frames s
  have h1 := length_frames (afterFrame s)
  have h2 := length_frames (afterFrame (afterFrame s))
  have hp := length_frames (firstFrame (afterFrame s))
  have ht1 := length_afterFrame_le (firstFrame s)
  have ht2 := length_afterFrame_le (afterFrame (firstFrame s))
  have hadd := length_addKBits_le 3 (firstFrame (afterFrame (afterFrame s)))
  simp only [stepE]
  split
  · omega
  · rename_i hcond
    have hle : (edgeBlockWBits (firstFrame (firstFrame s))
        (firstFrame (afterFrame (firstFrame s)))
        (firstFrame (afterFrame (afterFrame s)))).length ≤
        (firstFrame (firstFrame (afterFrame s))).length := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
        not_not] at hcond
      exact hcond.2
    simp only [stE, List.length_append, length_delimit]
    omega

private theorem polyStepE : IsPolyTime stepE := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have htodo := hF
  have hs1 := hA
  have hpads := hs1.comp hF
  have hs2 := hs1.comp hA
  have he := hs2.comp hF
  have hacc := hs2.comp hA
  have hbu := htodo.comp hF
  have htail1 := htodo.comp hA
  have hbv := htail1.comp hF
  have hrest := htail1.comp hA
  have hblk := polyEdgeBlockWBits hbu hbv he
  have hcond := IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.or (htodo.comp polyIsEmpty) (htail1.comp polyIsEmpty))
      (hpads.comp polyIsEmpty))
    (polyNotB ((polyPair (hpads.comp hF) hblk).comp polyLengthLe))
  have hres := polyIte hcond ⟨Turing.idComputableInPolyTime _⟩
    (polyPack hrest (polyPack (hpads.comp hA) (polyPack (he.comp (polyAddKBits 3))
      (polyAppend hacc hblk))))
  convert hres using 1
  funext x
  simp only [stepE, stE, Function.comp_def, id_eq]

private theorem stepE_st (todoEs pads e acc : List Bool) :
    stepE (stE todoEs pads e acc) =
      let bu := firstFrame todoEs
      let tail1 := afterFrame todoEs
      let bv := firstFrame tail1
      let rest := afterFrame tail1
      let blk := edgeBlockWBits bu bv e
      if todoEs.isEmpty || tail1.isEmpty || pads.isEmpty ||
          !decide (blk.length ≤ (firstFrame pads).length) then stE todoEs pads e acc
      else stE rest (afterFrame pads) (addKBits 3 e) (acc ++ blk) := by
  simp [stepE, stE]

private theorem stepE_iterate (N n : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (k e : ℕ) (acc : List Bool),
      es.length ≤ k → 13 * n ≤ e → e + 3 * es.length ≤ N →
      (∀ p ∈ es, p.1 < n ∧ p.2 < n) →
      stepE^[k] (stE (bitEncode (es.flatMap fun p => [13 * p.1, 13 * p.2]))
        (List.replicate es.length (delimit (List.replicate (1000 * (N + 1)) true))).flatten
        (encodeNat e) acc) =
        stE [] [] (encodeNat (e + 3 * es.length)) (acc ++ bitEncode (edgePrefsW e es)) := by
  intro es
  induction es with
  | nil =>
    intro k e acc _ _ _ _
    have hnil1 : bitEncode ([] : List ℕ) = [] := rfl
    have hnil2 : bitEncode ([] : List (List (ℕ × ℕ))) = [] := rfl
    have hfix : stepE (stE [] [] (encodeNat e) acc) = stE [] [] (encodeNat e) acc := by
      simp [stepE_st]
    simp only [List.flatMap_nil, hnil1, List.length_nil, List.replicate_zero, List.flatten_nil,
      Nat.mul_zero, Nat.add_zero, edgePrefsW, hnil2, List.append_nil]
    exact Function.iterate_fixed hfix k
  | cons p es ih =>
    intro k e acc hk he hN hb
    obtain ⟨u, v⟩ := p
    obtain ⟨hu, hv⟩ := hb (u, v) List.mem_cons_self
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, stepE_st]
      have htodo : bitEncode (((u, v) :: es).flatMap fun q => [13 * q.1, 13 * q.2]) =
          delimit (encodeNat (13 * u)) ++
            (delimit (encodeNat (13 * v)) ++
              bitEncode (es.flatMap fun q => [13 * q.1, 13 * q.2])) := rfl
      have hne1 : (delimit (encodeNat (13 * u)) ++
          (delimit (encodeNat (13 * v)) ++
            bitEncode (es.flatMap fun q => [13 * q.1, 13 * q.2]))).isEmpty = false := by
        cases encodeNat (13 * u) <;> simp [delimit]
      have hne2 : (delimit (encodeNat (13 * v)) ++
          bitEncode (es.flatMap fun q => [13 * q.1, 13 * q.2])).isEmpty = false := by
        cases encodeNat (13 * v) <;> simp [delimit]
      have hneP : (delimit (List.replicate (1000 * (N + 1)) true) ++
          (List.replicate es.length
            (delimit (List.replicate (1000 * (N + 1)) true))).flatten).isEmpty = false := by
        rw [show 1000 * (N + 1) = (1000 * N + 999) + 1 by omega, List.replicate_succ, delimit]
        rfl
      have hle : (edgeBlockWBits (encodeNat (13 * u)) (encodeNat (13 * v)) (encodeNat e)).length ≤
          (List.replicate (1000 * (N + 1)) true).length := by
        rw [List.length_replicate]
        exact length_edgeBlockWBits_le hu hv he (by simp at hN; omega)
      simp only [htodo, List.length_cons, List.replicate_succ, List.flatten_cons, hne1, hne2, hneP,
        firstFrame_delimit, afterFrame_delimit, hle, decide_true, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, addKBits_encodeNat]
      rw [ih k (e + 3)
        (acc ++ edgeBlockWBits (encodeNat (13 * u)) (encodeNat (13 * v)) (encodeNat e))
        (by simp at hk; omega) (by omega) (by simp at hN; omega)
        (fun q hq => hb q (List.mem_cons_of_mem _ hq))]
      congr 1
      · congr 1; omega
      · rw [edgeBlockWBits_encodeNat, edgePrefsW, bitEncode_list_append, List.append_assoc]

private def buildEdgeInit (es13Bin eStart totNU mU : List Bool) : List Bool :=
  stE es13Bin (List.replicate mU.length (delimit (bigPad totNU))).flatten eStart []

private theorem polyBuildEdgeInit {es13Bin eStart totNU mU : List Bool → List Bool}
    (hes : IsPolyTime es13Bin) (he : IsPolyTime eStart)
    (ht : IsPolyTime totNU) (hm : IsPolyTime mU) :
    IsPolyTime fun x => buildEdgeInit (es13Bin x) (eStart x) (totNU x) (mU x) := by
  have hpads := polyRepeat ((ht.comp polyBigPad).comp polyDelimit) hm
  have h := polyPack hes (polyPack hpads (polyPack he (polyConst [])))
  simpa only [Function.comp_def, buildEdgeInit, stE] using h

private def buildEdgePrefsW (es13Bin eStart totNU mU : List Bool) : List Bool :=
  let init := buildEdgeInit es13Bin eStart totNU mU
  afterFrame (afterFrame (afterFrame (stepE^[(bitEncode init).length + 1] init)))

private theorem polyBuildEdgePrefsW {es13Bin eStart totNU mU : List Bool → List Bool}
    (hes : IsPolyTime es13Bin) (he : IsPolyTime eStart)
    (ht : IsPolyTime totNU) (hm : IsPolyTime mU) :
    IsPolyTime fun x => buildEdgePrefsW (es13Bin x) (eStart x) (totNU x) (mU x) := by
  have h1 := (polyBuildEdgeInit hes he ht hm).comp (polyIterBits polyStepE 12 length_stepE)
  have h2 : IsPolyTime fun s => afterFrame (afterFrame (afterFrame s)) := by
    have h := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
    simpa only [Function.comp_def] using h
  have h3 := h1.comp h2
  simpa only [Function.comp_def, buildEdgePrefsW] using h3

private theorem buildEdgePrefsW_eq (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n) :
    buildEdgePrefsW (bitEncode (es.flatMap fun p => [13 * p.1, 13 * p.2]))
      (encodeNat (13 * n)) (List.replicate (13 * n + 3 * es.length) true)
      (List.replicate es.length true) =
      bitEncode (edgePrefsW (13 * n) es) := by
  dsimp only [buildEdgePrefsW]
  have hinit : buildEdgeInit (bitEncode (es.flatMap fun p => [13 * p.1, 13 * p.2]))
      (encodeNat (13 * n)) (List.replicate (13 * n + 3 * es.length) true)
      (List.replicate es.length true) =
      stE (bitEncode (es.flatMap fun p => [13 * p.1, 13 * p.2]))
        (List.replicate es.length
          (delimit (List.replicate (1000 * (13 * n + 3 * es.length + 1)) true))).flatten
        (encodeNat (13 * n)) [] := by
    simp [buildEdgeInit, bigPad_replicate]
  rw [hinit, stepE_iterate (13 * n + 3 * es.length) n es _ (13 * n) [] (by
    rw [length_bitEncode_bits]
    simp only [stE, List.length_append, length_delimit, List.length_flatten, List.map_replicate,
      List.sum_replicate, List.length_replicate, smul_eq_mul]
    nlinarith) le_rfl le_rfl hb]
  simp [stE]

/-! ### Completing all `N` preference lists (`completeAll`) -/

private def stC (act : Bool) (prefs copies curPref curBase curList acc : List Bool) : List Bool :=
  delimit [act] ++ (delimit prefs ++ (delimit copies ++ (delimit curPref ++
    (delimit curBase ++ (delimit curList ++ acc)))))

private def stepC (s : List Bool) : List Bool :=
  let act := (firstFrame s).headD false
  let s1 := afterFrame s
  let prefs := firstFrame s1
  let s2 := afterFrame s1
  let copies := firstFrame s2
  let s3 := afterFrame s2
  let curPref := firstFrame s3
  let s4 := afterFrame s3
  let curBase := firstFrame s4
  let s5 := afterFrame s4
  let curList := firstFrame s5
  let acc := afterFrame s5
  if act then
    if curBase.isEmpty then
      stC false prefs copies [] [] [] (acc ++ delimit (curPref ++ curList))
    else
      let p := firstFrame curBase
      let nextList := if anyF pairEqRaw p curPref then curList else curList ++ delimit p
      stC true prefs copies curPref (afterFrame curBase) nextList acc
  else
    if prefs.isEmpty || copies.isEmpty then s
    else stC true (afterFrame prefs) (afterFrame copies) (firstFrame prefs) (firstFrame copies)
      [] acc

private theorem length_stepC (s : List Bool) : (stepC s).length ≤ s.length + 12 := by
  have h0 := length_frames s
  have h1 := length_frames (afterFrame s)
  have h2 := length_frames (afterFrame (afterFrame s))
  have h3 := length_frames (afterFrame (afterFrame (afterFrame s)))
  have h4 := length_frames (afterFrame (afterFrame (afterFrame (afterFrame s))))
  have h5 := length_frames (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))
  have hpr := length_frames (firstFrame (afterFrame s))
  have hcp := length_frames (firstFrame (afterFrame (afterFrame s)))
  have hcb := length_frames (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))
  simp only [stepC]
  split
  · split
    · simp only [stC, List.length_append, length_delimit, List.length_cons, List.length_nil]; omega
    · simp only [stC]
      split
      · simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]; omega
      · simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]; omega
  · split
    · omega
    · simp only [stC, List.length_append, length_delimit, List.length_cons, List.length_nil]; omega

private theorem polyStepC : IsPolyTime stepC := by
  unfold stepC stC
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hact := polyHead hF
  have hs1 := hA
  have hpr := hs1.comp hF
  have hs2 := hs1.comp hA
  have hcp := hs2.comp hF
  have hs3 := hs2.comp hA
  have hcurP := hs3.comp hF
  have hs4 := hs3.comp hA
  have hcurB := hs4.comp hF
  have hs5 := hs4.comp hA
  have hcurL := hs5.comp hF
  have hacc := hs5.comp hA
  have hpack {a1 a2 a3 a4 a5 a6 a7 : List Bool → List Bool}
      (h1 : IsPolyTime a1) (h2 : IsPolyTime a2) (h3 : IsPolyTime a3) (h4 : IsPolyTime a4)
      (h5 : IsPolyTime a5) (h6 : IsPolyTime a6) (h7 : IsPolyTime a7) :
      IsPolyTime fun s =>
        delimit (a1 s) ++ (delimit (a2 s) ++ (delimit (a3 s) ++ (delimit (a4 s) ++
          (delimit (a5 s) ++ (delimit (a6 s) ++ a7 s))))) :=
    polyPack h1 (polyPack h2 (polyPack h3 (polyPack h4 (polyPack h5 (polyPack h6 h7)))))
  have hnextL := polyIte (polyAnyF polyPairEqRaw (hcurB.comp hF) hcurP)
    hcurL (polyAppend hcurL ((hcurB.comp hF).comp polyDelimit))
  exact polyIte hact
    (polyIte (hcurB.comp polyIsEmpty)
      (hpack (polyConst [false]) hpr hcp (polyConst []) (polyConst []) (polyConst [])
        (polyAppend hacc ((polyAppend hcurP hcurL).comp polyDelimit)))
      (hpack (polyConst [true]) hpr hcp hcurP (hcurB.comp hA) hnextL hacc))
    (polyIte (IsPolyTime.combine Bool.or (hpr.comp polyIsEmpty) (hcp.comp polyIsEmpty))
      ⟨Turing.idComputableInPolyTime _⟩
      (hpack (polyConst [true]) (hpr.comp hA) (hcp.comp hA) (hpr.comp hF) (hcp.comp hF)
        (polyConst []) hacc))

private theorem stepC_st (act : Bool) (prefs copies curPref curBase curList acc : List Bool) :
    stepC (stC act prefs copies curPref curBase curList acc) =
      if act then
        if curBase.isEmpty then
          stC false prefs copies [] [] [] (acc ++ delimit (curPref ++ curList))
        else
          let p := firstFrame curBase
          let nextList := if anyF pairEqRaw p curPref then curList else curList ++ delimit p
          stC true prefs copies curPref (afterFrame curBase) nextList acc
      else
        if prefs.isEmpty || copies.isEmpty then stC act prefs copies curPref curBase curList acc
        else stC true (afterFrame prefs) (afterFrame copies) (firstFrame prefs)
          (firstFrame copies) [] acc := by
  simp [stepC, stC]

private theorem stepC_inner (pref : List (ℕ × ℕ)) :
    ∀ (ps : List (ℕ × ℕ)) (prefs copies curList acc : List Bool),
      stepC^[ps.length + 1]
        (stC true prefs copies (bitEncode pref) (bitEncode ps) curList acc) =
        stC false prefs copies [] [] []
          (acc ++ delimit (bitEncode pref ++ (curList ++
            bitEncode (ps.filter fun p => !pref.contains p)))) := by
  intro ps
  induction ps with
  | nil =>
    intro prefs copies curList acc
    have hnil : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
    simp [stepC_st, hnil]
  | cons p ps ih =>
    intro prefs copies curList acc
    rw [List.length_cons, show ps.length + 1 + 1 = (ps.length + 1) + 1 by omega,
      Function.iterate_succ_apply, stepC_st]
    have hne : (bitEncode (p :: ps)).isEmpty = false := by
      change (delimit (bitEncode p) ++ bitEncode ps).isEmpty = false
      cases bitEncode p <;> simp [delimit]
    have hpf : firstFrame (bitEncode (p :: ps)) = bitEncode p := by
      change firstFrame (delimit (bitEncode p) ++ bitEncode ps) = _
      exact firstFrame_delimit _ _
    have hpa : afterFrame (bitEncode (p :: ps)) = bitEncode ps := by
      change afterFrame (delimit (bitEncode p) ++ bitEncode ps) = _
      exact afterFrame_delimit _ _
    simp only [↓reduceIte, hne, Bool.false_eq_true, hpf, hpa, anyF_pairEqRaw_bitEncode]
    rw [ih prefs copies _ acc]
    cases hc : pref.contains p
    · have hcons : bitEncode (p :: ps.filter fun q => !pref.contains q) =
          delimit (bitEncode p) ++ bitEncode (ps.filter fun q => !pref.contains q) := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hc, Bool.not_false,
        hcons, List.append_assoc]
    · simp only [↓reduceIte, List.filter_cons, hc, Bool.not_true, Bool.false_eq_true]

private theorem stepC_outer (N : ℕ) :
    ∀ (prefs : List (List (ℕ × ℕ))) (k : ℕ) (acc : List Bool),
      prefs.length * ((basePairs N).length + 2) ≤ k →
      stepC^[k]
        (stC false (bitEncode prefs)
          (List.replicate prefs.length (delimit (bitEncode (basePairs N)))).flatten
          [] [] [] acc) =
        stC false [] [] [] [] [] (acc ++ bitEncode (prefs.map (completeRanking N))) := by
  intro prefs
  induction prefs with
  | nil =>
    intro k acc _
    have hnil : bitEncode ([] : List (List (ℕ × ℕ))) = [] := rfl
    have hfix : stepC (stC false [] [] [] [] [] acc) = stC false [] [] [] [] [] acc := by
      simp [stepC_st]
    simp only [hnil, List.length_nil, List.replicate_zero, List.flatten_nil, List.map_nil,
      List.append_nil]
    exact Function.iterate_fixed hfix k
  | cons pref prefs ih =>
    intro k acc hk
    simp only [List.length_cons, Nat.succ_mul] at hk
    have hk' : k = (k - ((basePairs N).length + 2)) + ((basePairs N).length + 1) + 1 := by omega
    rw [hk', Function.iterate_add_apply, Function.iterate_add_apply]
    have hneP : (bitEncode (pref :: prefs)).isEmpty = false := by
      change (delimit (bitEncode pref) ++ bitEncode prefs).isEmpty = false
      cases bitEncode pref <;> simp [delimit]
    have hneC : (delimit (bitEncode (basePairs N)) ++
        (List.replicate prefs.length (delimit (bitEncode (basePairs N)))).flatten).isEmpty =
        false := by
      cases bitEncode (basePairs N) <;> simp [delimit]
    have hpf : firstFrame (bitEncode (pref :: prefs)) = bitEncode pref := by
      change firstFrame (delimit (bitEncode pref) ++ bitEncode prefs) = _
      exact firstFrame_delimit _ _
    have hpa : afterFrame (bitEncode (pref :: prefs)) = bitEncode prefs := by
      change afterFrame (delimit (bitEncode pref) ++ bitEncode prefs) = _
      exact afterFrame_delimit _ _
    have h1 : stepC^[1]
        (stC false (bitEncode (pref :: prefs))
          (List.replicate (pref :: prefs).length (delimit (bitEncode (basePairs N)))).flatten
          [] [] [] acc) =
        stC true (bitEncode prefs)
          (List.replicate prefs.length (delimit (bitEncode (basePairs N)))).flatten
          (bitEncode pref) (bitEncode (basePairs N)) [] acc := by
      rw [Function.iterate_one, stepC_st]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.replicate_succ,
        List.flatten_cons, hneP, hneC, Bool.false_or, hpf, hpa, firstFrame_delimit,
        afterFrame_delimit]
    rw [h1, stepC_inner pref (basePairs N), List.nil_append]
    have hcomp : bitEncode (completeRanking N pref) =
        bitEncode pref ++ bitEncode ((basePairs N).filter fun p => !pref.contains p) :=
      bitEncode_list_append _ _
    rw [← hcomp, ih (k - ((basePairs N).length + 2))
      (acc ++ delimit (bitEncode (completeRanking N pref))) (by omega)]
    have hcons : bitEncode (completeRanking N pref :: prefs.map (completeRanking N)) =
        delimit (bitEncode (completeRanking N pref)) ++
          bitEncode (prefs.map (completeRanking N)) := rfl
    rw [List.map_cons, hcons, List.append_assoc]

private def completeAllInit (base prefs totNU : List Bool) : List Bool :=
  stC false prefs (List.replicate totNU.length (delimit base)).flatten [] [] [] []

private theorem polyCompleteAllInit {base prefs totNU : List Bool → List Bool}
    (hb : IsPolyTime base) (hp : IsPolyTime prefs) (ht : IsPolyTime totNU) :
    IsPolyTime fun x => completeAllInit (base x) (prefs x) (totNU x) := by
  have hcp := polyRepeat (hb.comp polyDelimit) ht
  have htail : IsPolyTime fun _ : List Bool =>
      delimit ([] : List Bool) ++ (delimit ([] : List Bool) ++
        (delimit ([] : List Bool) ++ ([] : List Bool))) :=
    polyConst _
  have h := polyPack (polyConst [false]) (polyPack hp (polyPack hcp htail))
  simpa only [Function.comp_def, completeAllInit, stC] using h

private def completeAll (base prefs totNU : List Bool) : List Bool :=
  let init := completeAllInit base prefs totNU
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
    (stepC^[(bitEncode init).length + 1] init))))))

private theorem polyCompleteAll {base prefs totNU : List Bool → List Bool}
    (hb : IsPolyTime base) (hp : IsPolyTime prefs) (ht : IsPolyTime totNU) :
    IsPolyTime fun x => completeAll (base x) (prefs x) (totNU x) := by
  have h1 := (polyCompleteAllInit hb hp ht).comp (polyIterBits polyStepC 12 length_stepC)
  have h2 : IsPolyTime fun s => afterFrame (afterFrame (afterFrame
      (afterFrame (afterFrame (afterFrame s))))) := by
    have ha := polyAfterFrame
    have h := ((((ha.comp ha).comp ha).comp ha).comp ha).comp ha
    simpa only [Function.comp_def] using h
  have h3 := h1.comp h2
  simpa only [Function.comp_def, completeAll] using h3

private theorem completeAll_eq (N : ℕ) (prefs : List (List (ℕ × ℕ))) (hlen : prefs.length = N) :
    completeAll (bitEncode (basePairs N)) (bitEncode prefs) (List.replicate N true) =
      bitEncode (prefs.map (completeRanking N)) := by
  dsimp only [completeAll]
  have hinit : completeAllInit (bitEncode (basePairs N)) (bitEncode prefs)
      (List.replicate N true) =
      stC false (bitEncode prefs)
        (List.replicate prefs.length (delimit (bitEncode (basePairs N)))).flatten [] [] [] [] := by
    simp [completeAllInit, hlen]
  rw [hinit, stepC_outer N prefs]
  · simp [stC]
  · cases hN : N with
    | zero =>
      rw [hN] at hlen
      simp [hlen]
    | succ M =>
      rw [length_bitEncode_bits]
      have hbp : (basePairs (M + 1)).length = (M + 1) * (M + 1) := by
        simp [basePairs, List.product]
      have hge : (basePairs (M + 1)).length ≤ (bitEncode (basePairs (M + 1))).length := by
        change (basePairs (M + 1)).length ≤
          (((basePairs (M + 1)).map bitEncode).map delimit).flatten.length
        simpa only [List.length_map] using
          length_le_length_flatten_delimit ((basePairs (M + 1)).map bitEncode)
      rw [hN] at hlen
      simp only [stC, List.length_append, length_delimit, List.length_flatten, List.map_replicate,
        List.sum_replicate, smul_eq_mul, hlen, hbp]
      nlinarith

/-! ### Full bit-level reduction and main theorem -/

private def conv (x : List Bool) : List Bool :=
  let nU := extractN x
  let mU := extractM x
  let totNU := extractTotN x
  let base := basePairsBits totNU
  let prefsW := buildVertPrefs vertBlockWBits nU totNU ++
    buildEdgePrefsW (unaryListToBin (extractEdges13U x)) (unaryToBin (extractN13 x)) totNU mU
  let prefsM := buildVertPrefs vertBlockMBits nU totNU ++ edgeEmptyPrefs x
  let prefsD := buildVertPrefs vertBlockDBits nU totNU ++ edgeEmptyPrefs x
  delimit (unaryToBin totNU) ++
    (delimit (completeAll base prefsW totNU) ++
      (delimit (completeAll base prefsM totNU) ++
        completeAll base prefsD totNU))

private theorem isPolyTime_conv : IsPolyTime conv := by
  have hn := polyExtractN
  have hm := polyExtractM
  have ht := polyExtractTotN
  have hbase := ht.comp polyBasePairsBits
  have hes := polyExtractEdges13U.comp polyUnaryListToBin
  have hn13 := polyExtractN13.comp polyUnaryToBin
  have hpw := polyAppend (polyBuildVertPrefs polyVertBlockWBits hn ht)
    (polyBuildEdgePrefsW hes hn13 ht hm)
  have hpm := polyAppend (polyBuildVertPrefs polyVertBlockMBits hn ht) polyEdgeEmptyPrefs
  have hpd := polyAppend (polyBuildVertPrefs polyVertBlockDBits hn ht) polyEdgeEmptyPrefs
  have h := polyPack (ht.comp polyUnaryToBin)
    (polyPack (polyCompleteAll hbase hpw ht)
      (polyPack (polyCompleteAll hbase hpm ht) (polyCompleteAll hbase hpd ht)))
  convert h using 1
  funext x
  simp only [conv, Function.comp_def]

private theorem conv_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    conv (encodeE n es) = bitEncode (to3GSM n es) := by
  dsimp only [conv]
  rw [extractN_encodeE, extractM_encodeE, extractTotN_encodeE, extractN13_encodeE,
    extractEdges13U_encodeE, unaryListToBin_eq, unaryToBin_replicate, unaryToBin_replicate,
    basePairsBits_replicate, edgeEmptyPrefs_encodeE]
  rw [buildVertPrefs_eq vertBlockW vertBlockWBits n (13 * n + 3 * es.length) (by omega)
      vertBlockWBits_encodeNat (fun _ h => length_vertBlockWBits_le h),
    buildVertPrefs_eq vertBlockM vertBlockMBits n (13 * n + 3 * es.length) (by omega)
      vertBlockMBits_encodeNat (fun _ h => length_vertBlockMBits_le h),
    buildVertPrefs_eq vertBlockD vertBlockDBits n (13 * n + 3 * es.length) (by omega)
      vertBlockDBits_encodeNat (fun _ h => length_vertBlockDBits_le h),
    buildEdgePrefsW_eq n es hb,
    ← bitEncode_list_append, ← bitEncode_list_append, ← bitEncode_list_append]
  change delimit (encodeNat (13 * n + 3 * es.length)) ++
    (delimit (completeAll (bitEncode (basePairs (13 * n + 3 * es.length)))
        (bitEncode (allPrefsW n es)) (List.replicate (13 * n + 3 * es.length) true)) ++
      (delimit (completeAll (bitEncode (basePairs (13 * n + 3 * es.length)))
          (bitEncode (allPrefsM n es.length)) (List.replicate (13 * n + 3 * es.length) true)) ++
        completeAll (bitEncode (basePairs (13 * n + 3 * es.length)))
          (bitEncode (allPrefsD n es.length)) (List.replicate (13 * n + 3 * es.length) true))) = _
  rw [completeAll_eq _ _ (length_allPrefsW n es),
    completeAll_eq _ _ (length_allPrefsM n es.length),
    completeAll_eq _ _ (length_allPrefsD n es.length)]
  rfl

private theorem conv_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = threeDimensionalStableMatchingDec (conv (encodeE n es)) := by
  classical
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, conv_encodeE n es hr]
  simp only [and_iff_right hr, threeDimensionalStableMatchingDec, bitDecode_bitEncode,
    decide_eq_true_eq, to3GSM_wellFormed hr, true_and, to3GSM_feasible_iff hr,
    colorable_iff_exists_colProper hb]

/-- **SAT reduces to THREE-DIMENSIONAL STABLE MATCHING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Ng and Hirschberg (1991). -/
public theorem satDec_polyManyOneRed_threeDimensionalStableMatching :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeDimensionalStableMatchingDec := by
  refine ⟨conv ∘ reduceCol, isPolyTime_reduceCol.comp isPolyTime_conv, ?_⟩
  intro x
  apply (satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol]
    apply conv_correct
    intro e he
    exact (colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol]
    apply conv_correct
    decide

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalStableMatching
