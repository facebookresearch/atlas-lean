/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.UnsafeUnitigs

/-!
# A repeat-boundary loss produces a misassembled unitig

With `k = 3`, the two reads of the same synthetic string `ACGGCATCGGCT` cover opposite ends of
its two copies of `CGGC`. The missing `TCG` and `GCA` remove the competing neighbors of the
repeat. Its full-graph maximal unitig lies properly inside a read-graph maximal unitig whose
spelling occurs neither in a sequenced segment nor in the whole string.

Source: derived here to illustrate A. Rahman and P. Medvedev, *Assembler artifacts include
misassembly because of unsafe unitigs and underassembly because of bidirected graphs*, Genome
Research 32 (2022), 1746–1753, https://doi.org/10.1101/gr.276601.122, Figure 3A–B and Methods,
“Safety of unitigs”. The source does not give this synthetic word or these read intervals.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.Assembly.UnsafeUnitigs

open CompactedDeBruijn (deBruijnAdj inDeg outDeg)
open DeBruijn (spell)
open DeBruijnJunctions (vertices)

private abbrev genome : List (Fin 4) := [0, 1, 2, 2, 1, 0, 3, 1, 2, 2, 1, 3]
private abbrev reads : Finset (ℕ × ℕ) := {(0, 5), (7, 12)}
private abbrev repeatWalk : List (List (Fin 4)) := [[1, 2, 2], [2, 2, 1]]
private abbrev readWalk : List (List (Fin 4)) := [[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 3]]
private abbrev fullKmers : Finset (List (Fin 4)) :=
  {[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 0], [1, 0, 3], [0, 3, 1], [3, 1, 2], [2, 1, 3]}
private abbrev observedKmers : Finset (List (Fin 4)) :=
  {[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 3]}

private theorem covered_left : IsCoveredInterval reads 3 (0, 5) :=
  ⟨[(0, 5)], by decide, by decide, rfl, rfl⟩

private theorem covered_right : IsCoveredInterval reads 3 (7, 12) :=
  ⟨[(7, 12)], by decide, by decide, rfl, rfl⟩

private theorem not_covered_across_gap : ¬IsCoveredInterval reads 3 (0, 12) := by
  intro h
  obtain ⟨r, hr, hl, hu⟩ := h.exists_read (by decide) (p := 4) (by decide) (by decide)
  exact (by decide : ∀ r ∈ reads, ¬(r.1 ≤ 4 ∧ 4 + 3 ≤ r.2)) r hr ⟨hl, hu⟩

private theorem sequenced_iff_mem (I : ℕ × ℕ) : IsSequencedInterval reads 3 I ↔ I ∈ reads := by
  rcases I with ⟨a, b⟩
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := h.1.mem_images
    have hstarts : a = 0 ∨ a = 7 := by simpa [reads] using ha
    have hends : b = 5 ∨ b = 12 := by simpa [reads] using hb
    rcases hstarts with rfl | rfl <;> rcases hends with rfl | rfl
    · decide
    · exact (not_covered_across_gap h.1).elim
    · have he := h.2 (0, 5) covered_left (by decide) le_rfl
      exact (by decide : (0, 5) ≠ (7, 5)) he |>.elim
    · decide
  · intro h
    have hmem : (a, b) = (0, 5) ∨ (a, b) = (7, 12) := by simpa [reads] using h
    rcases hmem with h | h
    · rw [h]
      refine ⟨covered_left, ?_⟩
      rintro ⟨c, d⟩ hJ hc _
      obtain ⟨_, hd⟩ := hJ.mem_images
      have hc0 : c = 0 := Nat.eq_zero_of_le_zero hc
      have hends : d = 5 ∨ d = 12 := by simpa [reads] using hd
      subst c
      rcases hends with rfl | rfl
      · rfl
      · exact (not_covered_across_gap hJ).elim
    · rw [h]
      refine ⟨covered_right, ?_⟩
      rintro ⟨c, d⟩ hJ _ hd
      obtain ⟨hcs, hds⟩ := hJ.mem_images
      have hstarts : c = 0 ∨ c = 7 := by simpa [reads] using hcs
      have hends : d = 5 ∨ d = 12 := by simpa [reads] using hds
      have hd12 : d = 12 := by simp at hd; omega
      subst d
      rcases hstarts with rfl | rfl
      · exact (not_covered_across_gap hJ).elim
      · rfl

private theorem segments_exact :
    sequencedSegments genome reads 3 = ({[0, 1, 2, 2, 1], [1, 2, 2, 1, 3]} :
      Finset (List (Fin 4))) := by
  calc
    sequencedSegments genome reads 3 = reads.image (window genome) := by
      ext S
      simp only [mem_sequencedSegments, sequenced_iff_mem, Finset.mem_image]
    _ = _ := by decide

private theorem maximal_of_end_degrees {α : Type*} [DecidableEq α]
    {K : Finset (List α)} {w : List (List α)} {u v : List α}
    (hw : IsUnitig K w) (hu : w[0]? = some u) (hv : w[w.length - 1]? = some v)
    (hi : inDeg K u ≠ 1) (ho : outDeg K v ≠ 1) : IsMaximalUnitig K w := by
  refine ⟨hw, ?_⟩
  rintro w' hw' ⟨l, r, rfl⟩
  rw [List.append_assoc] at hw' ⊢
  have hwpos : 0 < w.length := by
    cases w with
    | nil => exact (hw.1.1 rfl).elim
    | cons => simp
  have hl : l = [] := by
    by_contra hne
    have hp : 0 < l.length := by
      cases l with
      | nil => exact (hne rfl).elim
      | cons => simp
    have he : (l ++ (w ++ r))[l.length]? = some u := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_append_left hwpos, hu]
    exact hi (hw'.2.2.1 l.length (by simp; omega) hp u (by simp [he]))
  subst l
  simp only [List.nil_append] at hw' ⊢
  have hr : r = [] := by
    by_contra hne
    have hp : 0 < r.length := by
      cases r with
      | nil => exact (hne rfl).elim
      | cons => simp
    have he : (w ++ r)[w.length - 1]? = some v := by
      rw [List.getElem?_append_left (by omega : w.length - 1 < w.length), hv]
    exact ho (hw'.2.2.2 (w.length - 1) (by simp; omega) v (by simp [he]))
  simp [hr]

/-- **An unsafe repeat-boundary splice.** Use `A,C,G,T = 0,1,2,3`, `k = 3`, and the reads
`[0,5)` and `[7,12)` of `X = ACGGCATCGGCT`. Their maximal sequenced segments are `ACGGC` and
`CGGCT`. The repeat `CGGC` occurs at `[1,5)` and `[7,11)`. The full and measured graphs have the
`3`-mer sets `K` and `K'` displayed below. The competing neighbor `TCG` into `CGG` and `GCA`
out of `GGC` are in the full set but not the measured set. The two repeat ends have in- and
out-degree respectively `2` in the full graph and `1` in the measured graph.

The repeat walk `(CGG,GGC)` is maximal in the full graph and is a proper subwalk of the measured
maximal walk `(ACG,CGG,GGC,GCT)`. The longer walk is not a unitig in the full graph. Its spelling
`ACGGCT` is unsafe for the sequenced segments and is not a substring of the entire `X`.

Source: derived here, illustrating A. Rahman and P. Medvedev, Genome Research 32 (2022),
1746–1753, https://doi.org/10.1101/gr.276601.122, Figure 3A–B and Methods, “Safety of unitigs”. -/
theorem repeatBoundaryMisassembly :
    let X : List (Fin 4) := [0, 1, 2, 2, 1, 0, 3, 1, 2, 2, 1, 3]
    let R : Finset (ℕ × ℕ) := {(0, 5), (7, 12)}
    let S := sequencedSegments X R 3
    let K := vertices {X} 3
    let K' := vertices S 3
    let ψ : List (List (Fin 4)) := [[1, 2, 2], [2, 2, 1]]
    let w : List (List (Fin 4)) := [[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 3]]
    S = {[0, 1, 2, 2, 1], [1, 2, 2, 1, 3]} ∧
      window X (1, 5) = spell ψ ∧ window X (7, 11) = spell ψ ∧
      K = {[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 0], [1, 0, 3], [0, 3, 1], [3, 1, 2], [2, 1, 3]} ∧
      K' = {[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 3]} ∧
      [3, 1, 2] ∈ K \ K' ∧ [2, 1, 0] ∈ K \ K' ∧
      deBruijnAdj K [3, 1, 2] [1, 2, 2] ∧ deBruijnAdj K [2, 2, 1] [2, 1, 0] ∧
      inDeg K [1, 2, 2] = 2 ∧ outDeg K [2, 2, 1] = 2 ∧
      inDeg K' [1, 2, 2] = 1 ∧ outDeg K' [2, 2, 1] = 1 ∧
      IsMaximalUnitig K ψ ∧ IsMaximalUnitig K' w ∧ ψ <:+: w ∧ ψ ≠ w ∧
      ¬IsUnitig K w ∧ spell w = [0, 1, 2, 2, 1, 3] ∧ IsUnsafe S w ∧ ¬spell w <:+: X := by
  have hFull : vertices {genome} 3 = fullKmers := by decide
  have hObserved : vertices (sequencedSegments genome reads 3) 3 = observedKmers := by
    rw [segments_exact]
    decide
  have hRepeat : IsMaximalUnitig fullKmers repeatWalk :=
    maximal_of_end_degrees (u := [1, 2, 2]) (v := [2, 2, 1])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRead : IsMaximalUnitig observedKmers readWalk :=
    maximal_of_end_degrees (u := [0, 1, 2]) (v := [2, 1, 3])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hUnsafe : IsUnsafe (sequencedSegments genome reads 3) readWalk := by
    rw [segments_exact]
    decide
  dsimp only
  change _ ∧ _ ∧ _ ∧ vertices {genome} 3 = fullKmers ∧
    vertices (sequencedSegments genome reads 3) 3 = observedKmers ∧ _
  refine ⟨segments_exact, by decide, by decide, hFull, hObserved, ?_⟩
  rw [hFull, hObserved]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hRepeat, hRead, by decide, by decide, by decide, by decide, hUnsafe, by decide⟩

end Cslib.Bioinformatics.Assembly.UnsafeUnitigs
