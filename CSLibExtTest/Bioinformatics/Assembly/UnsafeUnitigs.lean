/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.UnsafeUnitigs

/-!
# Tests for unsafe unitigs under incomplete coverage

Concrete checks over the DNA bases `A, C, G, T`, encoded as `0, 1, 2, 3 : Fin 4`. The main
example is the source's Figure 2: the segments `CTTGG, CTTGACTT, TACTT, TGAC` with `k = 3`, whose
unitig `ACT → CTT → TTG` is unsafe, each segment satisfying a different case of Theorem 1. Further
checks evaluate the definitions directly with `decide` on small strings, including boundary
inputs for each of the four cases, check the perfect-coverage example `GAAG`, show two distinct
unsafe unitigs of `G_basic(sp_2(ACGA))` and of `G_basic(sp_2(ACGAC))`, whose graph is one circular
unitig, and build the sequenced segments of three reads on the genome `AACGTTT`. The `k`-mer set
`sp_k(𝒮)` is `DeBruijnJunctions.vertices 𝒮 k`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.UnsafeUnitigs

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers spell)
open Cslib.Bioinformatics.Assembly.CompactedDeBruijn (IsNonBranching IsCircular IsWalk)
open Cslib.Bioinformatics.Assembly.DeBruijnJunctions (vertices)

/-! ### The source's Figure 2 -/

/-- **Figure 2 segments.** The sequenced segments `CTTGG, CTTGACTT, TACTT, TGAC`, encoded with
`A, C, G, T = 0, 1, 2, 3`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Safety of unitigs), Figure 2. -/
def fig2 : Finset (List (Fin 4)) :=
  {[1, 3, 3, 2, 2], [1, 3, 3, 2, 0, 1, 3, 3], [3, 0, 1, 3, 3], [3, 2, 0, 1]}

/-- **Figure 2 unitig.** The unitig `ACT → CTT → TTG` of `G_basic(sp_3(fig2))`. -/
def w₂ : List (List (Fin 4)) := [[0, 1, 3], [1, 3, 3], [3, 3, 2]]

-- `sp_3` of the segments.
example : vertices fig2 3 =
    {[0, 1, 3], [1, 3, 3], [2, 0, 1], [3, 0, 1], [3, 2, 0], [3, 2, 2], [3, 3, 2]} := by
  decide

example : IsUnitig (vertices fig2 3) w₂ := by
  decide

-- `w₂` spells `ACTTG`, a substring of no segment.
example : spell w₂ = [0, 1, 3, 3, 2] := by
  decide

example : IsUnsafe fig2 w₂ := by
  decide

-- `CTTGG` starts at `CTT = x₁` and never returns (case 2); `CTTGACTT` starts at `CTT` and ends at
-- `CTT`, both twice (case 4); `TACTT` ends at `CTT` (case 3); `TGAC` has no `k`-mer of `w₂`
-- (case 1).
example : UnsafeCase 3 w₂ [1, 3, 3, 2, 2] ∧ UnsafeCase 3 w₂ [1, 3, 3, 2, 0, 1, 3, 3] ∧
    UnsafeCase 3 w₂ [3, 0, 1, 3, 3] ∧ UnsafeCase 3 w₂ [3, 2, 0, 1] := by
  decide

-- Theorem 1 gives the four cases from unsafety.
example : ∀ S ∈ fig2, UnsafeCase 3 w₂ S :=
  (isUnsafe_iff (by decide) (by decide : IsUnitig (vertices fig2 3) w₂)).1 (by decide)

-- The unitig `CTT → TTG` is safe (`CTTGG` contains `CTTG`), and `CTTGG` is in none of the cases.
example : IsUnitig (vertices fig2 3) [[1, 3, 3], [3, 3, 2]] := by
  decide

example : ¬IsUnsafe fig2 [[1, 3, 3], [3, 3, 2]] ∧
    ¬UnsafeCase 3 [[1, 3, 3], [3, 3, 2]] [1, 3, 3, 2, 2] := by
  decide

-- `ACT → CTT` is safe: `TACTT` contains `ACTT` and is in none of the cases.
example : IsUnitig (vertices fig2 3) [[0, 1, 3], [1, 3, 3]] := by
  decide

example : ¬IsUnsafe fig2 [[0, 1, 3], [1, 3, 3]] ∧
    ¬UnsafeCase 3 [[0, 1, 3], [1, 3, 3]] [3, 0, 1, 3, 3] := by
  decide

-- `TAC → ACT` is no unitig: `ACT` also has the in-neighbor `GAC`.
example : ¬IsUnitig (vertices fig2 3) [[3, 0, 1], [0, 1, 3]] := by
  decide

-- A maximal unitig extends `CTT → TTG`.
example : ¬IsMaximalUnitig (vertices fig2 3) [[1, 3, 3], [3, 3, 2]] := fun h =>
  absurd (h.2 w₂ (by decide) (by decide)) (by decide)


/-- **Test strings.** `GAAG`, `ACGAC`, `ACGA` and `ACGT`, encoded with `A, C, G, T = 0, 1, 2, 3`.
-/
def gaag : List (Fin 4) := [2, 0, 0, 2]

-- `ACGAC`.
def acgac : List (Fin 4) := [0, 1, 2, 0, 1]

-- `ACGA`.
def acga : List (Fin 4) := [0, 1, 2, 0]

-- `ACGT`.
def acgt : List (Fin 4) := [0, 1, 2, 3]

/-! ### Occurrences, `k`-mer sets, periodic cycles and unitigs -/

-- Occurrences overlap: `AA` occurs twice in `AAA`; the empty word occurs at every position.
example : occ ([0, 0, 0] : List (Fin 4)) [0, 0] = 2 ∧ occ [1, 3, 3, 2, 0, 1, 3, 3] [1, 3, 3] = 2 ∧
    occ [1, 3, 3, 2, 0, 1, 3, 3] [3, 3, 2] = 1 ∧ occ [0] [0, 0] = 0 ∧
    occ [1, 2] ([] : List (Fin 4)) = 3 := by
  decide

-- A string shorter than `k` has no `k`-mer.
example : vertices {gaag} 2 = {[2, 0], [0, 0], [0, 2]} ∧
    vertices ({[0, 1]} : Finset (List (Fin 4))) 3 = ∅ := by
  decide

-- `CG → GA → AC → CG → GA` loops past its start, and so does `AA → AA → AA`; a simple cycle, one
-- vertex, a path that leaves its cycle and the loop `AA → AA` taken once are no periodic cycles.
example : IsPeriodicCycle ([[1, 2], [2, 0], [0, 1], [1, 2], [2, 0]] : List (List (Fin 4))) := by
  decide

example : ¬IsPeriodicCycle ([[1, 2], [2, 0], [0, 1], [1, 2]] : List (List (Fin 4))) := by
  decide

example : ¬IsPeriodicCycle ([[1, 2]] : List (List (Fin 4))) ∧
    ¬IsPeriodicCycle ([[1, 2], [2, 0], [1, 2], [0, 1]] : List (List (Fin 4))) := by
  decide

example : IsPeriodicCycle ([[0, 0], [0, 0], [0, 0]] : List (List (Fin 4))) ∧
    ¬IsPeriodicCycle ([[0, 0], [0, 0]] : List (List (Fin 4))) := by
  decide

-- `G_basic(sp_2(ACGAC))` is the cycle `AC → CG → GA → AC`: the simple cycle is a unitig, the walk
-- that loops on is not, and `CG → AC` is no walk.
example : IsUnitig (vertices {acgac} 2) [[1, 2], [2, 0], [0, 1], [1, 2]] := by
  decide

example : ¬IsUnitig (vertices {acgac} 2) [[1, 2], [2, 0], [0, 1], [1, 2], [2, 0]] := by
  decide

example : IsUnitig (vertices {acgac} 2) [[1, 2]] ∧
    ¬IsUnitig (vertices {acgac} 2) [[1, 2], [0, 1]] ∧
    ¬IsUnitig (vertices {acgac} 2) [] := by
  decide

-- In `G_basic(sp_2(GAAG))` the loop `AA → AA` gives `AA` in- and out-degree `2`: `GA → AA` and
-- `AA → AG` are no unitigs, `AG → GA` is.
example : ¬IsUnitig (vertices {gaag} 2) [[2, 0], [0, 0]] ∧
    ¬IsUnitig (vertices {gaag} 2) [[0, 0], [0, 2]] ∧
    ¬IsUnitig (vertices {gaag} 2) [[0, 0], [0, 0]] := by
  decide

example : IsUnitig (vertices {gaag} 2) [[0, 2], [2, 0]] ∧
    IsUnitig (vertices {gaag} 2) [[0, 0]] := by
  decide

-- The degrees of the endpoints are free: `AC` has in-degree `0` in `G_basic(sp_2(ACGT))`, and the
-- last vertex `TTG` of `w₂` has out-degree `2`.
example : IsUnitig (vertices {acgt} 2) [[0, 1], [1, 2]] := by
  decide

-- `AC → CG → GT` is a maximal unitig of `G_basic(sp_2(ACGT))`: `AC` has no in-neighbor and `GT`
-- no out-neighbor.
example : IsMaximalUnitig (vertices {acgt} 2) [[0, 1], [1, 2], [2, 3]] := by
  refine ⟨by decide, fun w' hw' hinf => ?_⟩
  obtain ⟨l₁, l₂, rfl⟩ := hinf
  have hch := hw'.1.2.2
  have hmem := hw'.1.2.1
  have hin : ∀ x ∈ vertices {acgt} 2,
      ¬CompactedDeBruijn.deBruijnAdj (vertices {acgt} 2) x [0, 1] := by
    decide
  have hout : ∀ x ∈ vertices {acgt} 2,
      ¬CompactedDeBruijn.deBruijnAdj (vertices {acgt} 2) [2, 3] x := by
    decide
  have h₁ : l₁ = [] := by
    rcases List.eq_nil_or_concat l₁ with h | ⟨l, u, rfl⟩
    · exact h
    · exfalso
      rw [List.concat_eq_append, List.append_assoc] at hch
      exact hin u (hmem u (by simp))
        ((List.isChain_append.1 hch).2.2 u (by simp) [0, 1] (by simp))
  have h₂ : l₂ = [] := by
    rcases l₂ with _ | ⟨v, l⟩
    · rfl
    · exfalso
      exact hout v (hmem v (by simp))
        ((List.isChain_append.1 hch).2.2 [2, 3] (by simp) v (by simp))
  simp [h₁, h₂]

-- `TTG → TGG` leaves `TTG`, whose out-degree is `2`.
example : ¬IsUnitig (vertices fig2 3) [[3, 3, 2], [3, 2, 2]] := by
  decide

-- A period whose first round repeats a vertex does not count.
example :
    ¬IsPeriodicCycle ([[0, 0], [0, 0], [1, 1], [0, 0], [0, 0], [1, 1]] : List (List (Fin 4))) := by
  decide


/-! ### The four cases on small inputs -/

-- Case 3 at `j = 0`: `CA` ends at `x₀ = CA`. Case 2 at `i = m`: `AG` starts at `x₁ = AG`.
example : UnsafeCase 2 ([[1, 0], [0, 2]] : List (List (Fin 4))) [1, 0] ∧
    UnsafeCase 2 ([[1, 0], [0, 2]] : List (List (Fin 4))) [0, 2] := by
  decide

-- Case 1 needs every vertex outside `S`: `AAC` contains `AC`, its last `k`-mer, but `AC` is the
-- last vertex of `w`, so case 3 fails too.
example : ¬UnsafeCase 2 ([[2, 1], [0, 1]] : List (List (Fin 4))) [0, 0, 1] := by
  decide

example : UnsafeCase 2 ([[0, 2]] : List (List (Fin 4))) [1, 1] := by
  decide

-- `AA` occurs twice in `AAA`, which starts and ends at it: no case holds with `x₀ = x₁ = AA`.
example : ¬UnsafeCase 2 ([[0, 0], [0, 0]] : List (List (Fin 4))) [0, 0, 0] := by
  decide

-- The first vertex and the last are excluded from cases 2 and 3: `GG` starts and ends at
-- `x₀ = x_m`.
example : ¬UnsafeCase 2 ([[2, 2]] : List (List (Fin 4))) [2, 2] := by
  decide

-- `GAC` starts at `x₀ = GA` and ends at `x₁ = AC`: case 2 needs `pre` at `i ≥ 1`, case 3 `suf` at
-- `j ≤ m - 1`.
example : ¬UnsafeCase 2 ([[2, 0], [0, 1]] : List (List (Fin 4))) [2, 0, 1] := by
  decide

-- Case 2 counts the occurrences of the first `k`-mer `CA` of `CAAA` (once), not of its last `AA`.
example : UnsafeCase 2 ([[2, 1], [1, 0]] : List (List (Fin 4))) [1, 0, 0, 0] := by
  decide

-- Case 3 counts the occurrences of the last `k`-mer `AC` of `AACAC` (twice), not of its first
-- `AA`: the unitig `AC → CA` of `G_basic(sp_2(AACAC))` is safe and in none of the cases.
example : IsUnitig (vertices {[0, 0, 1, 0, 1]} 2) [[0, 1], [1, 0]] ∧
    ¬IsUnsafe {[0, 0, 1, 0, 1]} [[0, 1], [1, 0]] ∧
    ¬UnsafeCase 2 ([[0, 1], [1, 0]] : List (List (Fin 4))) [0, 0, 1, 0, 1] := by
  decide

-- Case 4 needs exactly two occurrences: `GG` occurs three times in `GGGGAAA`, and `AA` three
-- times in `GGGAAAA`.
example : ¬UnsafeCase 2 ([[2, 2], [2, 2], [0, 0], [0, 0]] : List (List (Fin 4)))
    [2, 2, 2, 2, 0, 0, 0] := by
  decide

example : ¬UnsafeCase 2 ([[1, 1], [2, 2], [0, 0], [1, 1]] : List (List (Fin 4)))
    [2, 2, 2, 0, 0, 0, 0] := by
  decide

-- Case 4 with `i = j = 1`: `AGAG` starts and ends at `x₁ = AG`, twice each; the unitig
-- `GA → AG → GA` of `G_basic(sp_2(AGAG))` spells `GAGA`.
example : UnsafeCase 2 ([[2, 0], [0, 2], [2, 0]] : List (List (Fin 4))) [0, 2, 0, 2] := by
  decide

example : IsUnitig (vertices {[0, 2, 0, 2]} 2) [[2, 0], [0, 2], [2, 0]] ∧
    IsUnsafe {[0, 2, 0, 2]} [[2, 0], [0, 2], [2, 0]] := by
  decide

-- Case 4 with `i < j`: `ACGACG` starts at `x₁ = AC` and ends at `x₂ = CG`, twice each; the unitig
-- `GA → AC → CG → GA` of `G_basic(sp_2(ACGACG))` spells `GACGA`.
example : UnsafeCase 2 ([[2, 0], [0, 1], [1, 2], [2, 0]] : List (List (Fin 4)))
      [0, 1, 2, 0, 1, 2] ∧
    IsUnitig (vertices {[0, 1, 2, 0, 1, 2]} 2) [[2, 0], [0, 1], [1, 2], [2, 0]] ∧
    IsUnsafe {[0, 1, 2, 0, 1, 2]} [[2, 0], [0, 1], [1, 2], [2, 0]] := by
  decide


/-! ### Perfect coverage -/

-- `G_basic(sp_2(GAAG))`: the unitig `AG → GA` spells `AGA`, which is not in `GAAG`; `GAAG` starts
-- at `GA = x₁` and ends at `AG = x₀`, each once (the first condition of Corollary 1).
example : IsUnsafe {gaag} [[0, 2], [2, 0]] ∧ occ gaag (gaag.take 2) = 1 ∧
    occ gaag (gaag.drop (gaag.length - 2)) = 1 ∧ gaag.take 2 = [2, 0] ∧
    gaag.drop (gaag.length - 2) = [0, 2] := by
  decide

example : ¬IsUnsafe {gaag} [[2, 0], [0, 0]] := by
  decide

-- `G_basic(sp_2(ACGA))` is the cycle `AC → CG → GA → AC`; its unitigs `CG → GA → AC` and
-- `GA → AC → CG` spell `CGAC` and `GACG`, neither a substring of `ACGA`, so two unitigs are unsafe
-- (they repeat no vertex, so this holds however the source's periodic-cycle clause is read), while
-- `AC → CG → GA` spells `ACGA` itself.
example : IsUnitig (vertices {acga} 2) [[1, 2], [2, 0], [0, 1]] ∧
    IsUnitig (vertices {acga} 2) [[2, 0], [0, 1], [1, 2]] ∧
    IsUnsafe {acga} [[1, 2], [2, 0], [0, 1]] ∧ IsUnsafe {acga} [[2, 0], [0, 1], [1, 2]] ∧
    IsUnitig (vertices {acga} 2) [[0, 1], [1, 2], [2, 0]] ∧
    ¬IsUnsafe {acga} [[0, 1], [1, 2], [2, 0]] := by
  decide

-- `G_basic(sp_2(ACGAC))` is one circular unitig, and two of its rotations are unsafe: the
-- uniqueness theorem `eq_of_isMaximalUnitig_of_not_infix` assumes no circular unitig.
example : IsNonBranching (vertices {acgac} 2) [[1, 2], [2, 0], [0, 1]] ∧
    IsCircular (vertices {acgac} 2) [[1, 2], [2, 0], [0, 1]] := by
  decide

example : IsUnitig (vertices {acgac} 2) [[1, 2], [2, 0], [0, 1], [1, 2]] ∧
    IsUnitig (vertices {acgac} 2) [[2, 0], [0, 1], [1, 2], [2, 0]] ∧
    IsUnsafe {acgac} [[1, 2], [2, 0], [0, 1], [1, 2]] ∧
    IsUnsafe {acgac} [[2, 0], [0, 1], [1, 2], [2, 0]] ∧
    ¬IsUnsafe {acgac} [[0, 1], [1, 2], [2, 0], [0, 1]] := by
  decide


/-! ### Sequenced segments of reads -/

/-- **Test genome and reads.** The genome `AACGTTT` and the read intervals `[0, 4)`, `[2, 6)`,
`[5, 7)`, with strings `AACG`, `CGTT` and `TT`. With `k = 3` the first two overlap in `2 = k - 1`
positions and the last two in one. -/
def genome : List (Fin 4) := [0, 0, 1, 2, 3, 3, 3]

-- The reads of `genome`.
def reads : Finset (ℕ × ℕ) := {(0, 4), (2, 6), (5, 7)}

example : ReadLink 3 (0, 4) (2, 6) ∧ ¬ReadLink 3 (2, 6) (5, 7) ∧ ¬ReadLink 3 (2, 6) (0, 4) ∧
    ¬ReadLink 3 (0, 6) (2, 4) ∧ ReadLink 1 (0, 3) (3, 5) ∧ ¬ReadLink 2 (0, 3) (3, 5) := by
  decide

example : window genome (0, 6) = [0, 0, 1, 2, 3, 3] ∧ window genome (5, 7) = [3, 3] ∧
    reads.image (window genome) = {[0, 0, 1, 2], [1, 2, 3, 3], [3, 3]} := by
  decide

-- A read that starts earlier does not follow.
example : ¬ReadLink 3 (2, 5) (0, 6) := by
  decide

-- Only `[5, 7)` ends at `7`, and it follows no read but itself, so `[0, 7)` is not covered.
example : ¬IsCoveredInterval reads 3 (0, 7) := by
  rintro ⟨rs, hR, hch, ha, hb⟩
  have h7 : ∀ y ∈ reads, y.2 = 7 → y = (5, 7) := by decide
  have step : ∀ x ∈ reads, ReadLink 3 x (5, 7) → x = (5, 7) := by decide
  have all : ∀ l : List (ℕ × ℕ), (∀ r ∈ l, r ∈ reads) → ∀ y, y = (5, 7) →
      (y :: l).IsChain (flip (ReadLink 3)) → ∀ r ∈ l, r = (5, 7) := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      intro hl y hy hc r hr
      obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.1 hc
      have hx : x = (5, 7) := step x (hl x (by simp)) (hy ▸ hxy)
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hx
      · exact ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) x hx hc' r hr
  have hc := List.isChain_reverse.2 hch
  rcases h : rs.reverse with _ | ⟨y, l⟩
  · rw [List.reverse_eq_nil_iff] at h
    simp [h] at ha
  · rw [h] at hc
    have hmem : ∀ r ∈ y :: l, r ∈ rs := fun r hr => List.mem_reverse.1 (by rw [h]; exact hr)
    have hlast : rs.getLast? = some y := by rw [← List.head?_reverse, h]; rfl
    rw [hlast] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    have hy := h7 y (hR y (hmem y (by simp))) hb
    obtain ⟨z, hz, hz1⟩ := Option.map_eq_some_iff.1 ha
    have hzmem : z ∈ y :: l := by
      rw [← h]
      exact List.mem_reverse.2 (List.mem_of_mem_head? hz)
    have hz57 : z = (5, 7) := by
      rcases List.mem_cons.1 hzmem with rfl | hz'
      · exact hy
      · exact all l (fun r hr => hR r (hmem r (List.mem_cons_of_mem _ hr))) y hy hc z hz'
    rw [hz57] at hz1
    exact absurd hz1 (by decide)

private theorem covered_0_6 : IsCoveredInterval reads 3 (0, 6) :=
  ⟨[(0, 4), (2, 6)], by decide, by decide, rfl, rfl⟩

example : IsCoveredInterval reads 3 (5, 7) :=
  ⟨[(5, 7)], by decide, by decide, rfl, rfl⟩

-- `1` starts no read.
example : ¬IsCoveredInterval reads 3 (1, 6) := fun h => by
  have := h.mem_images
  revert this
  decide

-- The window `[4, 7)` lies in no read, so no interval `[a, b)` with `a ≤ 4 < 7 ≤ b` is covered.
private theorem not_covered {J : ℕ × ℕ} (h1 : J.1 ≤ 4) (h2 : 7 ≤ J.2) :
    ¬IsCoveredInterval reads 3 J :=
  fun h => by
    obtain ⟨r, hr, hr1, hr2⟩ := h.exists_read (by decide) (p := 4) h1 (by omega)
    have key : ∀ r ∈ reads, ¬(r.1 ≤ 4 ∧ 4 + 3 ≤ r.2) := by decide
    exact key r hr ⟨hr1, hr2⟩

private theorem sequenced_0_6 : IsSequencedInterval reads 3 (0, 6) := by
  refine ⟨covered_0_6, fun J hJ h1 h2 => ?_⟩
  obtain ⟨hs, he⟩ := hJ.mem_images
  have h7 : J.2 ≠ 7 := fun h7 => not_covered (by simp at h1; omega) (by omega) hJ
  have key : ∀ a ∈ reads.image Prod.fst, ∀ b ∈ reads.image Prod.snd, a ≤ 0 → 6 ≤ b → b ≠ 7 →
      (a, b) = (0, 6) := by decide
  exact key J.1 hs J.2 he h1 h2 h7

example : IsSequencedInterval reads 3 (5, 7) := by
  refine ⟨⟨[(5, 7)], by decide, by decide, rfl, rfl⟩, fun J hJ h1 h2 => ?_⟩
  obtain ⟨hs, he⟩ := hJ.mem_images
  have h5 : 4 < J.1 := by
    by_contra h
    exact not_covered (by omega) h2 hJ
  have key : ∀ a ∈ reads.image Prod.fst, ∀ b ∈ reads.image Prod.snd, 4 < a → a ≤ 5 → 7 ≤ b →
      (a, b) = (5, 7) := by decide
  exact key J.1 hs J.2 he h5 h1 h2

-- `[2, 6)` is covered but extends to the left.
example : ¬IsSequencedInterval reads 3 (2, 6) := fun h =>
  absurd (h.2 (0, 6) covered_0_6 (by decide) le_rfl) (by decide)

-- `[0, 4)` is covered but not maximal.
example : ¬IsSequencedInterval reads 3 (0, 4) := fun h =>
  absurd (h.2 (0, 6) covered_0_6 le_rfl (by decide)) (by decide)

example : window genome (0, 6) ∈ sequencedSegments genome reads 3 := by
  classical
  unfold sequencedSegments
  exact Finset.mem_image.2 ⟨(0, 6), Finset.mem_filter.2 ⟨by decide, sequenced_0_6⟩, rfl⟩

-- The read string `AACG` is no segment: only `[0, 4)` has it as string, and it is not maximal.
example : window genome (0, 4) ∉ sequencedSegments genome reads 3 := by
  classical
  unfold sequencedSegments
  intro h
  obtain ⟨I, hI, he⟩ := Finset.mem_image.1 h
  obtain ⟨hIp, hIs⟩ := Finset.mem_filter.1 hI
  have key : ∀ I ∈ reads.image Prod.fst ×ˢ reads.image Prod.snd,
      window genome I = window genome (0, 4) → I = (0, 4) := by decide
  rw [key I hIp he] at hIs
  exact absurd (hIs.2 (0, 6) covered_0_6 le_rfl (by decide)) (by decide)

-- The segments have the `k`-mers of the reads.
example : vertices (sequencedSegments genome reads 3) 3 =
    {[0, 0, 1], [0, 1, 2], [1, 2, 3], [2, 3, 3]} := by
  rw [vertices_sequencedSegments (by decide) (by decide)]
  decide

end Cslib.Bioinformatics.Assembly.UnsafeUnitigs
