/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGridDefs

import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Gadgets
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# NP-hardness of DOMINATING SET on partial grid graphs

Proves `sat3Dec_polyManyOneRed_dominatingSetPartialGrid`: 3SAT reduces in polynomial time to
DOMINATING SET on partial grid graphs (`dominatingSetPartialGridDec`).

The proof composes the polynomial-time reduction from `sat3Dec` to dense CNF-SAT (`denseSatDec`,
via `sat3Dec_npComplete` and `denseSatDec_npHard`) with a direct two-stage polynomial-time
reduction from `denseSatDec` to `dominatingSetPartialGridDec`:

* Stage 1 (`PadDense.padDense`) maps a dense CNF bitstring `w` with decoded formula `φ` and
  `n = ⌊|w| / 2⌋` to the empty string when `φ = []`, and otherwise to the unary-header padded
  incidence matrix `1^n 0 1^|φ| 0 paddedBits n φ`.
* Stage 2 (`EmitGrid.emitGrid`) maps the empty or malformed header to the canonical encoding of
  the trivial yes-instance `(1, [], 1)` (the single-vertex partial grid with budget `1`), and maps
  `1^n 0 1^m 0 bits` to the canonical encoding of `gridInstance m n bits`: an `m × (2n)` partial
  grid of constant-size crossover-and-OR tiles (`16 × 12`, `87` vertices, budget `29` per tile)
  mounted above `n` constant-size variable gadgets (`32 × 6`, `41` vertices, budget `14` per
  variable). Every variable gadget outputs mutually exclusive positive and negative literal rails,
  each tile forwards its vertical literal signal and ORs it into the horizontal clause signal when
  its incidence bit is set, and the rightmost column omits the escape edge so every clause must
  receive a true literal.

For a geometric reduction from 3SAT to DOMINATING SET on induced grid graphs, see M. de Berg,
H. L. Bodlaender, S. Kisfaludi-Bak, D. Marx, and T. C. van der Zanden, *A framework for
exponential-time-hypothesis-tight algorithms and lower bounds in geometric intersection graphs*,
SIAM Journal on Computing 49 (2020), 1291-1331, arXiv:1803.10633, Theorem 32.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Gadgets
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid

private def reduceDense (w : List Bool) : List Bool :=
  emitGrid (padDense w)

private theorem reduceDense_poly : IsPolyTime reduceDense :=
  isPolyTime_padDense.comp isPolyTime_emitGrid

private theorem reduceDense_correct (w : List Bool) :
    denseSatDec w = dominatingSetPartialGridDec (reduceDense w) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, dominatingSetPartialGridDec, reduceDense]
  rw [decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  by_cases hφ : decodeCNF w = []
  · have hp : padDense w = [] := by simp [padDense, hφ]
    have he : emitGrid (padDense w) = bitEncode trivialYesInstance := by
      rw [hp]; rfl
    rw [he, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨fun _ => ⟨trivialYes_wellFormed, trivialYes_feasible⟩,
      fun _ => ⟨[], fun c hc => by rw [hφ] at hc; simp at hc⟩⟩
  · obtain ⟨hm, hpos⟩ := decodeCNF_nonempty_length (w := w) (by simp [hφ])
    have hcl := decodeCNF_clause_length_le w
    have hp : padDense w =
        List.replicate (w.length / 2) true ++ false ::
          (List.replicate (decodeCNF w).length true ++ false ::
            paddedBits (w.length / 2) (decodeCNF w)) := by
      simp [padDense, hφ]
    have he : emitGrid (padDense w) =
        bitEncode (gridInstance (decodeCNF w).length (w.length / 2)
          (paddedBits (w.length / 2) (decodeCNF w))) := by
      rw [hp, emitGrid, parseHeader_padded hpos hm]
    rw [he, bitDecode_bitEncode, decide_eq_true_eq]
    have hwf := gridInstance_wellFormed hm hpos (paddedBits (w.length / 2) (decodeCNF w))
    have hiff := gridInstance_feasible_iff (φ := decodeCNF w) (n := w.length / 2) hm hpos hcl
    exact ⟨fun hsat => ⟨hwf, hiff.mpr hsat⟩, fun ⟨_, hfeas⟩ => hiff.mp hfeas⟩

private theorem denseSatDec_polyManyOneRed_dominatingSetPartialGrid :
    PolyManyOneRed denseSatDec dominatingSetPartialGridDec :=
  ⟨reduceDense, reduceDense_poly, reduceDense_correct⟩

/-- **3SAT reduces to DOMINATING SET on partial grid graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Clark, Colbourn and Johnson (1990); de Berg et al. (2020);
ISGCI (`gc_440`); Garey and Johnson (1979), [GT2]. -/
public theorem sat3Dec_polyManyOneRed_dominatingSetPartialGrid :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec dominatingSetPartialGridDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard
    Cslib.Complexity.Karp.sat3Dec Cslib.Complexity.Karp.sat3Dec_npComplete.1).trans
    denseSatDec_polyManyOneRed_dominatingSetPartialGrid

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid
