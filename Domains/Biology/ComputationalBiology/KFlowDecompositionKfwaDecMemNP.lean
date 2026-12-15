/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.KFlowWeightAssignmentTop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairProjection

/-!
# k-Flow Weight Assignment belongs to NP

`kfwaDec_mem_NP` follows from the certificate characterization `kfwaDec_iff` of
`Domains.Biology.ComputationalBiology.KFlowWeightAssignmentCheck` and from the polynomial-time
computability of its check, `isPolyTime_kfwaCheck`.

## Proof sketch

A certificate lists, for each arc, a tail rank and a head rank, and for each entry of the
prescribed paths, read path by path, a weight, a tail and a head. The ranks certify that the arcs
form an `s`–`t` DAG; the entries certify that the paths are `s`–`t` walks whose weights decompose
the flow. `kfwaDec_iff` bounds the certificates by `30 (|x| + 1) ^ 2`.

The check is polynomial-time: `kfwaCheck x w` splits (`kfwaCheck_eq`) into

* the decoding tests `xValid x` and `wValid w` and the column extractors `xEnc x` and `wEnc w`,
  finite-state scans that take polynomial time by closure
  (`Domains.Biology.ComputationalBiology.KFlowWeightAssignmentScan`). `xEnc x` lists sixteen
  columns: copies of `[s]` and `[t]`, of the arc tails, heads and flows and of the path entries,
  and the marks of the entries that start a path and of the empty paths. `wEnc w` lists nine
  columns: the ranks, weights, tails and heads, some twice;
* `colsOk (xEnc x) (wEnc w)`, decided by a two-input Turing machine
  (`Domains.Biology.ComputationalBiology.KFlowWeightAssignmentTop`), which
  `Cslib.Complexity.Host.isPolyTime_verifier` makes a polynomial-time function. The machine
  decodes each column with `Cslib.Complexity.PolynomialEncoding.ListNatMachine` and runs four
  phases on the canonical encodings: the walks along the paths, the positions of the entries, the
  arc pairs (a loop over the arcs with an inner loop over all arcs) and the flows (a loop over the
  arcs with a binary counter and a ripple-carry adder over the entries). Each phase takes a number
  of steps polynomial in the length of its columns, and together they compute `ok`
  (`colsSem_xCols`).

Source: K. Kloster, P. Kuinke, M. P. O'Brien, F. Reidl, F. Sánchez Villaamil, B. D. Sullivan and
A. van der Poel, *A practical fpt algorithm for Flow Decomposition and transcript assembly*,
arXiv:1706.07851 (v3, 2017), Theorem 16, which states that k-Flow Weight Assignment is
NP-complete and proves the hardness; the membership argument is derived here.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KFlowWeightAssignment

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding Scan
open Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Top
open Cslib.Complexity.PolynomialEncoding.StreamScan

theorem decN_eq {k : ℕ} {x : List Bool} {ds : List (List ℕ)}
    (h : bitDecode (α := List (List ℕ)) x = some ds) (hk : ds.length = k) : decN k x = some ds := by
  simp [decN, h, hk]

/- **The certificate check, split.** `kfwaCheck x w` holds exactly when `x` and `w` decode and the
verifier machine accepts their columns. -/
theorem kfwaCheck_eq (x w : List Bool) :
    kfwaCheck x w = (xValid x && wValid w && colsOk (xEnc x) (wEnc w)) := by
  rw [xValid_eq, wValid_eq]
  unfold kfwaCheck
  cases hx : bitDecode (α := Domains.Biology.ComputationalBiology.FlowDecomposition.NetworkCode ×
      List (List ℕ)) x with
  | none => rfl
  | some d =>
    obtain ⟨⟨s, t, A⟩, P⟩ := d
    cases hw : bitDecode (α := Cert) w with
    | none => rfl
    | some c =>
      have h₁ := decN_eq (k := 16) (xEnc_decode hx) (by simp [xCols])
      have h₂ := decN_eq (k := 9) (wEnc_decode hw) (by simp [wCols])
      simp [colsOk, h₁, h₂, colsSem_xCols]

theorem isPolyTime_snd' {f : List Bool → Bool} (hf : IsPolyTime f) :
    IsPolyTime fun q : List Bool × List Bool => f q.2 :=
  (isPolyTime_swap.comp Cslib.Complexity.isPolyTime_fst).comp hf

/-- **The certificate check is computable in polynomial time.** The certificate check
`kfwaCheck`, as a function of the pair `(x, w)` of bit strings, is computable in polynomial time.

Source: derived here. -/
theorem isPolyTime_kfwaCheck : IsPolyTime fun q : List Bool × List Bool => kfwaCheck q.1 q.2 := by
  have h₁ : IsPolyTime fun q : List Bool × List Bool => xValid q.1 :=
    Cslib.Complexity.isPolyTime_fst.comp polyXValid
  have h₂ : IsPolyTime fun q : List Bool × List Bool => wValid q.2 := isPolyTime_snd' polyWValid
  have h₃ : IsPolyTime fun q : List Bool × List Bool => colsOk (xEnc q.1) (wEnc q.2) := by
    have a := polyXEnc.map_fst
    have b := isPolyTime_swap.comp
      (polyWEnc.map_fst.comp isPolyTime_swap)
    exact (b.comp a).comp isPolyTime_colsOk
  simpa [kfwaCheck_eq] using polyCombinePair (polyCombinePair h₁ h₂) h₃

end Domains.Biology.ComputationalBiology.KFlowWeightAssignment

namespace WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

open Domains.Biology.ComputationalBiology.FlowDecomposition
open Domains.Biology.ComputationalBiology.KFlowWeightAssignment

/-- **k-Flow Weight Assignment belongs to NP.** A yes-instance of the k-Flow Weight Assignment
problem `kfwaDec` has a polynomially bounded certificate checkable in polynomial time.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Theorem 16. -/
public theorem kfwaDec_mem_NP : kfwaDec ∈ Cslib.Complexity.NP :=
  ⟨witnessBound, fun q => kfwaCheck q.1 q.2, isPolyTime_kfwaCheck, kfwaDec_iff⟩

end WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted
