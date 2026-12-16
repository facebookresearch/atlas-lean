/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedKColorabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierSpec

/-!
# GRAPH K-COLORABILITY belongs to NP for every fixed K

This module proves `fixedKColorabilityDec_mem_NP`: for every fixed number of colors `k`, the
decision problem `fixedKColorabilityDec k` belongs to NP. The wanted theorem
`fixedKColorability_mem_NP`, stated for `k ≥ 4`, follows from it.

An instance of the problem for `k` colors is a GRAPH COLORING instance `(n, E, K)` whose number of
colors `K` is `k`. So a certificate for GRAPH COLORING, checked by the polynomial-time verifier of
`GraphColoring.Verification.graphColoringDec_mem_NP`, together with a check that the number field
of the input decodes to `k`, gives the certificates for `fixedKColorabilityDec k`.

The bits of a natural number decode to `k` exactly when they are the binary code of `k`, or, when
the bit below its leading `1` is `0`, that code without its final bit, since the decoder reads a
missing leading bit as `1`. Each of the two comparisons is a finite-state scan, so the check takes
polynomial time.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FixedKColorability

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.SatVerifier (encodeNat_decodeNat_eq_iff)
open GraphColoring (GraphColoringInstance)

/-! ### Comparing a bit string with a constant -/

-- One step of the comparison with `c`: state `some i` means that the bits read so far are the
-- first `i` bits of `c`, and `none` that they are not a prefix of `c`.
private def eqStep (c : List Bool) :
    Option (Fin (c.length + 1)) → Bool → Option (Fin (c.length + 1)) × List Bool
  | some i, b =>
    (if h : i.val < c.length then (if c[i.val] = b then some ⟨i.val + 1, by omega⟩ else none)
      else none, [])
  | none, _ => (none, [])

private def eqFinish (c : List Bool) : Option (Fin (c.length + 1)) → List Bool
  | some i => if i.val = c.length then [true] else []
  | none => []

private theorem scan_eqStep_none (c : List Bool) :
    ∀ u : List Bool, scan (eqStep c) (eqFinish c) none u = []
  | [] => rfl
  | _ :: u => scan_eqStep_none c u

private theorem scan_eqStep_some (c : List Bool) :
    ∀ (u : List Bool) (i : Fin (c.length + 1)),
      scan (eqStep c) (eqFinish c) (some i) u = if u = c.drop i.val then [true] else []
  | [], i => by
    have hi := i.isLt
    by_cases h : i.val = c.length
    · simp [scan, eqFinish, h]
    · have hne : c.drop i.val ≠ [] := by simp [List.drop_eq_nil_iff]; omega
      simp [scan, eqFinish, h, Ne.symm hne]
  | b :: u, i => by
    by_cases h : i.val < c.length
    · rw [List.drop_eq_getElem_cons h]
      by_cases hb : c[i.val] = b
      · simp only [scan, eqStep, h, hb, dite_true, ite_true, List.nil_append]
        rw [scan_eqStep_some c u]
        simp
      · simp only [scan, eqStep, h, hb, dite_true, ite_false, List.nil_append,
          scan_eqStep_none, List.cons.injEq]
        rw [ite_eq_right (fun h' => hb h'.1.symm)]
    · have hd : c.drop i.val = [] := by simp [List.drop_eq_nil_iff]; omega
      simp [scan, eqStep, h, hd, scan_eqStep_none]

-- Whether a bit string is `c`.
private def eqConst (c s : List Bool) : Bool :=
  (scan (eqStep c) (eqFinish c) (some 0) s).headD false

private theorem eqConst_eq (c s : List Bool) : eqConst c s = decide (s = c) := by
  rw [eqConst, scan_eqStep_some]
  by_cases h : s = c <;> simp [h]

private theorem isPolyTime_eqConst (c : List Bool) : IsPolyTime (eqConst c) :=
  (polyScan _ _ _).comp (isPolyTime_dup.comp (isPolyTime_heads fun b _ => b))

/-! ### The bits that decode to a number -/

-- Appending `true` to bits that end in `false` does not change the number they decode to: the
-- decoder reads a missing leading bit as `1`.
private theorem decodeNat_append_true {s : List Bool} (h : s.getLast? = some false) :
    decodeNat (s ++ [true]) = decodeNat s := by
  have e := Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode s
  rw [Cslib.Complexity.FramedCNF.normalizeNat, ite_eq_left h] at e
  rw [e, decode_encodeNat]

-- The binary code of `k` without its final bit, when the bit below the leading `1` is `0`, and
-- the binary code itself otherwise.
private def altCode (k : ℕ) : List Bool :=
  if (encodeNat k).dropLast.getLast? = some false then (encodeNat k).dropLast else encodeNat k

private theorem decodeNat_eq_iff (k : ℕ) (s : List Bool) :
    decodeNat s = k ↔ s = encodeNat k ∨ s = altCode k := by
  have hcode : encodeNat k = [] ∨ (encodeNat k).getLast? = some true := by
    rw [← encodeNat_decodeNat_eq_iff, decode_encodeNat]
  constructor
  · rintro rfl
    rcases hs : s.getLast? with _ | b
    · left
      rw [List.getLast?_eq_none_iff.mp hs]
      rfl
    · cases b
      · right
        have ht : encodeNat (decodeNat s) = s ++ [true] := by
          rw [← decodeNat_append_true hs]
          exact (encodeNat_decodeNat_eq_iff _).2 (Or.inr (by simp))
        have hd : (encodeNat (decodeNat s)).dropLast = s := by rw [ht]; simp
        rw [altCode, hd, ite_eq_left hs]
      · left
        exact ((encodeNat_decodeNat_eq_iff s).2 (Or.inr hs)).symm
  · rintro (rfl | h)
    · exact decode_encodeNat k
    · rw [altCode] at h
      split_ifs at h with hc
      · subst h
        rcases hcode with hn | hl
        · rw [hn] at hc
          simp at hc
        · have hsplit : (encodeNat k).dropLast ++ [true] = encodeNat k := by
            obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
            rw [hys, List.dropLast_concat]
          rw [← decodeNat_append_true hc, hsplit, decode_encodeNat]
      · rw [h, decode_encodeNat]

/-! ### The check on the number of colors -/

-- The bits of the number of colors of an encoded instance `(n, E, K)`: the rest after the first
-- two frames.
private def colorsField (x : List Bool) : List Bool := field false true (field false true x)

-- Whether the number of colors of an encoded instance decodes to `k`.
private def colorsTest (k : ℕ) (x : List Bool) : Bool :=
  eqConst (encodeNat k) (colorsField x) || eqConst (altCode k) (colorsField x)

private theorem colorsTest_eq (k : ℕ) (x : List Bool) :
    colorsTest k x = decide (decodeNat (colorsField x) = k) := by
  rw [colorsTest, eqConst_eq, eqConst_eq, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, decide_eq_true_eq, decodeNat_eq_iff]

private theorem isPolyTime_colorsTest (k : ℕ) : IsPolyTime (colorsTest k) := by
  have hf : IsPolyTime colorsField := (polyField false true).comp (polyField false true)
  exact IsPolyTime.combine (· || ·) (hf.comp (isPolyTime_eqConst _))
    (hf.comp (isPolyTime_eqConst _))

-- On every input, the problem for `k` colors is GRAPH COLORING together with the check that the
-- number of colors decodes to `k`.
private theorem fixedKColorabilityDec_eq (k : ℕ) (x : List Bool) :
    fixedKColorabilityDec k x = (GraphColoring.graphColoringDec x && colorsTest k x) := by
  classical
  delta fixedKColorabilityDec GraphColoring.graphColoringDec
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => rfl
  | some i =>
    obtain ⟨n, es, K⟩ := i
    obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hd
    obtain ⟨q, c, rfl, -, hc⟩ := decoded_pair_parts hr
    have hK : decodeNat c = K := by
      change some (decodeNat c) = some K at hc
      exact Option.some.inj hc
    have hfield : colorsField (delimit p ++ (delimit q ++ c)) = c := by
      simp [colorsField, field_delimit]
    rw [colorsTest_eq, hfield, hK, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff,
      decide_eq_true_iff, decide_eq_true_iff, WellFormed]
    tauto

/-- **GRAPH $k$-COLORABILITY belongs to NP for every number of colors $k$.** Let $k$ be a natural
number. An instance is a finite simple graph $G = (V, E)$, encoded as a bit string together with
the number of colors, which must equal $k$; every other bit string is a no-instance. The instance
is a yes-instance when $G$ is $k$-colorable: some map $f : V \to \{1, \dots, k\}$ has
$f(u) \ne f(v)$ for every edge $\{u, v\} \in E$. This decision problem belongs to NP: a
yes-instance has a polynomially bounded certificate checkable in polynomial time. This holds for
every $k$, including $k \le 3$.

Source: derived here. -/
public theorem fixedKColorabilityDec_mem_NP (k : ℕ) :
    fixedKColorabilityDec k ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := GraphColoring.Verification.graphColoringDec_mem_NP
  refine ⟨p, fun q => R q && colorsTest k q.1,
    polyCombinePair hR (isPolyTime_fst.comp (isPolyTime_colorsTest k)), fun x => ?_⟩
  rw [fixedKColorabilityDec_eq, Bool.and_eq_true, hiff x]
  constructor
  · rintro ⟨⟨w, hw, hRw⟩, hc⟩
    exact ⟨w, hw, by simp [hRw, hc]⟩
  · rintro ⟨w, hw, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨⟨w, hw, h.1⟩, h.2⟩

-- `_hk` is kept from the wanted statement, whose page is about `K ≥ 4`; the proof does not need
-- it, as `fixedKColorabilityDec_mem_NP` holds for every `k`.
/-- **GRAPH K-COLORABILITY belongs to NP for every fixed `K ≥ 4`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem fixedKColorability_mem_NP (k : ℕ) (_hk : 4 ≤ k) :
    fixedKColorabilityDec k ∈ Cslib.Complexity.NP :=
  fixedKColorabilityDec_mem_NP k

end MetaMathlibExt.Complexity.NPComplete.FixedKColorability
