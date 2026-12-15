/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterLengths
public import CSLibExt.Computability.Complexity.Karp.ColorComplete

/-! # Valid intermediate graphs in the SAT-to-MWER construction

The existing SAT-to-coloring reduction produces a valid unary graph for every SAT word,
including the fixed complete graph used when SAT decoding fails. The MWER host charges its
real input-copy, cleanup and halt phases using the existing host's stack-length bound.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt.TM2Program Cslib.Complexity.Karp

-- Every intermediate graph is valid, including the output for malformed SAT input.
theorem reduceCol_valid_graph (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
  cases hx : Cslib.CookLevin.decodeCNF x with
  | none =>
    refine ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], ?_, ?_⟩
    · simp [reduceCol, hx, noCol]
    · simp
  | some φ =>
    refine ⟨(colSt φ).next, (colSt φ).em.reverse, ?_, ?_⟩
    · simp [reduceCol, hx, toCol]
    · intro e he
      exact colSt_em_lt φ e (by simpa using he)

-- The real graph-emitter component, with finite stacks, alphabets and labels.
noncomputable abbrev emitterComp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

-- A quadratic bound for complete valid physical graph words, before host overhead.
noncomputable def validPoly : Polynomial ℕ := Polynomial.C 100000 * (Polynomial.X + 1) ^ 2

-- This is a word-specific host run, not a claim that every graph word has been analyzed.
theorem valid_host_run (n : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    RunLe (Cslib.Complexity.Host.rprog emitterComp .X .O Cslib.Complexity.SatVerifier.Sym.bit
        .readN .done)
      ((Cslib.Complexity.Host.rtime emitterComp .X .O Cslib.Complexity.SatVerifier.Sym.bit
        .readN .done validPoly).eval (encodeE n es).length)
      ⟨some (.ph .m1), false, update (fun _ => []) .inp (encodeE n es)⟩
      ⟨none, false, update (fun _ => []) (.comp .O) (MetaMathlibExt.BitstringEncoding.bitEncode
        (instanceOfGraph n es))⟩ := by
  have hcore : ∃ v U, RunLe prog (validPoly.eval (encodeE n es).length)
      ⟨some .readN, false, update (fun _ => []) .X
        ((encodeE n es).map Cslib.Complexity.SatVerifier.Sym.bit)⟩
      ⟨some .done, v, U⟩ ∧ U .O =
        MetaMathlibExt.BitstringEncoding.bitEncode (instanceOfGraph n es) := by
    obtain ⟨U, hr, ho⟩ := run_valid_graph_canonical n es hes false
    refine ⟨false, U, ?_, ho⟩
    have hb := validTime_length_le n es
    have hs : prefixState 0 (cnt true n ++ false :: edgeWords es) =
        update (fun k : K => ([] : List (Γ k))) K.X
          ((encodeE n es).map Cslib.Complexity.SatVerifier.Sym.bit) := by
      funext k
      cases k <;> simp [prefixState, encodeE, edgeWords, cnt, inputBits]
      rfl
    rw [hs] at hr
    exact hr.mono (by simpa [validTime, validPoly, encodeE, edgeWords, edgeWord, cnt,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)
  simpa using Cslib.Complexity.Host.rprog_run_at (c := emitterComp) (cX := K.X) (cO := K.O)
    (gX := Cslib.Complexity.SatVerifier.Sym.bit) (start := Lab.readN) (done := Lab.done)
    (Equiv.refl _) (MetaMathlibExt.BitstringEncoding.bitEncode (instanceOfGraph n es))
    validPoly rfl (encodeE n es) (by simpa [emitterComp] using hcore)

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
