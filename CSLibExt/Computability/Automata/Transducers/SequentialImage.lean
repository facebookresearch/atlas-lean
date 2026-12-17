/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.Sequential
import CSLibExt.Computability.Languages.Finite
import CSLibExt.Computability.Languages.RegularHomImage

/-!
# Images under sequential transducers

`sequential_transducer_image_isRegular` proves that a finite-state sequential transducer with a
finite input alphabet maps a regular language to a regular language of outputs. The construction
recognizes runs whose letters are tagged by the current state before mapping them to output words.

## References

- D. Micciancio, *Nondeterministic FST*, UCSD CSE 105 (Winter 2015), §1, Corollary 1,
  <https://cseweb.ucsd.edu/classes/wi15/cse105-b/nfst.pdf>.
- J. Berstel, *Transductions and Context-Free Languages* (1979), Chapter II, Theorem 2.1
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.Automata.SequentialTransducerImageWanted

open scoped Computability

open SequentialTransducer

variable {Q I O P : Type*} (S : SequentialTransducer Q I O) (D : DFA I P)

-- Tag each input letter with the transducer state immediately before it is read.
private def traceWord (q : Q) : List I → List (Q × I)
  | [] => []
  | a :: xs => (q, a) :: traceWord (S.step q a).1 xs

private def emit (t : Q × I) : List O := (S.step t.1 t.2).2

private theorem emit_trace (q : Q) (xs : List I) :
    ((traceWord S q xs).map (emit S)).flatten = S.runOut q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih => simp [traceWord, emit, runOut_cons, ih, List.map_cons]

-- An inconsistent tag sends the automaton to the sink. The chosen final state controls
-- the final output word, which is not part of the letter-by-letter homomorphism.
private noncomputable def traceDFA (r : Q) : DFA (Q × I) (Option (Q × P)) := by
  classical
  exact {
    start := some (S.start, D.start)
    step := fun s t => s.bind fun (q, p) =>
      if t.1 = q then some ((S.step q t.2).1, D.step p t.2) else none
    accept := {s | ∃ p ∈ D.accept, s = some (r, p)} }

open scoped Classical in
private theorem eval_trace (r q : Q) (p : P) (ts : List (Q × I)) :
    (traceDFA S D r).evalFrom (some (q, p)) ts =
      if ts = traceWord S q (ts.map Prod.snd) then
        some (S.runState q (ts.map Prod.snd), D.evalFrom p (ts.map Prod.snd)) else none := by
  classical
  have sink (w : List (Q × I)) : (traceDFA S D r).evalFrom none w = none := by
    induction w with
    | nil => rfl
    | cons t w ih => exact ih
  induction ts generalizing q p with
  | nil => simp [traceWord, runState_nil]
  | cons t ts ih =>
    obtain ⟨s, a⟩ := t
    by_cases h : s = q
    · subst s
      simpa [DFA.evalFrom_cons, traceWord, traceDFA, runState_cons] using
        ih (S.step q a).1 (D.step p a)
    · simpa [DFA.evalFrom_cons, traceWord, traceDFA, h] using sink ts

private theorem map_trace (q : Q) (xs : List I) : (traceWord S q xs).map Prod.snd = xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih => simp [traceWord, ih]

private theorem trace_accepts (r : Q) (ts : List (Q × I)) :
    ts ∈ (traceDFA S D r).accepts ↔ ts = traceWord S S.start (ts.map Prod.snd) ∧
      S.runState S.start (ts.map Prod.snd) = r ∧ ts.map Prod.snd ∈ D.accepts := by
  classical
  change (∃ p ∈ D.accept, (traceDFA S D r).evalFrom (some (S.start, D.start)) ts = some (r, p)) ↔ _
  simp only [eval_trace]
  split_ifs with h
  · rw [and_iff_right h]
    simp [DFA.mem_accepts, DFA.eval, and_comm]
  · simp [h]

/-- **Regular languages are preserved under forward sequential transduction.** For a sequential
transducer with finitely many states and a finite input alphabet, the outputs of accepted inputs
from a regular language form a regular language. The output alphabet need not be finite.

Source: J. Berstel, *Transductions and Context-Free Languages* (1979), Chapter II, Theorem 2.1
(not read; unverified).

Source: D. Micciancio, *Nondeterministic FST*, UCSD CSE 105 lecture notes (Winter 2015), §1,
Corollary 1, <https://cseweb.ucsd.edu/classes/wi15/cse105-b/nfst.pdf>, states regularity of the
image for finite alphabets. The version with an arbitrary output alphabet, a set of accepting
states, a fixed initial output, and state-dependent final outputs is proved here. -/
theorem sequential_transducer_image_isRegular {State In Out : Type*}
    [Finite State] [Finite In] (S : SequentialTransducer State In Out) {L : Language In}
    (hL : L.IsRegular) :
    Language.IsRegular ({ys : List Out | ∃ xs ∈ L, S.Translates xs ys} : Language Out) := by
  classical
  obtain ⟨P, _, D, rfl⟩ := hL
  let _ := Fintype.ofFinite State
  let U (r : State) : Language Out :=
    (fun ts => (ts.map (emit S)).flatten) '' (traceDFA S D r).accepts
  have reg (r : State) : (U r).IsRegular :=
    Cslib.Language.IsRegular.homImage (_root_.Language.isRegular_iff.mpr
      ⟨_, inferInstance, traceDFA S D r, rfl⟩) _
  let V (r : State) : Language Out := ({S.initOut} * U r) * {S.finalOut r}
  have eq : ({ys : List Out | ∃ xs ∈ D.accepts, S.Translates xs ys} : Language Out) =
      ⨆ r ∈ S.accept, V r := by
    apply Set.ext
    intro ys
    change (∃ xs ∈ D.accepts, S.Translates xs ys) ↔ ys ∈ (⨆ r ∈ S.accept, V r)
    simp only [_root_.Language.mem_iSup, V, _root_.Language.mem_mul,
      _root_.Language.mem_singleton]
    constructor
    · rintro ⟨xs, hx, hr, rfl⟩
      refine ⟨_, hr, _, ⟨_, rfl, _, ?_, rfl⟩, _, rfl, rfl⟩
      refine ⟨traceWord S S.start xs, ?_, emit_trace S _ _⟩
      apply (trace_accepts S D _ _).2
      simp [map_trace, hx]
    · rintro ⟨r, hr, _, ⟨_, rfl, _, ⟨ts, hts, rfl⟩, rfl⟩, _, rfl, rfl⟩
      obtain ⟨htrace, hend, hin⟩ := (trace_accepts S D r ts).mp hts
      refine ⟨ts.map Prod.snd, hin, hend ▸ hr, ?_⟩
      rw [hend, ← emit_trace, ← htrace]
  rw [eq]
  exact Cslib.Language.IsRegular.iSup fun r _ => Cslib.Language.IsRegular.mul
    (Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.singleton_word _) (reg r))
    (Cslib.Language.IsRegular.singleton_word _)

end Cslib.Automata.SequentialTransducerImageWanted
