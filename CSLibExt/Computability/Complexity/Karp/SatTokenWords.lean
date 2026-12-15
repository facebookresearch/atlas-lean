/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.SatTokenizer
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgram
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# Put SAT tokens onto a framed bit stack

The tokenizer produces the tokens in reverse order. Each token contributes a fixed piece of
canonical framed CNF encoding. Popping the tokens and prepending these pieces writes a forward
framed word to the destination, including all variable-name bits without interpreting a binary
name as a unary counter. The machine is linear in the number of tokens.
-/

@[expose] public section

namespace Cslib.Complexity.Karp.SatTokenWords

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin Cslib.Logic.LegacyPL Cslib.Complexity.SatVerifier Computability
open PolynomialEncoding.StackProgram.Code PolynomialEncoding.StackProgram.Code.Partial

/-- Quote a payload bit by preceding it with the continuation marker. -/
def quoteBits (xs : List Bool) : List Bool := xs.flatMap (fun b => [true, b])

/-- Fixed fragments of the canonical framed formula word. -/
def tokenWord : Sym → List Bool
  | .bit b => quoteBits (quoteBits [true, b])
  | .lit b => quoteBits (quoteBits [false, b] ++ [false])
  | .cl => [false]
  | _ => []

private theorem quoteBits_append (a b : List Bool) :
    quoteBits (a ++ b) = quoteBits a ++ quoteBits b := by
  simp [quoteBits]

private theorem nameTokens_word (w : List Bool) :
    ((w.map Sym.bit).flatMap tokenWord) = quoteBits (quoteBits (quoteBits w)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change tokenWord (.bit b) ++ (w.map Sym.bit).flatMap tokenWord =
      quoteBits (quoteBits ([true, b] ++ quoteBits w))
    rw [ih, quoteBits_append, quoteBits_append]
    rfl

private theorem litToks_word (l : Nat × Bool) :
    (litToks l).flatMap tokenWord = quoteBits (delimit (bitEncode l)) := by
  obtain ⟨j, b⟩ := l
  change ((encodeNat j).map Sym.bit ++ [Sym.lit b]).flatMap tokenWord =
    quoteBits (delimit (delimit (encodeNat j) ++ [b]))
  have hd (x : List Bool) : delimit x = quoteBits x ++ [false] := Emit3.delimit_eq x
  simp only [List.flatMap_append, List.flatMap_singleton, nameTokens_word, tokenWord, hd,
    quoteBits_append]
  simp [quoteBits, List.flatMap_assoc, List.append_assoc]

private theorem clauseBody_word (c : CNFClause) :
    (c.flatMap litToks).flatMap tokenWord = quoteBits (bitEncode c) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    change (litToks l ++ c.flatMap litToks).flatMap tokenWord =
      quoteBits (delimit (bitEncode l) ++ bitEncode c)
    rw [List.flatMap_append, litToks_word, ih, quoteBits_append]

/-- The fixed token fragments concatenate to exactly the canonical framed formula. -/
theorem toks_word (φ : CNF) : (toks φ).flatMap tokenWord = bitEncode φ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    change ((c.flatMap litToks ++ [Sym.cl]) ++ toks φ).flatMap tokenWord =
      delimit (bitEncode c) ++ bitEncode φ
    simp only [List.flatMap_append, List.flatMap_singleton, clauseBody_word, ih]
    rw [Emit3.delimit_eq]
    rfl

/-- Each token contributes no more than twelve bits. -/
theorem tokenWord_length_le (s : Sym) : (tokenWord s).length ≤ 12 := by
  cases s with
  | bit x | lit x | val x => cases x <;> decide
  | cl | dead => decide

/-- The framed formula has at most twelve bits per input token. -/
theorem framed_length_le (φ : CNF) : (bitEncode φ).length ≤ 12 * (toks φ).length := by
  rw [← toks_word]
  generalize toks φ = ts
  induction ts with
  | nil => simp
  | cons s ts ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    have h := tokenWord_length_le s
    omega

/-- Stack `false` contains symbols; stack `true` contains the emitted bits. -/
@[reducible] def Alphabet : Bool → Type
  | false => Sym
  | true => Bool

/-- The contents of the symbol and word stacks. -/
def store (ts : List Sym) (bits : List Bool) : Stores Alphabet
  | false => ts
  | true => bits

/-- The finite list of all atomic SAT stack symbols. -/
def symbols : List Sym :=
  [.bit false, .bit true, .lit false, .lit true, .cl, .val false, .val true, .dead]

/-- The dispatch alphabet includes every SAT symbol. -/
theorem mem_symbols (s : Sym) : s ∈ symbols := by
  cases s with
  | bit x | lit x | val x => cases x <;> decide
  | cl | dead => decide

/-- Pop a recognized symbol, emit its frame fragment, and choose the next label by symbol. -/
def dispatchTo {L : Type} (next : Sym → L) (stop : L) (alphabet : List Sym) :
    TM2.Stmt Alphabet L Bool :=
  alphabet.foldr (fun s elseDo => .peek false (fun _ o => decide (o = some s)) <|
    .branch id (.pop false (fun _ _ => false) (emitR true (tokenWord s) (next s))) elseDo)
    (.goto fun _ => stop)

/-- The finite token dispatch consumes exactly the matched symbol. -/
theorem dispatchTo_cons {L : Type} (next : Sym → L) (stop : L) {alphabet : List Sym} {s : Sym}
    (hs : s ∈ alphabet) (ts : List Sym) (bits : List Bool) (v : Bool) :
    TM2.stepAux (dispatchTo next stop alphabet) v (store (s :: ts) bits) =
      ⟨some (next s), false, store ts (tokenWord s ++ bits)⟩ := by
  induction alphabet generalizing v with
  | nil => exact (List.not_mem_nil hs).elim
  | cons a as ih =>
    by_cases h : s = a
    · subst a
      simp only [dispatchTo, List.foldr_cons, TM2.stepAux, store, List.head?_cons,
        decide_true, id_eq, Bool.cond_true, List.tail_cons, emitR, emit, stepAux_pushList,
        List.reverse_reverse]
      congr 1
      funext k
      cases k <;> rfl
    · have h' : s ∈ as := (List.mem_cons.mp hs).resolve_left h
      simpa [dispatchTo, TM2.stepAux, store, h] using ih h' false

/-- On an empty symbol stack the dispatch goes to the stop label without writing bits. -/
theorem dispatchTo_empty {L : Type} (next : Sym → L) (stop : L) (bits : List Bool) (v : Bool) :
    TM2.stepAux (dispatchTo next stop symbols) v (store [] bits) =
      ⟨some stop, false, store [] bits⟩ := by
  simp [dispatchTo, symbols, TM2.stepAux, store]

/-- A callable program that consumes the token stack and prepends the resulting word. -/
def frameTokens : Partial Alphabet Unit where
  Lab := Unit
  start := ()
  prog pc ret _ := dispatchTo (fun _ => pc ()) (ret (some ())) symbols

/-- The program uses one step per token plus one. The result is in forward order when the
source stack contains the reverse token sequence. -/
theorem frameTokens_run (ts : List Sym) (bits : List Bool) :
    Works frameTokens (ts.length + 1) (store ts bits)
      (some ((), store [] (ts.reverse.flatMap tokenWord ++ bits))) := by
  intro L M pc ret hm v
  have run (ts : List Sym) (bits : List Bool) (v : Bool) :
      Run M (ts.length + 1) ⟨some (pc ()), v, store ts bits⟩
        ⟨some (ret (some ())), false, store [] (ts.reverse.flatMap tokenWord ++ bits)⟩ := by
    induction ts generalizing bits v with
    | nil =>
      apply Run.single
      rw [hm ()]
      simpa only [frameTokens, List.reverse_nil, List.flatMap_nil, List.nil_append] using
        dispatchTo_empty (fun _ => pc ()) (ret (some ())) bits v
    | cons s ts ih =>
      have h₁ : Run M 1 ⟨some (pc ()), v, store (s :: ts) bits⟩
          ⟨some (pc ()), false, store ts (tokenWord s ++ bits)⟩ := by
        apply Run.single
        rw [hm ()]
        exact dispatchTo_cons (fun _ => pc ()) (ret (some ())) (mem_symbols s) ts bits v
      have h₂ := ih (tokenWord s ++ bits) false
      simpa only [List.length_cons, List.reverse_cons, List.flatMap_append,
        List.flatMap_singleton, List.append_assoc, Nat.add_left_comm 1] using h₁.trans h₂
  exact ⟨_, _, false, (run ts bits v).le le_rfl, rfl⟩

end Cslib.Complexity.Karp.SatTokenWords
