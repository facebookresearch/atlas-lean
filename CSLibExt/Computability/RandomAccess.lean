/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.TuringMachine.Computable
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Random-access Boolean machines

A finite multi-stack machine with a read-only, randomly accessible Boolean oracle, its
configurations, one-step semantics, fuel-bounded runs recording the adaptive read transcript,
and the evaluation of an output bit from a binary-encoded input with random access to a seed.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Computability.RandomAccess

/-- A finite multi-stack machine with a read-only, randomly accessible Boolean oracle.
The address stack holds a binary natural number. At a read label, one oracle bit is
returned to the finite control; all address manipulation uses ordinary stack instructions. -/
structure RandomAccessMachine extends Turing.TM2ComputableAux Bool Bool where
  finiteAlphabet : ∀ k : tm.K, Finite (tm.Γ k)
  addressStack : tm.K
  addressAlphabet : tm.Γ addressStack ≃ Bool
  readLabel : tm.Λ → Option (tm.σ → Bool → tm.σ × tm.Λ)

/-- A configuration with the remaining statement exposed, so each primitive costs one step. -/
structure Configuration (M : RandomAccessMachine) where
  code : Option M.tm.Stmt
  state : M.tm.σ
  stk : (k : M.tm.K) → List (M.tm.Γ k)

/-- Execute one local primitive or one random-access read, recording the queried address. -/
def step (M : RandomAccessMachine) (r : ℕ → Bool)
    (c : Configuration M) : Configuration M × Option ℕ :=
  match c.code with
  | none => (c, none)
  | some (.push k f q) =>
      ({ c with
          code := some q
          stk := Function.update c.stk k (f c.state :: c.stk k) }, none)
  | some (.peek k f q) =>
      ({ c with code := some q, state := f c.state (c.stk k).head? }, none)
  | some (.pop k f q) =>
      ({ c with
          code := some q
          state := f c.state (c.stk k).head?
          stk := Function.update c.stk k (c.stk k).tail }, none)
  | some (.load f q) => ({ c with code := some q, state := f c.state }, none)
  | some (.branch f q₁ q₂) =>
      ({ c with code := some (if f c.state then q₁ else q₂) }, none)
  | some (.goto f) =>
      let l := f c.state
      match M.readLabel l with
      | none => ({ c with code := some (M.tm.m l) }, none)
      | some receive =>
          let j := Computability.decodeNat ((c.stk M.addressStack).map M.addressAlphabet)
          let v := receive c.state (r j)
          ({ c with code := some (.goto fun _ => v.2), state := v.1 }, some j)
  | some .halt => ({ c with code := none }, none)

/-- Run for at most the supplied number of primitive steps; return the output bit and
the adaptive read transcript only after halting with a singleton Boolean output. -/
def run (M : RandomAccessMachine) (r : ℕ → Bool) :
    ℕ → Configuration M → Option (Bool × List ℕ)
  | fuel, c =>
      match c.code with
      | none =>
          match (c.stk M.tm.k₁).map M.outputAlphabet with
          | [b] => some (b, [])
          | _ => none
      | some _ =>
          match fuel with
          | 0 => none
          | fuel + 1 =>
              let next := step M r c
              (run M r fuel next.1).map fun p => (p.1, next.2.toList ++ p.2)

/-- Interpret a finite seed as a read-only oracle, with zero padding outside its length. -/
def seedOracle (m : ℕ) (r : Fin m → Bool) (j : ℕ) : Bool :=
  if h : j < m then r ⟨j, h⟩ else false

/-- Evaluate an output bit from the canonically binary-encoded output length and index,
with random access to the seed: on success it returns the output bit together with the list of
queried addresses, and it returns `none` when the fuel runs out before halting or the halted
output is not a single bit. -/
def eval (M : RandomAccessMachine) (m : ℕ) (r : Fin m → Bool) (N i t : ℕ) :
    Option (Bool × List ℕ) :=
  run M (seedOracle m r) t
    { code := some (.goto fun _ => M.tm.main)
      state := M.tm.initialState
      stk := (Turing.initList M.tm
        ((MetaMathlibExt.BitstringEncoding.bitEncode (N, i)).map M.inputAlphabet.symm)).stk }

end Cslib.Computability.RandomAccess
