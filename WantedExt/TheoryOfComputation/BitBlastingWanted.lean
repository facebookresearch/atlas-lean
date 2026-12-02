/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Bit-blasting fixed-width bit-vector formulas
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.SAT.Tseitin.Basic
public import CSLibExt.Logics.Propositional.CNF.Basic
public import CSLibExt.Logics.Propositional.Legacy.Defs

@[expose] public section

namespace Cslib.Logic.BitBlastingWanted

open Cslib.Logic.LegacyPL

/-- **Propositional atoms for bit-blasting.** The atom `bot` is falsum; `bit n` is the
`n`-th propositional variable. The `w` bits of the `i`-th bit-vector variable are the
atoms `bit (i * w + j)` for `j < w`. -/
inductive BVAtom where
  /-- Falsum. -/
  | bot : BVAtom
  /-- The `n`-th propositional variable. -/
  | bit : ℕ → BVAtom
  deriving DecidableEq

/-- Falsum is `bot`. -/
instance : Bot BVAtom := ⟨.bot⟩

/-- `bot` is the default atom. -/
instance : Inhabited BVAtom := ⟨.bot⟩

/-- **Exclusive-or of two propositions.** `xorProp a b` is `(a ∨ b) ∧ ¬(a ∧ b)`, where
negation is implication into falsum. -/
def xorProp (a b : Proposition BVAtom) : Proposition BVAtom :=
  (a ∨ b) ∧ ((a ∧ b) → (⊥ : Proposition BVAtom))

/-- **Exclusive-or of three propositions.** -/
def xor3Prop (a b c : Proposition BVAtom) : Proposition BVAtom :=
  xorProp (xorProp a b) c

/-- **Majority (carry) of three propositions.** `majProp a b c` holds exactly when at least
two of `a`, `b`, `c` hold; it is the carry-out of a full adder. -/
def majProp (a b c : Proposition BVAtom) : Proposition BVAtom :=
  (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)

/-- **Bi-implication of two propositions.** -/
def iffProp (a b : Proposition BVAtom) : Proposition BVAtom :=
  (a → b) ∧ (b → a)

/-- **Conjunction of a list of propositions.** The empty conjunction is truth. -/
def ands : List (Proposition BVAtom) → Proposition BVAtom
  | [] => (⊤ : Proposition BVAtom)
  | p :: ps => p ∧ ands ps

/-- **Disjunction of a list of propositions.** The empty disjunction is falsum. -/
def ors : List (Proposition BVAtom) → Proposition BVAtom
  | [] => (⊥ : Proposition BVAtom)
  | p :: ps => p ∨ ors ps

/-- **Ripple-carry carries.** `rippleCarry a b k` is the proposition expressing the carry
into bit position `k` when adding the `w`-bit vectors of propositions `a` and `b` with a
ripple-carry adder: carry `0` is falsum, and carry `k + 1` is the majority of the two
operand bits at `k` and the carry at `k` (positions at or above `w` contribute no new
carry). -/
def rippleCarry {w : ℕ} (a b : Fin w → Proposition BVAtom) : ℕ → Proposition BVAtom
  | 0 => (⊥ : Proposition BVAtom)
  | n + 1 =>
    if h : n < w then
      majProp (a ⟨n, h⟩) (b ⟨n, h⟩) (rippleCarry a b n)
    else rippleCarry a b n

/-- **Bitwise equality above position `k`.** `eqAbove a b k` is the conjunction of
`a j ↔ b j` over all positions `j` with `k < j < w`. -/
def eqAbove {w : ℕ} (a b : Fin w → Proposition BVAtom) (k : ℕ) : Proposition BVAtom :=
  ands (((List.finRange w).filter (fun j => decide (k < j.val))).map
    (fun j => iffProp (a j) (b j)))

/-- **Unsigned-less-than comparator circuit.** `ultProp a b` holds exactly when the `w`-bit
vector `a` is strictly below `b` in unsigned order: for some position `k`, `a` has `0` and
`b` has `1` at `k` while all positions above `k` agree. -/
def ultProp {w : ℕ} (a b : Fin w → Proposition BVAtom) : Proposition BVAtom :=
  ors ((List.finRange w).map fun k =>
    ((a k → (⊥ : Proposition BVAtom)) ∧ b k ∧ eqAbove a b k.val))

/-- **Quantifier-free bit-vector terms** over `nVars` variables of width `w`: variables,
constants, addition (modulo `2 ^ w`), and bitwise `∧`, `∨`, `¬`. -/
inductive BVTerm (nVars w : ℕ) where
  /-- Variable `i`. -/
  | var : Fin nVars → BVTerm nVars w
  /-- Constant value. -/
  | const : BitVec w → BVTerm nVars w
  /-- Addition modulo `2 ^ w`. -/
  | add : BVTerm nVars w → BVTerm nVars w → BVTerm nVars w
  /-- Bitwise conjunction. -/
  | and : BVTerm nVars w → BVTerm nVars w → BVTerm nVars w
  /-- Bitwise disjunction. -/
  | or : BVTerm nVars w → BVTerm nVars w → BVTerm nVars w
  /-- Bitwise negation. -/
  | not : BVTerm nVars w → BVTerm nVars w

/-- **Evaluation of a bit-vector term.** Variables read the assignment; `+` is `BitVec`
addition, hence modulo `2 ^ w`; the rest are the bitwise operations. -/
def BVTerm.eval {w nVars : ℕ} : BVTerm nVars w → (Fin nVars → BitVec w) → BitVec w
  | .var i, assign => assign i
  | .const v, _ => v
  | .add s t, assign => s.eval assign + t.eval assign
  | .and s t, assign => s.eval assign &&& t.eval assign
  | .or s t, assign => s.eval assign ||| t.eval assign
  | .not s, assign => ~~~(s.eval assign)

/-- **Bit-blasting of a term.** `BVTerm.bits t j` is the proposition for bit `j` of `t`:
variable bits are distinct propositional variables (`bit (i * w + j)`), constants are
truth or falsum according to their value, addition uses the ripple-carry adder
(`rippleCarry`), and bitwise operations act pointwise. -/
def BVTerm.bits {w nVars : ℕ} : BVTerm nVars w → Fin w → Proposition BVAtom
  | .var i, j => .atom (BVAtom.bit (i.val * w + j.val))
  | .const v, j =>
    if v.toNat.testBit j.val then (⊤ : Proposition BVAtom) else (⊥ : Proposition BVAtom)
  | .add s t, j => xor3Prop (bits s j) (bits t j) (rippleCarry (bits s) (bits t) j.val)
  | .and s t, j => bits s j ∧ bits t j
  | .or s t, j => bits s j ∨ bits t j
  | .not s, j => (bits s j → (⊥ : Proposition BVAtom))

/-- **Quantifier-free bit-vector formulas**: equalities and unsigned `<` comparisons of
terms, closed under `¬`, `∧`, `∨`. -/
inductive BVFormula (nVars w : ℕ) where
  /-- Equality of two terms. -/
  | eq : BVTerm nVars w → BVTerm nVars w → BVFormula nVars w
  /-- Unsigned strictly-less-than of two terms. -/
  | ult : BVTerm nVars w → BVTerm nVars w → BVFormula nVars w
  /-- Negation. -/
  | not : BVFormula nVars w → BVFormula nVars w
  /-- Conjunction. -/
  | and : BVFormula nVars w → BVFormula nVars w → BVFormula nVars w
  /-- Disjunction. -/
  | or : BVFormula nVars w → BVFormula nVars w → BVFormula nVars w

/-- **Evaluation of a bit-vector formula** under an assignment of width-`w` values to the
variables: equality is `BitVec` equality and `<` is unsigned comparison (`BitVec.ult`). -/
def BVFormula.eval {w nVars : ℕ} :
    BVFormula nVars w → (Fin nVars → BitVec w) → Bool
  | .eq s t, assign => s.eval assign == t.eval assign
  | .ult s t, assign => (s.eval assign).ult (t.eval assign)
  | .not φ, assign => !(φ.eval assign)
  | .and φ ψ, assign => φ.eval assign && ψ.eval assign
  | .or φ ψ, assign => φ.eval assign || ψ.eval assign

/-- **Propositional circuit of a formula.** Equalities become the conjunction of the
bitwise bi-implications, unsigned `<` becomes the comparator circuit (`ultProp`), and
the connectives map to their propositional counterparts (negation via implication into
falsum). -/
def BVFormula.circuit {w nVars : ℕ} : BVFormula nVars w → Proposition BVAtom
  | .eq s t =>
    ands ((List.finRange w).map fun j => iffProp (s.bits j) (t.bits j))
  | .ult s t => ultProp (s.bits) (t.bits)
  | .not φ => (circuit φ → (⊥ : Proposition BVAtom))
  | .and φ ψ => circuit φ ∧ circuit ψ
  | .or φ ψ => circuit φ ∨ circuit ψ

/-- **Bit-blasted CNF.** The Tseitin CNF (`tseitinBot`) of the formula's propositional
circuit, with falsum made false. -/
def bitblastCNF {nVars w : ℕ} (φ : BVFormula nVars w) (ι : BVAtom → ℕ) : CNF :=
  Proposition.tseitinBot ι φ.circuit

/-- **Bit-blasting is equisatisfiable.** Fix a width `w ≥ 1`. Every quantifier-free
bit-vector formula over terms built from variables, constants, addition modulo `2 ^ w`
and bitwise `∧`, `∨`, `¬`, with equality and unsigned `<` comparisons, translates — by
representing each term by `w` propositional variables (`BVTerm.bits`), addition by the
ripple-carry adder circuit (`rippleCarry`), unsigned comparison by the comparator
circuit (`ultProp`), and the resulting circuit by the Tseitin transformation
(`bitblastCNF`, via `Proposition.tseitinBot`) — to a CNF that is satisfiable
(`CNFSat`) if and only if the bit-vector formula holds (`BVFormula.eval`) under some
assignment of width-`w` values. The map `ι` from atoms to variable indices must be
injective; this is the standard hypothesis of the underlying Tseitin
equisatisfiability result (`Cslib.Logic.LegacyPL.Proposition.cnfSat_tseitinBot_iff`).
Source: D. Kroening and O. Strichman, Decision Procedures: An Algorithmic Point of
View, 2nd ed., Springer, 2016, Chapter 6; the authors' course slides "Bit-vector
flattening" and "Flattening bit-vector arithmetic",
`https://www.decision-procedures.org/slides/bit-vectors.pdf`. -/
public theorem_wanted bitblasting_equisatisfiable (w nVars : ℕ) (hw : 1 ≤ w)
    (φ : BVFormula nVars w) (ι : BVAtom → ℕ) (hι : Function.Injective ι) :
    CNFSat (bitblastCNF φ ι) ↔
      ∃ assign : Fin nVars → BitVec w, φ.eval assign = true

end Cslib.Logic.BitBlastingWanted
