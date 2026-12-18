/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.PNat.Notation

@[expose] public section

namespace MathlibExt.Logic.NakamuraSystemLWanted

inductive Atom where
  | F (i : PNat)
  | G (i : PNat)
  | P (i : PNat)

inductive UnaryOp where
  | X
  | Y
  | Z
  | existsX
  | existsY
  | existsZ
  | diamond
  | neg

inductive Formula where
  | atom (a : Atom)
  | unary (op : UnaryOp) (A : Formula)
  | disj (A B : Formula)

abbrev Formula.conj (A B : Formula) : Formula :=
  .unary .neg (.disj (.unary .neg A) (.unary .neg B))

abbrev Formula.imp (A B : Formula) : Formula :=
  .disj (.unary .neg A) B

abbrev TruthValue := (PNat × PNat × PNat) → PNat → Bool

abbrev Assignment := Atom → TruthValue

structure Interpretation where
  unary : UnaryOp → TruthValue → TruthValue
  disj : TruthValue → TruthValue → TruthValue
  eval : Assignment → Formula → TruthValue

structure IsSystemL (s : Interpretation) : Prop where
  neg : ∀ (g : TruthValue) (x y z n : PNat),
    s.unary .neg g (x, y, z) n = !(g (x, y, z) n)
  disj : ∀ (g h : TruthValue) (x y z n : PNat),
    s.disj g h (x, y, z) n = max (g (x, y, z) n) (h (x, y, z) n)
  X : ∀ (g : TruthValue) (x y z n : PNat),
    s.unary .X g (x, y, z) n = g (x, x, x) n
  Y : ∀ (g : TruthValue) (x y z n : PNat),
    s.unary .Y g (x, y, z) n = g (y, y, y) n
  Z : ∀ (g : TruthValue) (x y z n : PNat),
    s.unary .Z g (x, y, z) n = g (z, z, z) n
  existsX : ∀ (g : TruthValue) (x y z n : PNat),
    s.unary .existsX g (x, y, z) n = true ↔ ∃ a : PNat, g (a, y, z) n = true
  existsY : ∀ (g : TruthValue) (x y z n : PNat),
    s.unary .existsY g (x, y, z) n = true ↔ ∃ b : PNat, g (x, b, z) n = true
  existsZ : ∀ (g : TruthValue) (x y z n : PNat),
    s.unary .existsZ g (x, y, z) n = true ↔ ∃ c : PNat, g (x, y, c) n = true
  diamond : ∀ (g : TruthValue) (x y z n : PNat),
    s.unary .diamond g (x, y, z) n = true ↔ ∃ μ : PNat, g (x, y, z) μ = true
  eval_atom : ∀ (v : Assignment) (a : Atom),
    s.eval v (.atom a) = v a
  eval_unary : ∀ (v : Assignment) (op : UnaryOp) (A : Formula),
    s.eval v (.unary op A) = s.unary op (s.eval v A)
  eval_disj : ∀ (v : Assignment) (A B : Formula),
    s.eval v (.disj A B) = s.disj (s.eval v A) (s.eval v B)

/-- Nakamura's infinitely many-valued system `L` has the formulas generated from the three
distinct families `F i`, `G i`, `P i` (`i : PNat`) by `X`, `Y`, `Z`, `existsX`, `existsY`,
`existsZ`, `diamond`, `neg`, and binary disjunction. Conjunction abbreviates `¬(¬A ∨ ¬B)`
and implication abbreviates `¬A ∨ B`.

Its truth values are functions `PNat × PNat × PNat → PNat → Bool`, with `false` encoding
`0` and `true` encoding `1`. Negation is entrywise Boolean complement and disjunction is
entrywise maximum. At `(x,y,z)` the coordinate operations read `(x,x,x)`, `(y,y,y)`, and
`(z,z,z)`, respectively, without changing the sequence position. Each spatial existential
has value `true` exactly when some positive value of its named coordinate makes the input
entry `true`, keeping the other coordinates and sequence position fixed. Diamond has value
`true` exactly when some positive sequence position at the fixed spatial coordinate has
value `true`; its output is therefore independent of the sequence position. These Boolean
outputs are `false` otherwise. Every assignment `Atom → TruthValue` is permitted, and
evaluation agrees with it on atoms and uses these operations compositionally.

Source: A. Nakamura, "On a propositional calculus whose decision problem is recursively
unsolvable", Nagoya Mathematical Journal 38 (1970), 145–152, §1, pp. 145–146,
https://doi.org/10.1017/S0027763000013593. -/
def_wanted L : {s : Interpretation // IsSystemL s}

end MathlibExt.Logic.NakamuraSystemLWanted
