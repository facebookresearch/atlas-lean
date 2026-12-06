/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# JSON values (RFC 8259 §3–§7)

`Value N` is a JSON value whose numbers have type `N`. The specification keeps
numbers as written (`Num`): §6 lets implementations choose range and
precision, so each implementation model says how it reads a number token.
Strings are sequences of Unicode scalar values. Objects keep their members in
textual order, repeated names included: §4 says names SHOULD be unique and
leaves repeated names to the receiver.
-/

namespace Rfc8259Json

/-- `c == c` for characters, by evaluation. Instance search otherwise reaches
core's `ReflBEq` instance for ordered types, whose proof uses
`Classical.choice`; this one keeps the package's proofs within
`propext` and `Quot.sound`. It is scoped to `Rfc8259Json`. -/
scoped instance (priority := high) instReflBEqChar : ReflBEq Char := ⟨decide_eq_true rfl⟩

/-- §6 exponent part, `e [ minus / plus ] 1*DIGIT`, as written. -/
structure Exp where
  /-- The letter is `E` rather than `e`. -/
  upper : Bool
  /-- `none`: no sign; `some true`: `-`; `some false`: `+`. -/
  sign : Option Bool
  /-- The exponent digits. -/
  digits : List Char
  deriving DecidableEq, Repr

/-- §6 number, `[ minus ] int [ frac ] [ exp ]`, as written. `frac` holds the
digits after the decimal point and is empty when there is no fraction part
(a fraction part has at least one digit). -/
structure Num where
  /-- A leading minus sign. -/
  neg : Bool
  /-- The integer-part digits. -/
  int : List Char
  /-- The digits after the decimal point; empty without a fraction part. -/
  frac : List Char
  /-- The exponent part, if any. -/
  exp : Option Exp
  deriving DecidableEq, Repr

/-- A JSON value whose numbers have type `N`. -/
inductive Value (N : Type) where
  | null
  | bool (b : Bool)
  | num (n : N)
  | str (s : List Char)
  | arr (xs : List (Value N))
  | obj (ms : List (List Char × Value N))
  deriving Repr, Inhabited

/-- Values as RFC 8259 writes them: numbers as written. -/
abbrev JValue := Value Num

namespace Value

variable {N : Type} [DecidableEq N]

mutual
/-- Decidable equality of values. -/
def decEq : (a b : Value N) → Decidable (a = b)
  | .null, .null => isTrue rfl
  | .bool a, .bool b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => by injection e; contradiction)
  | .num a, .num b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => by injection e; contradiction)
  | .str a, .str b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => by injection e; contradiction)
  | .arr a, .arr b =>
    match decEqList a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => by injection e; contradiction)
  | .obj a, .obj b =>
    match decEqMembers a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => by injection e; contradiction)
  | .null, .bool _ | .null, .num _ | .null, .str _ | .null, .arr _ | .null, .obj _
  | .bool _, .null | .bool _, .num _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _
  | .num _, .null | .num _, .bool _ | .num _, .str _ | .num _, .arr _ | .num _, .obj _
  | .str _, .null | .str _, .bool _ | .str _, .num _ | .str _, .arr _ | .str _, .obj _
  | .arr _, .null | .arr _, .bool _ | .arr _, .num _ | .arr _, .str _ | .arr _, .obj _
  | .obj _, .null | .obj _, .bool _ | .obj _, .num _ | .obj _, .str _ | .obj _, .arr _ =>
    isFalse (by intro e; cases e)
/-- Decidable equality of value lists. -/
def decEqList : (a b : List (Value N)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | x :: xs, y :: ys =>
    match decEq x y, decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h1, _ => isFalse (fun e => by injection e; contradiction)
    | _, isFalse h2 => isFalse (fun e => by injection e; contradiction)
/-- Decidable equality of member lists. -/
def decEqMembers : (a b : List (List Char × Value N)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | (k, x) :: xs, (l, y) :: ys =>
    if hk : k = l then
      match decEq x y, decEqMembers xs ys with
      | isTrue h1, isTrue h2 => isTrue (hk ▸ h1 ▸ h2 ▸ rfl)
      | isFalse h1, _ => isFalse (fun e => by injection e with e1 _; injection e1; contradiction)
      | _, isFalse h2 => isFalse (fun e => by injection e; contradiction)
    else isFalse (fun e => by injection e with e1 _; injection e1; contradiction)
end

instance : DecidableEq (Value N) := decEq

end Value

/-- The value of a list of decimal digits. -/
def digitsValue (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

namespace Num

/-- Written without a fraction or an exponent. -/
def isInteger (n : Num) : Bool := n.frac.isEmpty && n.exp.isNone

/-- The value of a number written as an integer. -/
def intValue (n : Num) : Int :=
  if n.neg then -(digitsValue n.int : Int) else digitsValue n.int

/-- The digits of the integer and fraction parts as one natural number `m`:
the number's magnitude is `m · 10 ^ exponent`. -/
def mantissa (n : Num) : Nat := digitsValue (n.int ++ n.frac)

/-- The power of ten that scales `mantissa`. -/
def exponent (n : Num) : Int :=
  let e : Int := match n.exp with
    | none => 0
    | some x => if x.sign = some true then -(digitsValue x.digits : Int) else digitsValue x.digits
  e - n.frac.length

end Num

/-- The least magnitude that IEEE 754 binary64 round-to-nearest-even sends to
infinity: halfway between the largest finite value `(2 - 2⁻⁵²)·2¹⁰²³` and
`2¹⁰²⁴`, a tie that rounds to the even neighbour, infinity. -/
@[irreducible] def binary64Overflow : Nat := 2 ^ 1024 - 2 ^ 970

/-- The number's magnitude, `mantissa · 10 ^ exponent`, is below the binary64
overflow threshold: a correctly rounded binary64 conversion of it is finite
(§6: binary64 is the interoperable precision and range). -/
def Num.FiniteExact (n : Num) : Prop :=
  if 0 ≤ n.exponent then n.mantissa * 10 ^ n.exponent.toNat < binary64Overflow
  else n.mantissa < binary64Overflow * 10 ^ (-n.exponent).toNat

end Rfc8259Json
