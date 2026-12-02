/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cooper's theorem
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace Cslib.Logic.CooperWanted

/-- A literal of Cooper's fragment over the integers, in the distinguished variable
`x` with `n` other variables: a linear inequality, a divisibility atom, or a
negated divisibility atom. The sum `∑ j, ks j * ys j` is the linear form
`⟨k⃗, y⃗⟩` in the other variables. -/
inductive CooperLiteral (n : ℕ) where
  /-- Linear inequality `i ≤ k * x + ∑ j, ks j * ys j`. -/
  | le (i k : ℤ) (ks : Fin n → ℤ) : CooperLiteral n
  /-- Divisibility atom `↑d ∣ i + k * x + ∑ j, ks j * ys j`. -/
  | dvd (d : ℕ) (i k : ℤ) (ks : Fin n → ℤ) : CooperLiteral n
  /-- Negated divisibility atom `¬ ↑d ∣ i + k * x + ∑ j, ks j * ys j`. -/
  | ndvd (d : ℕ) (i k : ℤ) (ks : Fin n → ℤ) : CooperLiteral n

/-- Quantifier-free formulas in negation normal form over `CooperLiteral`: literals
combined with truth, falsity, conjunction and disjunction. -/
inductive CooperFormula (n : ℕ) where
  /-- Truth. -/
  | tru : CooperFormula n
  /-- Falsity. -/
  | fls : CooperFormula n
  /-- A literal. -/
  | lit : CooperLiteral n → CooperFormula n
  /-- Conjunction. -/
  | conj : CooperFormula n → CooperFormula n → CooperFormula n
  /-- Disjunction. -/
  | disj : CooperFormula n → CooperFormula n → CooperFormula n

/-- Truth of a literal at the values `ys` of the other variables and `x` of the
distinguished variable. -/
def CooperLiteral.eval {n : ℕ} (ys : Fin n → ℤ) (x : ℤ) : CooperLiteral n → Prop
  | .le i k ks => i ≤ k * x + ∑ j, ks j * ys j
  | .dvd d i k ks => (d : ℤ) ∣ i + k * x + ∑ j, ks j * ys j
  | .ndvd d i k ks => ¬ (d : ℤ) ∣ i + k * x + ∑ j, ks j * ys j

/-- Truth of a formula at the values `ys` of the other variables and `x` of the
distinguished variable. -/
def CooperFormula.eval {n : ℕ} (ys : Fin n → ℤ) (x : ℤ) : CooperFormula n → Prop
  | .tru => True
  | .fls => False
  | .lit l => l.eval ys x
  | .conj φ ψ => φ.eval ys x ∧ ψ.eval ys x
  | .disj φ ψ => φ.eval ys x ∨ ψ.eval ys x

/-- The coefficient of `x` in a literal. -/
def CooperLiteral.coeff {n : ℕ} : CooperLiteral n → ℤ
  | .le _ k _ => k
  | .dvd _ _ k _ => k
  | .ndvd _ _ k _ => k

/-- Every coefficient of `x` in the formula lies in `{1, -1, 0}`. -/
def CooperFormula.normalized {n : ℕ} : CooperFormula n → Prop
  | .tru => True
  | .fls => True
  | .lit l => l.coeff ∈ ({1, -1, 0} : Finset ℤ)
  | .conj φ ψ => φ.normalized ∧ ψ.normalized
  | .disj φ ψ => φ.normalized ∧ ψ.normalized

/-- Every divisor of a divisibility literal in the formula is positive. -/
def CooperFormula.divisorsPos {n : ℕ} : CooperFormula n → Prop
  | .tru => True
  | .fls => True
  | .lit (.le _ _ _) => True
  | .lit (.dvd d _ _ _) => 0 < d
  | .lit (.ndvd d _ _ _) => 0 < d
  | .conj φ ψ => φ.divisorsPos ∧ ψ.divisorsPos
  | .disj φ ψ => φ.divisorsPos ∧ ψ.divisorsPos

/-- The divisors `d` of the divisibility literals in which `x` occurs, that is,
whose coefficient of `x` is nonzero. -/
def CooperFormula.divisors {n : ℕ} : CooperFormula n → List ℕ
  | .tru => []
  | .fls => []
  | .lit (.le _ _ _) => []
  | .lit (.dvd d _ k _) => if k = 0 then [] else [d]
  | .lit (.ndvd d _ k _) => if k = 0 then [] else [d]
  | .conj φ ψ => φ.divisors ++ ψ.divisors
  | .disj φ ψ => φ.divisors ++ ψ.divisors

/-- `δ`: the least common multiple of the divisors of the divisibility literals in
which `x` occurs; `1` if there are none. -/
def CooperFormula.delta {n : ℕ} (φ : CooperFormula n) : ℕ :=
  φ.divisors.foldl Nat.lcm 1

/-- The lower bounds `i - ∑ j, ks j * ys j` of the atoms
`i ≤ x + ∑ j, ks j * ys j` (coefficient of `x` equal to `1`), at the values `ys`
of the other variables. -/
def CooperFormula.lowerBoundsList {n : ℕ} :
    CooperFormula n → (Fin n → ℤ) → List ℤ
  | .tru, _ => []
  | .fls, _ => []
  | .lit (.le i k ks), ys => if k = 1 then [i - ∑ j, ks j * ys j] else []
  | .lit (.dvd _ _ _ _), _ => []
  | .lit (.ndvd _ _ _ _), _ => []
  | .conj ψ χ, ys => ψ.lowerBoundsList ys ++ χ.lowerBoundsList ys
  | .disj ψ χ, ys => ψ.lowerBoundsList ys ++ χ.lowerBoundsList ys

/-- `L`: the set of lower bounds of the formula at the values `ys` of the other
variables. -/
def CooperFormula.lowerBounds {n : ℕ} (φ : CooperFormula n) (ys : Fin n → ℤ) :
    Finset ℤ :=
  (φ.lowerBoundsList ys).toFinset

/-- `φ_{-∞}`: the formula `φ` with each atom `i ≤ x + ∑ j, ks j * ys j` replaced
by `⊥` and each atom `i ≤ -x + ∑ j, ks j * ys j` by `⊤`, leaving all other atoms
unchanged. -/
def CooperFormula.minusInf {n : ℕ} : CooperFormula n → CooperFormula n
  | .tru => .tru
  | .fls => .fls
  | .lit (.le i k ks) =>
      if k = 1 then .fls else if k = -1 then .tru else .lit (.le i k ks)
  | .lit (.dvd d i k ks) => .lit (.dvd d i k ks)
  | .lit (.ndvd d i k ks) => .lit (.ndvd d i k ks)
  | .conj φ ψ => .conj φ.minusInf ψ.minusInf
  | .disj φ ψ => .disj φ.minusInf ψ.minusInf

/-- The nonzero absolute values `|k|` of the coefficients of `x` in the formula. -/
def CooperFormula.xCoeffAbs {n : ℕ} : CooperFormula n → List ℕ
  | .tru => []
  | .fls => []
  | .lit l => if l.coeff = 0 then [] else [l.coeff.natAbs]
  | .conj φ ψ => φ.xCoeffAbs ++ ψ.xCoeffAbs
  | .disj φ ψ => φ.xCoeffAbs ++ ψ.xCoeffAbs

/-- `m`: the positive least common multiple of the nonzero coefficients of `x`;
`1` if there are none. -/
def CooperFormula.mult {n : ℕ} (φ : CooperFormula n) : ℕ :=
  φ.xCoeffAbs.foldl Nat.lcm 1

/-- Multiply a literal by the factor `t`, scaling the divisor of a divisibility
literal too. -/
def CooperLiteral.scale {n : ℕ} (t : ℕ) : CooperLiteral n → CooperLiteral n
  | .le i k ks => .le ((t : ℤ) * i) ((t : ℤ) * k) (fun j => (t : ℤ) * ks j)
  | .dvd d i k ks =>
      .dvd (t * d) ((t : ℤ) * i) ((t : ℤ) * k) (fun j => (t : ℤ) * ks j)
  | .ndvd d i k ks =>
      .ndvd (t * d) ((t : ℤ) * i) ((t : ℤ) * k) (fun j => (t : ℤ) * ks j)

/-- Bring one literal's coefficient of `x` to `±m`: leave atoms without `x`
unchanged, and otherwise multiply by `m / |k|`. -/
def CooperLiteral.toMult {n : ℕ} (m : ℕ) (l : CooperLiteral n) :
    CooperLiteral n :=
  if l.coeff = 0 then l else l.scale (m / l.coeff.natAbs)

/-- Replace `m * x` by `x`: divide the coefficient of `x` by `m`. -/
def CooperLiteral.substMult {n : ℕ} (m : ℕ) : CooperLiteral n → CooperLiteral n
  | .le i k ks => .le i (k / (m : ℤ)) ks
  | .dvd d i k ks => .dvd d i (k / (m : ℤ)) ks
  | .ndvd d i k ks => .ndvd d i (k / (m : ℤ)) ks

/-- Normalize one literal for the modulus `m`: scale its coefficient of `x` to
`±m` and then replace `m * x` by `x`. -/
def CooperLiteral.normalize {n : ℕ} (m : ℕ) (l : CooperLiteral n) :
    CooperLiteral n :=
  (l.toMult m).substMult m

/-- Map every literal of the formula through `f`. -/
def CooperFormula.mapLiterals {n : ℕ} (f : CooperLiteral n → CooperLiteral n) :
    CooperFormula n → CooperFormula n
  | .tru => .tru
  | .fls => .fls
  | .lit l => .lit (f l)
  | .conj φ ψ => .conj (φ.mapLiterals f) (ψ.mapLiterals f)
  | .disj φ ψ => .disj (φ.mapLiterals f) (ψ.mapLiterals f)

/-- The normalization of `φ`: every atom in which `x` occurs is scaled so that
the coefficient of `x` is `±m`, atoms without `x` are unchanged, `m * x` is
replaced by `x`, and the conjunct `m ∣ x` is adjoined. -/
def CooperFormula.normalize {n : ℕ} (φ : CooperFormula n) : CooperFormula n :=
  .conj (φ.mapLiterals (CooperLiteral.normalize φ.mult))
    (.lit (.dvd φ.mult 0 1 (fun _ => 0)))

/-- **Cooper's theorem.** Let `φ(x)` be a quantifier-free formula in negation normal
form over the integers whose atoms are linear inequalities
`i ≤ k * x + ∑ j, ks j * ys j` and divisibility literals
`↑d ∣ i + k * x + ∑ j, ks j * ys j` and their negations, with `d > 0`. Let `m` be
the positive least common multiple of the nonzero coefficients of `x` (`m = 1` if
there are none). The normalization of `φ` multiplies every atom in which `x`
occurs by `m / |k|`, scaling the divisor of a divisibility literal too, so that
the coefficient of `x` becomes `±m`; leaves atoms without `x` unchanged; replaces
`m * x` by `x`; and adjoins the conjunct `m ∣ x`. The normalization is normalized
(every coefficient of `x` in `{1, -1, 0}`), has positive divisors, and preserves
existential satisfiability: `∃ x : ℤ, φ(x)` holds if and only if
`∃ x : ℤ, φ.normalize(x)` holds. Moreover, for every normalized formula `ψ` with
positive divisors, letting `δ` be the least common multiple of the divisors of the
divisibility literals in which `x` occurs (`δ = 1` if there are none), `L` the set
of lower bounds `i - ∑ j, ks j * ys j` of the atoms
`i ≤ x + ∑ j, ks j * ys j`, and `ψ_{-∞}(j)` the formula `ψ` with each atom
`i ≤ x + ∑ j, ks j * ys j` replaced by `⊥`, each atom
`i ≤ -x + ∑ j, ks j * ys j` by `⊤`, and `x` replaced by `j` in the remaining atoms,
`∃ x : ℤ, ψ(x)` holds if and only if `ψ_{-∞}(j)` holds for some `j < δ` or
`ψ(l + j)` holds for some lower bound `l ∈ L` and some `j < δ`. Applied to
innermost quantifiers, this is Cooper's quantifier elimination procedure for
Presburger arithmetic. The theorem is due to D. C. Cooper (1972).
Source: T. Nipkow, "Linear quantifier elimination", _Journal of Automated
Reasoning_ 45(2):189–212, 2010, `https://www21.in.tum.de/~nipkow/pubs/jar10.pdf`,
Section 6.1 (atoms of linear integer arithmetic) and Section 6.4 (Cooper's theorem
and its implementation). -/
public theorem_wanted cooper_theorem {n : ℕ} (φ : CooperFormula n)
    (ys : Fin n → ℤ) (hdiv : φ.divisorsPos) :
    (φ.normalize.normalized ∧ φ.normalize.divisorsPos ∧
      ((∃ x : ℤ, φ.eval ys x) ↔ (∃ x : ℤ, φ.normalize.eval ys x)))
    ∧ ∀ (ψ : CooperFormula n) (ys' : Fin n → ℤ),
        ψ.normalized → ψ.divisorsPos →
        ((∃ x : ℤ, ψ.eval ys' x) ↔
          ((∃ j ∈ Finset.range ψ.delta, ψ.minusInf.eval ys' ↑j) ∨
            ∃ l ∈ ψ.lowerBounds ys', ∃ j ∈ Finset.range ψ.delta,
              ψ.eval ys' (l + ↑j)))

end Cslib.Logic.CooperWanted
