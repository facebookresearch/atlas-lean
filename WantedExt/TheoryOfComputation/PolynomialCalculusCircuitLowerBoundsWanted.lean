/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Algebraic.ArithmeticCircuit
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds

open Cslib.Complexity.Algebraic MvPolynomial
open scoped BigOperators

/-- Exponent vectors with each coordinate at most the degree bound. -/
abbrev Exponents (n ℓ : ℕ) := Fin n → Fin (ℓ + 1)

/-- All formal monomials of total degree at most `ℓ`, including the constant monomial. -/
def monomials (n ℓ : ℕ) : Finset (Exponents n ℓ) :=
  Finset.univ.filter (fun m => ∑ j, (m j).val ≤ ℓ)

/-- A monomial of total degree at most `ℓ`. -/
abbrev Monomial (n ℓ : ℕ) := { m : Exponents n ℓ // m ∈ monomials n ℓ }

/-- The formal exponent vector of a degree-bounded monomial. -/
noncomputable def exponent {n ℓ : ℕ} (m : Monomial n ℓ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (m.val j).val)

/-- The constant monomial. -/
def constantMonomial (n ℓ : ℕ) : Monomial n ℓ :=
  ⟨fun _ => 0, by simp [monomials]⟩

/-- Lift scalar operands to formal polynomials, preserving inputs and node references. -/
noncomputable def polynomialOperand {R : Type*} [CommSemiring R] {n k : ℕ} :
    ArithmeticOperand R (Fin n) k → ArithmeticOperand (MvPolynomial (Fin n) R) (Fin n) k
  | .constant r => .constant (C r)
  | .input j => .input j
  | .node j => .node j

/-- Lift arithmetic operations to the formal polynomial ring. -/
noncomputable def polynomialGate {R : Type*} [CommSemiring R] {n k : ℕ} :
    ArithmeticGate R (Fin n) k → ArithmeticGate (MvPolynomial (Fin n) R) (Fin n) k
  | .add a b => .add (polynomialOperand a) (polynomialOperand b)
  | .sub a b => .sub (polynomialOperand a) (polynomialOperand b)
  | .mul a b => .mul (polynomialOperand a) (polynomialOperand b)

/-- Symbolic semantics of the imported circuit, with equality in the polynomial ring. -/
noncomputable def circuitPolynomial {R : Type*} [CommRing R] {n : ℕ}
    (c : ArithmeticCircuit R (Fin n) Unit) : MvPolynomial (Fin n) R :=
  let lifted : ArithmeticCircuit (MvPolynomial (Fin n) R) (Fin n) Unit :=
    { size := c.size
      gate := fun i => polynomialGate (c.gate i)
      output := fun b => polynomialOperand (c.output b) }
  lifted.evaluate X ()

/-- Coefficients of a constant or variable input, using a circuit with no arithmetic gates. -/
noncomputable def leafCoefficient {R : Type*} [CommRing R] {n ℓ : ℕ}
    (m : Monomial n ℓ) (a : ArithmeticOperand R (Fin n) 0) : R :=
  (circuitPolynomial { size := 0, gate := fun i => Fin.elim0 i, output := fun _ => a }).coeff
    (exponent m)

/-- The variables of `AlgCircuit(f,s,ℓ)` (Table 2 in Definition 3.1 of Garlík, Gryaznov, Lu,
Santhanam and Tzameret, arXiv:2610.33938v1), for gates `v`, inputs `b` and gates `w` in `Fin s`,
input variables `u_j` with `j : Fin n` and monomials `m` of total degree at most `ℓ`, with their
intended meaning: `coefficient m v`, the coefficient of `m` in the polynomial computed by gate
`v`; `inputCoefficient m v b`, the coefficient of `m` in the polynomial computed by the `b`th
input of `v`; `gateType v`, `0` if `v` is a `+` gate and `1` if it is a `×` gate;
`inputType v b`, `1` if the `b`th input of `v` is a gate and `0` if it is a variable or a
constant; `inputVariableType v b`, `1` if that input is a variable and `0` if it is a constant;
`inputConstant v b`, the value of a constant input; `inputVariable v b j`, `1` if and only if a
variable input is `u_j`; `inputNode v b w`, `1` if and only if a gate input is gate `w` (only
`w < v` occurs in `AlgCircuit`). Gate and input indices are zero-based. -/
inductive EncodingVariable (n s ℓ : ℕ)
  | coefficient : Monomial n ℓ → Fin s → EncodingVariable n s ℓ
  | inputCoefficient : Monomial n ℓ → Fin s → Fin s → EncodingVariable n s ℓ
  | gateType : Fin s → EncodingVariable n s ℓ
  | inputType : Fin s → Fin s → EncodingVariable n s ℓ
  | inputVariableType : Fin s → Fin s → EncodingVariable n s ℓ
  | inputConstant : Fin s → Fin s → EncodingVariable n s ℓ
  | inputVariable : Fin s → Fin s → Fin n → EncodingVariable n s ℓ
  | inputNode : Fin s → Fin s → Fin s → EncodingVariable n s ℓ
  deriving DecidableEq

abbrev EncodingPolynomial (n s ℓ : ℕ) := MvPolynomial (EncodingVariable n s ℓ) (ZMod 2)

/-- Mask selecting a constant input. -/
noncomputable def constantMask {n s ℓ : ℕ} (v b : Fin s) : EncodingPolynomial n s ℓ :=
  (1 - X (.inputType v b)) * (1 - X (.inputVariableType v b))

/-- Mask selecting a variable input. -/
noncomputable def variableMask {n s ℓ : ℕ} (v b : Fin s) : EncodingPolynomial n s ℓ :=
  (1 - X (.inputType v b)) * X (.inputVariableType v b)

/-- Products of child coefficients at the first `ℓ` available inputs. -/
noncomputable def coefficientProduct {n s ℓ : ℕ} (v : Fin s)
    (t : Fin (min ℓ s) → Monomial n ℓ) : EncodingPolynomial n s ℓ :=
  ∏ b, X (.inputCoefficient (t b) v (b.castLE (Nat.min_le_right ℓ s)))

/-- The exponent vector of the product of a tuple of monomials. -/
noncomputable def productExponent {n s ℓ : ℕ}
    (t : Fin (min ℓ s) → Monomial n ℓ) : Fin n →₀ ℕ :=
  ∑ b, exponent (t b)

/-- The polynomial system `AlgCircuit(f,s,ℓ)` over `𝔽₂` (Definition 3.1 of Garlík, Gryaznov,
Lu, Santhanam and Tzameret, arXiv:2610.33938v1), for gates `v`, inputs `b` of `v` and gates `w`
(all in `Fin s`), input variables `u_j` (`j : Fin n`) and monomials `m` of total degree at most
`ℓ`. Read as equations `p = 0`, its polynomials state: if the `b`th input of `v` is a constant
(`constantMask v b = 1`), `inputCoefficient m v b` is `inputConstant v b` for the constant
monomial and `0` for every other `m`; if it is a variable (`variableMask v b = 1`), no two
`inputVariable v b j` are `1`, their sum is `1`, and if `inputVariable v b j = 1` then
`inputCoefficient m v b` is `1` for `m = u_j` and `0` for every other `m`; if it is a gate
(`inputType v b = 1`), no two `inputNode v b w` with `w < v` are `1`, their sum over `w < v` is
`1`, and if `inputNode v b w = 1` for some `w < v` then `inputCoefficient m v b` is
`coefficient m w`; if `v` is a `+` gate (`gateType v = 0`), `coefficient m v` is the sum of
`inputCoefficient m v b` over all `b`; if `v` is a `×` gate (`gateType v = 1`),
`coefficient m v` is the sum, over the tuples `t` of monomials for the first `min ℓ s` inputs
whose exponents add up to that of `m`, of the product of `inputCoefficient (t b) v b` over those
inputs, times the product of `inputCoefficient (constantMonomial n ℓ) v b` over the inputs
`b ≥ ℓ`; for such a gate, that product over a tuple `t` of total degree above `ℓ` is `0`, and
`inputCoefficient m v b = 0` for every input `b ≥ ℓ` and non-constant `m`; and the last gate
`v = s - 1` has `coefficient m v` equal to the coefficient of `m` in `f`. Gate and input indices
are zero-based, Boolean axioms are left to PCR, and for `s = 0` the system is empty. -/
noncomputable def algCircuit {n s ℓ : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) :
    Set (EncodingPolynomial n s ℓ) :=
  { p |
    (∃ v b : Fin s, ∃ m : Monomial n ℓ,
      p = constantMask v b * (X (.inputCoefficient m v b) -
        leafCoefficient m (.constant (X (.inputConstant v b))))) ∨
    (∃ v b : Fin s, ∃ j j' : Fin n, j ≠ j' ∧
      p = variableMask v b * X (.inputVariable v b j) * X (.inputVariable v b j')) ∨
    (∃ v b : Fin s,
      p = variableMask v b * ((∑ j : Fin n, X (.inputVariable v b j)) - 1)) ∨
    (∃ v b : Fin s, ∃ j : Fin n, ∃ m : Monomial n ℓ,
      p = variableMask v b * X (.inputVariable v b j) *
        (X (.inputCoefficient m v b) - leafCoefficient m (.input j))) ∨
    (∃ v b w w' : Fin s, w < v ∧ w' < v ∧ w ≠ w' ∧
      p = X (.inputType v b) * X (.inputNode v b w) * X (.inputNode v b w')) ∨
    (∃ v b : Fin s,
      p = X (.inputType v b) * ((∑ w ∈ Finset.univ.filter (fun w => w < v),
        X (.inputNode v b w)) - 1)) ∨
    (∃ v b w : Fin s, w < v ∧ ∃ m : Monomial n ℓ,
      p = X (.inputType v b) * X (.inputNode v b w) *
        (X (.inputCoefficient m v b) - X (.coefficient m w))) ∨
    (∃ v : Fin s, ∃ m : Monomial n ℓ,
      p = (1 - X (.gateType v)) *
        (X (.coefficient m v) - ∑ b : Fin s, X (.inputCoefficient m v b))) ∨
    (∃ v : Fin s, ∃ m : Monomial n ℓ,
      p = X (.gateType v) * (X (.coefficient m v) -
        ((∑ t ∈ Finset.univ.filter (fun t : Fin (min ℓ s) → Monomial n ℓ =>
          productExponent t = exponent m),
          coefficientProduct v t) *
        ∏ b ∈ Finset.univ.filter (fun b : Fin s => ℓ ≤ b.val),
          X (.inputCoefficient (constantMonomial n ℓ) v b)))) ∨
    (∃ v : Fin s, ∃ t : Fin (min ℓ s) → Monomial n ℓ,
      ℓ < ∑ b, ∑ j, ((t b).val j).val ∧ p = X (.gateType v) * coefficientProduct v t) ∨
    (∃ v b : Fin s, ℓ ≤ b.val ∧ ∃ m : Monomial n ℓ,
      exponent m ≠ 0 ∧ p = X (.gateType v) * X (.inputCoefficient m v b)) ∨
    (∃ v : Fin s, v.val + 1 = s ∧ ∃ m : Monomial n ℓ,
      p = X (.coefficient m v) - C (f.coeff (exponent m))) }

/-- PCR has a separate formal variable for each variable and its complement. -/
abbrev PCRPolynomial (n s ℓ : ℕ) :=
  MvPolynomial (EncodingVariable n s ℓ × Bool) (ZMod 2)

/-- One step of a PCR proof over `𝔽₂` from `AlgCircuit(f,s,ℓ)` (Definition 2.25 of Garlík,
Gryaznov, Lu, Santhanam and Tzameret, arXiv:2610.33938v1), where `(x, false)` is the formal
variable `x` and `(x, true)` its complement: `p` is an axiom of `algCircuit f` written in the
variables `(x, false)`, a Boolean axiom `y ^ 2 - y` for a variable `y` of either kind, a
complementarity axiom `(x, false) + (x, true) - 1`, a combination `a q + b r` with `a, b ∈ 𝔽₂`
of lines `q`, `r` in `previous`, or the product `y q` of a line `q` in `previous` with a
variable `y`. -/
noncomputable def pcrStep {n s ℓ : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (previous : List (PCRPolynomial n s ℓ)) (p : PCRPolynomial n s ℓ) : Prop :=
  (∃ q ∈ algCircuit f, p = rename (fun x => (x, false)) q) ∨
  (∃ x : EncodingVariable n s ℓ × Bool, p = X x ^ 2 - X x) ∨
  (∃ x : EncodingVariable n s ℓ, p = X (x, false) + X (x, true) - 1) ∨
  (∃ q ∈ previous, ∃ r ∈ previous, ∃ a b : ZMod 2, p = C a * q + C b * r) ∨
  (∃ q ∈ previous, ∃ x : EncodingVariable n s ℓ × Bool, p = X x * q)

/-- A finite PCR derivation from `AlgCircuit`, ending in the contradiction `1 = 0`. -/
noncomputable def pcrRefutation {n s ℓ : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (π : List (PCRPolynomial n s ℓ)) : Prop :=
  π.getLast? = some 1 ∧ ∀ i : Fin π.length, pcrStep f (π.take i.val) (π.get i)

/-- The number `s + n + N ^ ℓ`, where `N` is the number of monomials in `n` variables of total
degree at most `ℓ` (the cardinality of `monomials n ℓ`). -/
def encodingParameter (n s ℓ : ℕ) : ℕ := s + n + (monomials n ℓ).card ^ ℓ

/-- **PCR cannot efficiently prove algebraic circuit lower bounds.** There is a positive
real constant `c` such that, uniformly over all polynomials `f` in `n` variables over
`𝔽₂` of total degree at most `ℓ` and all bounds `s ≥ (ℓ n)^c`, the number of distinct
monomials in every PCR refutation of `AlgCircuit(f,s,ℓ)` grows faster than every
polynomial in the encoding's size parameters. For each exponent `k`, an eventual
threshold is independent of `f`, `n`, `s`, and `ℓ`. No hardness or unsatisfiability
assumption is imposed on `f`. Polynomial identity is formal, not pointwise over `𝔽₂`.

Source: M. Garlík, S. Gryaznov, J. Lu, R. Santhanam and I. Tzameret,
*Meta-Mathematics of Algebraic Complexity*, LICS 2026,
DOI: 10.4230/LIPIcs.LICS.2026.49, Theorem 2 and Definition 14;
arXiv:2610.33938v1, Theorem 1.2, Definitions 2.25 and 3.1, and the proof of Theorem 3.7. -/
theorem_wanted pcr_algebraic_circuit_lower_bounds :
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ threshold : ℕ,
    ∀ n ℓ s : ℕ, ∀ f : MvPolynomial (Fin n) (ZMod 2),
      f.totalDegree ≤ ℓ → ((ℓ * n : ℕ) : ℝ) ^ c ≤ (s : ℝ) →
      threshold ≤ encodingParameter n s ℓ →
      ∀ π : List (PCRPolynomial n s ℓ), pcrRefutation f π →
        encodingParameter n s ℓ ^ k < (π.toFinset.biUnion (fun p => p.support)).card

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds
