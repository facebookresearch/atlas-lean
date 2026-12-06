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

/-- The variables in Table 2 of Garlík et al., Definition 3.1.
Gate and input indices are zero-based; coefficient vectors are restricted by `monomials`. -/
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

/-- The polynomial system `AlgCircuit(f,s,ℓ)` of Definition 3.1.
The first two and fifth/sixth families are combined coefficientwise. Backward node
references are enforced by `w < v`; the final gate is the output. Boolean axioms are
provided by PCR. Empty gate sets have no output equation; product input indices use
`[s] ∩ [ℓ]`, which is `[ℓ]` in the source's large-size regime. -/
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

/-- The axiom and inference rules of PCR over the two-element field (Definition 2.25). -/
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

/-- The number of distinct formal monomials appearing anywhere in a PCR proof. -/
noncomputable def monomialCount {n s ℓ : ℕ} (π : List (PCRPolynomial n s ℓ)) : ℕ :=
  (π.toFinset.biUnion (fun p => p.support)).card

/-- The size parameters used for the sparse encoding in Definition 3.1:
its size is polynomial in `s`, `n`, and `N^ℓ`, where `N` counts degree-bounded monomials. -/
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
        encodingParameter n s ℓ ^ k < monomialCount π

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds
