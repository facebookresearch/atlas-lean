/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sums-of-Squares proof system
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.SumsOfSquares
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace MathlibExt.Logic.SumsOfSquaresProofSystemWanted

open scoped BigOperators

/-!
# Sums-of-Squares proof system

A degree-`d` Sums-of-Squares (SoS) derivation writes `p - c` as a sum of squares
plus hypotheses times multipliers, all terms of degree at most `d`: inequalities
`pᵢ ≥ 0` take sum-of-squares multipliers, while equations `fⱼ = 0` in the
equational form take arbitrary polynomial multipliers. A refutation derives
`-1 ≥ 0`.

This module states the page's certificate model in multiplier-bound form:
`IsSOSBounded` (`Σ²_k`), `MultiplierBoundDerivation` (inequality derivations),
`MultiplierBoundRefutation` (inequality refutations),
`MultiplierBoundMixedDerivation` (mixed systems) and `PageEquationRefutation`
(the equational refutation identity). The multiplier bound is stated without
truncated subtraction, as `(a i).totalDegree + (q i).totalDegree ≤ d` with zero
factors accepted on both sides, so every term has degree at most `d` and the
formulations agree with the proved product-bound model `Cslib.Logic.SoS`
(`CSLibExt.Logics.SumsOfSquares`).

`sosCertificateModel` carries every primary clause in one proposition: the
agreement of the inequality, refutation, mixed and equational forms with
`Cslib.Logic.SoS`, the certificate degree and its refutation equality, the
monomial size, the `2 * ((d - deg f) / 2)` split-multiplier bound, and the
`x₁`, `d = 2` contrast (a constant multiplier in the inequality encoding versus
the permitted term `x₂ * x₁` in the equational form). Statements about SoS
degree on equations name their form through the distinct predicates
`MultiplierBoundDerivation`, `MultiplierBoundMixedDerivation` and
`PageEquationRefutation`.

## References

* Noah Fleming, Pravesh Kothari and Toniann Pitassi, *Semialgebraic Proofs and
  Efficient Algorithm Design*, Foundations and Trends in Theoretical Computer
  Science 14(1-2), 2019. Definitions 3.54 and 3.55 and the complexity measures
  after them, in the numbering of ECCC report TR19-106, revision 3, 2020.
  https://doi.org/10.1561/0400000086
* Christoph Berkholz, *The Relation between Polynomial Calculus, Sherali-Adams,
  and Sum-of-Squares Proofs*, 35th Symposium on Theoretical Aspects of Computer
  Science (STACS 2018), LIPIcs 96, 2018. Section 2.2, identity (3).
  https://doi.org/10.4230/LIPIcs.STACS.2018.11
-/

/-- `Σ²_k`: the real polynomials of total degree at most `k` that are sums of
squares of polynomials. See Fleming, Kothari and Pitassi, before Definition 3.54. -/
def IsSOSBounded {n : ℕ} (k : ℕ) (q : MvPolynomial (Fin n) Real) : Prop :=
  IsSumSq q ∧ q.totalDegree ≤ k

/-- **Degree-`d` SoS derivation in multiplier-bound form** (Fleming, Kothari and
Pitassi, Definition 3.54): `s + ∑ i, a i * q i = p - c` where `s ∈ Σ²_d`, each
hypothesis `a i` belongs to `P` or is one of the Boolean axioms `X j ^ 2 - X j`
and `-(X j ^ 2 - X j)`, and each multiplier `q i` is a sum of squares with
`(a i).totalDegree + (q i).totalDegree ≤ d`. A zero hypothesis or multiplier
makes the multiplier bound automatic, following the extended-degree convention
of the proved product-bound model. See `Cslib.Logic.SoS.InequalityDerivation`
and the first conjunct of `sosCertificateModel`. -/
def MultiplierBoundDerivation {n k : ℕ} (P : Finset (MvPolynomial (Fin n) Real)) (d : ℕ)
    (p : MvPolynomial (Fin n) Real) (c : Real) (s : MvPolynomial (Fin n) Real)
    (a q : Fin k → MvPolynomial (Fin n) Real) : Prop :=
  IsSOSBounded d s ∧
    (∀ i, (a i ∈ P ∨ ∃ j, a i = MvPolynomial.X j ^ 2 - MvPolynomial.X j ∨
      a i = -(MvPolynomial.X j ^ 2 - MvPolynomial.X j)) ∧ IsSumSq (q i) ∧
      (a i = 0 ∨ q i = 0 ∨ (a i).totalDegree + (q i).totalDegree ≤ d)) ∧
    s + ∑ i, a i * q i = p - MvPolynomial.C c

/-- **Degree-`d` SoS refutation in multiplier-bound form** (Fleming, Kothari and
Pitassi, Definition 3.55): a multiplier-bound derivation of `-1 ≥ 0`. See
`Cslib.Logic.SoS.InequalityRefutation` and the second conjunct of
`sosCertificateModel`. -/
def MultiplierBoundRefutation {n k : ℕ} (P : Finset (MvPolynomial (Fin n) Real)) (d : ℕ)
    (s : MvPolynomial (Fin n) Real)
    (a q : Fin k → MvPolynomial (Fin n) Real) : Prop :=
  MultiplierBoundDerivation P d (-1) 0 s a q

/-- **Mixed derivation in multiplier-bound form**: `s + ∑ i, a i * q i +
∑ i, g i * f i + ∑ j, h j * (X j ^ 2 - X j) = p - c` where `s ∈ Σ²_d`, the `a i`
are drawn from `P` with sum-of-squares multipliers `q i` satisfying the fixed
multiplier bound, and the equation multipliers `g i` and Boolean equation
multipliers `h j` are arbitrary polynomials with
`(g i * f i).totalDegree ≤ d` and `(h j * (X j ^ 2 - X j)).totalDegree ≤ d`.
See `Cslib.Logic.SoS.MixedDerivation` and the third conjunct of
`sosCertificateModel`. -/
def MultiplierBoundMixedDerivation {n k m : ℕ}
    (P : Finset (MvPolynomial (Fin n) Real))
    (f : Fin m → MvPolynomial (Fin n) Real) (d : ℕ)
    (p : MvPolynomial (Fin n) Real) (c : Real) (s : MvPolynomial (Fin n) Real)
    (a q : Fin k → MvPolynomial (Fin n) Real)
    (g : Fin m → MvPolynomial (Fin n) Real)
    (h : Fin n → MvPolynomial (Fin n) Real) : Prop :=
  IsSOSBounded d s ∧
    (∀ i, a i ∈ P ∧ IsSumSq (q i) ∧
      (a i = 0 ∨ q i = 0 ∨ (a i).totalDegree + (q i).totalDegree ≤ d)) ∧
    (∀ i, (g i * f i).totalDegree ≤ d) ∧
    (∀ j, (h j * (MvPolynomial.X j ^ 2 - MvPolynomial.X j)).totalDegree ≤ d) ∧
    s + (∑ i, a i * q i) + (∑ i, g i * f i) +
      ∑ j, h j * (MvPolynomial.X j ^ 2 - MvPolynomial.X j) =
      p - MvPolynomial.C c

/-- **Equational refutation in page form** (Berkholz, Section 2.2, identity (3)):
`∑ i, g i * f i + ∑ j, h j * (X j ^ 2 - X j) = -1 - s` where `s` is a sum of
squares and the `g i` and `h j` are arbitrary polynomials, with `s.totalDegree`,
`(g i * f i).totalDegree` and `(h j * (X j ^ 2 - X j)).totalDegree` all at most
`d`. See `Cslib.Logic.SoS.EquationRefutation` and the fourth conjunct of
`sosCertificateModel`. -/
def PageEquationRefutation {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) Real) (d : ℕ)
    (s : MvPolynomial (Fin n) Real) (g : Fin m → MvPolynomial (Fin n) Real)
    (h : Fin n → MvPolynomial (Fin n) Real) : Prop :=
  IsSumSq s ∧ s.totalDegree ≤ d ∧
    (∀ i, (g i * f i).totalDegree ≤ d) ∧
    (∀ j, (h j * (MvPolynomial.X j ^ 2 - MvPolynomial.X j)).totalDegree ≤ d) ∧
    (∑ i, g i * f i) + ∑ j, h j * (MvPolynomial.X j ^ 2 - MvPolynomial.X j) =
      -1 - s

/-- The page's SoS certificate model in one proposition: the multiplier-bound
formulations agree with the proved product-bound model `Cslib.Logic.SoS` (the
inequality derivation, the inequality refutation, the mixed derivation and the
equational refutation); the certificate degree is the maximum term degree and,
for a refutation, the maximum product degree; the monomial size counts the
nonzero monomials of each summand separately; splitting an equation into two
inequalities gives a multiplier of degree at most `2 * ((d - deg f) / 2)`; and
for `f = x₁` at `d = 2` that bound is `0` while the equational term `x₂ * x₁`
has degree `2`. Sources: Fleming, Kothari and Pitassi, Definitions 3.54 and
3.55 and the complexity measures after them (ECCC TR19-106, revision 3, 2020
numbering), https://doi.org/10.1561/0400000086; Berkholz, Section 2.2,
identity (3), https://doi.org/10.4230/LIPIcs.STACS.2018.11. -/
def sosCertificateModel : Prop :=
  (∀ (n k : ℕ) (P : Finset (MvPolynomial (Fin n) Real)) (d : ℕ)
      (p s : MvPolynomial (Fin n) Real) (c : Real)
      (a q : Fin k → MvPolynomial (Fin n) Real),
      Cslib.Logic.SoS.InequalityDerivation P d p c s a q ↔
        MultiplierBoundDerivation P d p c s a q) ∧
  (∀ (n k : ℕ) (P : Finset (MvPolynomial (Fin n) Real)) (d : ℕ)
      (s : MvPolynomial (Fin n) Real) (a q : Fin k → MvPolynomial (Fin n) Real),
      Cslib.Logic.SoS.InequalityRefutation P d s a q ↔
        MultiplierBoundRefutation P d s a q) ∧
  (∀ (n k m : ℕ) (P : Finset (MvPolynomial (Fin n) Real))
      (f : Fin m → MvPolynomial (Fin n) Real) (d : ℕ)
      (p s : MvPolynomial (Fin n) Real) (c : Real)
      (a q : Fin k → MvPolynomial (Fin n) Real)
      (g : Fin m → MvPolynomial (Fin n) Real)
      (h : Fin n → MvPolynomial (Fin n) Real),
      Cslib.Logic.SoS.MixedDerivation P f d p c s a q g h ↔
        MultiplierBoundMixedDerivation P f d p c s a q g h) ∧
  (∀ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) Real) (d : ℕ)
      (s : MvPolynomial (Fin n) Real) (g : Fin m → MvPolynomial (Fin n) Real)
      (h : Fin n → MvPolynomial (Fin n) Real),
      Cslib.Logic.SoS.EquationRefutation f d s g h ↔
        PageEquationRefutation f d s g h) ∧
  (∀ (n k : ℕ) (s : MvPolynomial (Fin n) Real)
      (t : Fin k → MvPolynomial (Fin n) Real) (d : ℕ),
      Cslib.Logic.SoS.degree s t ≤ d ↔
        s.totalDegree ≤ d ∧ ∀ i, (t i).totalDegree ≤ d) ∧
  (∀ (n k : ℕ) (P : Finset (MvPolynomial (Fin n) Real)) (d : ℕ)
      (s : MvPolynomial (Fin n) Real) (a q : Fin k → MvPolynomial (Fin n) Real),
      Cslib.Logic.SoS.InequalityRefutation P d s a q →
        Cslib.Logic.SoS.degree s (fun i => a i * q i) =
          Finset.univ.sup (fun i => (a i * q i).totalDegree)) ∧
  (∀ (n k : ℕ) (s : MvPolynomial (Fin n) Real)
      (t : Fin k → MvPolynomial (Fin n) Real),
      Cslib.Logic.SoS.monomialSize s t =
        s.support.card + ∑ i, (t i).support.card) ∧
  (∀ (n : ℕ) (f qPos qNeg : MvPolynomial (Fin n) Real) (d : ℕ),
      f ≠ 0 → IsSumSq qPos → IsSumSq qNeg →
        (f * qPos).totalDegree ≤ d → (-f * qNeg).totalDegree ≤ d →
        (qPos - qNeg).totalDegree ≤ 2 * ((d - f.totalDegree) / 2)) ∧
  (MvPolynomial.totalDegree (MvPolynomial.X (0 : Fin 2) :
      MvPolynomial (Fin 2) Real) = 1 ∧
    2 * ((2 - MvPolynomial.totalDegree (MvPolynomial.X (0 : Fin 2) :
      MvPolynomial (Fin 2) Real)) / 2) = 0 ∧
    MvPolynomial.totalDegree (MvPolynomial.X (1 : Fin 2) *
      MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) Real) = 2)

/-- The page's SoS certificate model holds: the multiplier-bound inequality,
refutation, mixed and equational forms agree with the proved product-bound
model, with the page's degree, monomial-size, split-multiplier and `x₁` facts.
Sources: Fleming, Kothari and Pitassi, Definitions 3.54 and 3.55 and the
complexity measures after them (ECCC TR19-106, revision 3, 2020 numbering),
https://doi.org/10.1561/0400000086; Berkholz, Section 2.2, identity (3),
https://doi.org/10.4230/LIPIcs.STACS.2018.11. -/
public theorem_wanted sosCertificateModel_holds : sosCertificateModel

end MathlibExt.Logic.SumsOfSquaresProofSystemWanted
