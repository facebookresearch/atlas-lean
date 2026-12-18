/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.SumsOfSquares
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Sums-of-Squares proof system, multiplier-bound agreement

The multiplier-bound SoS certificate model agrees with the proved product-bound
model `Cslib.Logic.SoS`. The inequality, refutation and mixed forms agree by
rewriting each product bound `(a i * q i).totalDegree ≤ d` as the multiplier
bound `a i = 0 ∨ q i = 0 ∨ (a i).totalDegree + (q i).totalDegree ≤ d` via
`MvPolynomial.totalDegree_mul_of_isDomain`, with zero factors accepted on both
sides, after rewriting the product-bound side with
`Cslib.Logic.SoS.inequalityDerivation_iff`,
`Cslib.Logic.SoS.inequalityRefutation_iff` and
`Cslib.Logic.SoS.mixedDerivation_iff`. The
degree fact is `Cslib.Logic.SoS.degree_le_iff`, the refutation-degree fact is
`Cslib.Logic.SoS.degree_of_inequalityRefutation`, the monomial-size fact holds
by definition, the split-multiplier fact is
`Cslib.Logic.SoS.totalDegree_split_multiplier_le`, and the `x₁` facts are
`MvPolynomial.totalDegree_X`, `MvPolynomial.X_ne_zero` and
`MvPolynomial.totalDegree_mul_of_isDomain`.

## Main results

* `MathlibExt.Logic.SumsOfSquaresProofSystemWanted.IsSOSBounded`
* `MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundDerivation`
* `MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundRefutation`
* `MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundMixedDerivation`
* `MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel`
* `MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds`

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

@[expose] public section

namespace MathlibExt.Logic.SumsOfSquaresProofSystemWanted

open scoped BigOperators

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

/-- The page's SoS certificate model in one proposition: the multiplier-bound
formulations agree with the proved product-bound model `Cslib.Logic.SoS` (the
inequality derivation, the inequality refutation and the mixed derivation); the
certificate degree is the maximum term degree and,
for a refutation, the maximum product degree; the monomial size counts the
nonzero monomials of each summand separately; splitting a nonzero equation `f` into two
inequalities, with sum-of-squares multipliers `q₊` and `q₋` whose products `f q₊` and
`(-f) q₋` have degree at most `d`, gives a combined multiplier `q₊ - q₋` of degree at most
`2 * ((d - deg f) / 2)` (natural-number subtraction); and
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

private theorem product_bound_iff_multiplier_bound {n : ℕ}
    (a q : MvPolynomial (Fin n) Real) (d : ℕ) :
    (a * q).totalDegree ≤ d ↔
      (a = 0 ∨ q = 0 ∨ a.totalDegree + q.totalDegree ≤ d) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hq : q = 0
  · simp [hq]
  rw [MvPolynomial.totalDegree_mul_of_isDomain ha hq]
  simp [ha, hq]

private theorem inequality_agrees (n k : ℕ) (P : Finset (MvPolynomial (Fin n) Real))
    (d : ℕ) (p s : MvPolynomial (Fin n) Real) (c : Real)
    (a q : Fin k → MvPolynomial (Fin n) Real) :
    Cslib.Logic.SoS.InequalityDerivation P d p c s a q ↔
      MultiplierBoundDerivation P d p c s a q := by
  rw [Cslib.Logic.SoS.inequalityDerivation_iff]
  unfold MultiplierBoundDerivation IsSOSBounded
  simp only [neg_sub]
  constructor
  · rintro ⟨⟨hs, hd⟩, h, heq⟩
    refine ⟨⟨hs, hd⟩, fun i => ⟨(h i).1, (h i).2.1, ?_⟩, heq⟩
    exact (product_bound_iff_multiplier_bound (a i) (q i) d).mp (h i).2.2
  · rintro ⟨⟨hs, hd⟩, h, heq⟩
    refine ⟨⟨hs, hd⟩, fun i => ⟨(h i).1, (h i).2.1, ?_⟩, heq⟩
    exact (product_bound_iff_multiplier_bound (a i) (q i) d).mpr (h i).2.2

private theorem mixed_agrees (n k m : ℕ) (P : Finset (MvPolynomial (Fin n) Real))
    (f : Fin m → MvPolynomial (Fin n) Real) (d : ℕ)
    (p s : MvPolynomial (Fin n) Real) (c : Real)
    (a q : Fin k → MvPolynomial (Fin n) Real)
    (g : Fin m → MvPolynomial (Fin n) Real)
    (h : Fin n → MvPolynomial (Fin n) Real) :
    Cslib.Logic.SoS.MixedDerivation P f d p c s a q g h ↔
      MultiplierBoundMixedDerivation P f d p c s a q g h := by
  rw [Cslib.Logic.SoS.mixedDerivation_iff]
  unfold MultiplierBoundMixedDerivation IsSOSBounded
  constructor
  · rintro ⟨⟨hs, hd⟩, ha, hg, hh, heq⟩
    refine ⟨⟨hs, hd⟩, fun i => ⟨(ha i).1, (ha i).2.1, ?_⟩, hg, hh, heq⟩
    exact (product_bound_iff_multiplier_bound _ _ _).mp (ha i).2.2
  · rintro ⟨⟨hs, hd⟩, ha, hg, hh, heq⟩
    refine ⟨⟨hs, hd⟩, fun i => ⟨(ha i).1, (ha i).2.1, ?_⟩, hg, hh, heq⟩
    exact (product_bound_iff_multiplier_bound _ _ _).mpr (ha i).2.2

private theorem refutation_agrees (n k : ℕ) (P : Finset (MvPolynomial (Fin n) Real))
    (d : ℕ) (s : MvPolynomial (Fin n) Real)
    (a q : Fin k → MvPolynomial (Fin n) Real) :
    Cslib.Logic.SoS.InequalityRefutation P d s a q ↔
      MultiplierBoundRefutation P d s a q := by
  rw [MultiplierBoundRefutation, ← inequality_agrees,
    Cslib.Logic.SoS.inequalityRefutation_iff,
    Cslib.Logic.SoS.inequalityDerivation_iff]
  simp only [map_zero, sub_zero]

/-- **Multiplier-bound and product-bound SoS certificates agree.**
The page's SoS certificate model holds: the multiplier-bound inequality, refutation and mixed forms
agree with the proved product-bound model, with the page's degree, monomial-size, split-multiplier
and `x₁` facts.

Sources: Fleming, Kothari and Pitassi, Definitions 3.54 and 3.55 and the complexity measures after
them (ECCC TR19-106, revision 3, 2020 numbering), https://doi.org/10.1561/0400000086; Berkholz,
Section 2.2, identity (3), https://doi.org/10.4230/LIPIcs.STACS.2018.11. -/
public theorem sosCertificateModel_holds : sosCertificateModel := by
  unfold sosCertificateModel
  refine ⟨fun n k P d p s c a q => inequality_agrees n k P d p s c a q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k P d s a q
    exact refutation_agrees n k P d s a q
  · intro n k m P f d p s c a q g h
    exact mixed_agrees n k m P f d p s c a q g h
  · intro n k s t d
    exact Cslib.Logic.SoS.degree_le_iff
  · intro n k P d s a q h
    exact Cslib.Logic.SoS.degree_of_inequalityRefutation h
  · intro n k s t
    rfl
  · intro n f qPos qNeg d hf hsPos hsNeg hdPos hdNeg
    exact Cslib.Logic.SoS.totalDegree_split_multiplier_le hf hsPos hsNeg hdPos hdNeg
  · refine ⟨MvPolynomial.totalDegree_X (0 : Fin 2), ?_, ?_⟩
    · rw [MvPolynomial.totalDegree_X (0 : Fin 2)]
    · have h1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) Real) ≠ 0 :=
        MvPolynomial.X_ne_zero (1 : Fin 2)
      have h0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) Real) ≠ 0 :=
        MvPolynomial.X_ne_zero (0 : Fin 2)
      rw [MvPolynomial.totalDegree_mul_of_isDomain h1 h0, MvPolynomial.totalDegree_X,
        MvPolynomial.totalDegree_X]

end MathlibExt.Logic.SumsOfSquaresProofSystemWanted
