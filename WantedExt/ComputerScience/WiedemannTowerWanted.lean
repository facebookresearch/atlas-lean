/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace WiedemannTower

noncomputable section

/-- A commutative binary algebra with the preceding tower generator. -/
structure Stage where
  Carrier : Type
  [commRing : CommRing Carrier]
  [algebra : Algebra (ZMod 2) Carrier]
  previous : Carrier

attribute [instance] Stage.commRing Stage.algebra

/-- The polynomial X² + p·X + 1 over a stage, where p is the stage's preceding generator; the
next stage is the quotient by it. -/
def quadratic (s : Stage) : Polynomial s.Carrier :=
  Polynomial.X ^ 2 + Polynomial.C s.previous * Polynomial.X + 1

/-- The base stage: the two-element field F₂, with preceding generator 1. -/
def base : Stage where
  Carrier := ZMod 2
  commRing := inferInstance
  algebra := inferInstance
  previous := 1

/-- The next stage: the quotient s[X]/(X² + p·X + 1) of the polynomial ring over the stage s,
where p is the preceding generator of s; its preceding generator is the class of X. -/
def next (s : Stage) : Stage where
  Carrier := AdjoinRoot (quadratic s)
  commRing := inferInstance
  algebra := inferInstance
  previous := AdjoinRoot.root (quadratic s)

/-- The stages of the tower: stage 0 is the base stage F₂, and stage n + 1 is the next stage of
stage n. -/
def stage : ℕ → Stage
  | 0 => base
  | n + 1 => next (stage n)

/-- The carrier of the stage of height `n`. -/
abbrev Tower (n : ℕ) : Type := (stage n).Carrier

/-- The natural coefficient homomorphism into the next polynomial quotient. -/
def inclusion (n : ℕ) : Tower n →+* Tower (n + 1) :=
  AdjoinRoot.of (quadratic (stage n))

/-- All preceding generators transported to a common stage. -/
def generator : (n : ℕ) → Fin n → Tower n
  | 0 => Fin.elim0
  | n + 1 => Fin.lastCases (stage (n + 1)).previous
      (fun j => inclusion n (generator n j))

/-- The multilinear product associated to a subset of generator indices. -/
def monomial (n : ℕ) (S : Finset (Fin n)) : Tower n :=
  ∏ j ∈ S, generator n j

/-- **Wiedemann towers of binary fields.** Starting with `ZMod 2`, successively quotient by
`X² + previous * X + 1`, where the preceding generator at height zero is one.
Each stage is a field with `2^(2^n)` elements, and the natural coefficient map embeds it
as a subfield of the next stage. Products of the transported generators over subsets of
`Fin n` form a binary basis. The unique coefficients, indexed by these `2^n` subsets,
give the canonical `2^n`-bit representation.

Sources: Doug Wiedemann, *An Iterated Quadratic Extension of GF(2)*, Fibonacci Quarterly
(1988); Benjamin E. Diamond and Jim Posen, *Succinct Arguments over Towers of Binary Fields*,
EUROCRYPT (2025), IACR ePrint 2023/1784. -/
theorem_wanted binaryFields (n : ℕ) :
    IsField (Tower n) ∧
    Nat.card (Tower n) = 2 ^ (2 ^ n) ∧
    Function.Injective (inclusion n) ∧
    Fintype.card (Finset (Fin n)) = 2 ^ n ∧
    ∃ b : Module.Basis (Finset (Fin n)) (ZMod 2) (Tower n),
      (∀ S, b S = monomial n S) ∧
      ∀ x : Tower n, ∃! c : Finset (Fin n) → ZMod 2, x = ∑ S, c S • b S

/-- The composite of the natural coefficient maps through `k` tower levels. -/
def iteratedInclusion : (i k : ℕ) → Tower i →+* Tower (i + k)
  | _, 0 => RingHom.id _
  | i, k + 1 => (inclusion (i + k)).comp (iteratedInclusion i k)

/-- Concatenate subsets of the first `i` and final `k` positions. -/
def appendSubset (i k : ℕ) (S : Finset (Fin i)) (U : Finset (Fin k)) :
    Finset (Fin (i + k)) :=
  S.map (Fin.castAddEmb k) ∪ U.map (Fin.natAddEmb i)

/-- The relative multilinear monomial in `X_i, …, X_(i+k-1)` indexed by `U`. -/
def relativeMonomial (i k : ℕ) (U : Finset (Fin k)) : Tower (i + k) :=
  monomial (i + k) (U.map (Fin.natAddEmb i))

/-- Pack `2^k` coefficients from tower level `i` into level `i+k`, using the relative
multilinear basis in `X_i, …, X_(i+k-1)`. -/
def packCoordinates (i k : ℕ) (a : Finset (Fin k) → Tower i) : Tower (i + k) :=
  ∑ U, iteratedInclusion i k (a U) * relativeMonomial i k U

/-- Pack the first `k` Boolean coordinates of an evaluation table. -/
def packEvaluations (i k m : ℕ)
    (t : Finset (Fin (k + m)) → Tower i) : Finset (Fin m) → Tower (i + k) :=
  fun v => packCoordinates i k fun u => t (appendSubset k m u v)

/-- **Packing small-field elements into tower-field elements.** For a base level `i` and
height difference `k`, the level `i+k` Wiedemann field has dimension `2^k` over level `i`,
with the relative multilinear basis in `X_i, …, X_(i+k-1)`. The exact coordinate-packing
sum is the inverse of the basis coordinate map, so it is a linear equivalence. Expanding
its coefficients in the absolute multilinear basis concatenates their canonical bit
representations. Pointwise packing of Boolean evaluation tables gives the corresponding
bijection between `(k+m)`-variate and `m`-variate multilinear evaluations.

For one tower step, the final identity is Karatsuba reduction: `p = a*c`, `q = b*d`, and
`r = (a+b)*(c+d)` are the three general products at level `i`; multiplying `q` by the
fixed preceding generator is the linear-time constant multiplication specific to the
Wiedemann tower.

Sources: Doug Wiedemann, *An Iterated Quadratic Extension of GF(2)*, Fibonacci Quarterly
(1988), Theorem 2(i), p. 291; Benjamin E. Diamond and Jim Posen, *Succinct Arguments over
Towers of Binary Fields*, EUROCRYPT (2025), Sections 2.3 and 4.3 in the numbering of IACR
ePrint 2023/1784, version of 27 April 2025, a major revision of the EUROCRYPT 2025 paper. -/
theorem_wanted towerPacking (i k : ℕ) :
    letI : Algebra (Tower i) (Tower (i + k)) := (iteratedInclusion i k).toAlgebra
    Fintype.card (Finset (Fin k)) = 2 ^ k ∧
      (∃ b : Module.Basis (Finset (Fin k)) (Tower i) (Tower (i + k)),
        (∀ U, b U = relativeMonomial i k U) ∧
        (∀ a, b.equivFun.symm a = packCoordinates i k a) ∧
        ∀ c : Finset (Fin k) → Finset (Fin i) → ZMod 2,
          packCoordinates i k (fun U => ∑ S, c U S • monomial i S) =
            ∑ U, ∑ S, c U S • monomial (i + k) (appendSubset i k S U)) ∧
      (∀ m, Function.Bijective (packEvaluations i k m)) ∧
      ∀ a b c d : Tower i,
        let p := a * c
        let q := b * d
        let r := (a + b) * (c + d)
        let X := generator (i + 1) (Fin.last i)
        (inclusion i a + inclusion i b * X) *
            (inclusion i c + inclusion i d * X) =
          inclusion i (p + q) +
            inclusion i (r + p + q + q * (stage i).previous) * X

end

end WiedemannTower

end
