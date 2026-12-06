/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
ALG-014__1469: Serre's positivity conjecture. If `R` is a regular local ring
and `P`, `Q` are prime ideals with `dim(R/P) + dim(R/Q) = dim(R)`,
is the intersection multiplicity `χ(R/P, R/Q)` positive?
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Batteries.Util.ProofWanted

@[expose] public section

open scoped TensorProduct
open CategoryTheory

namespace MathlibExt.Algebra.SerrePositivityConjectureWanted

/-! Source record `ALG-014__1469`. The concrete Tor-based formulation
(archived as Yong record OpenProblem1182; see
`SourceFormulations.json`) is the registered statement. -/

universe u

/-- The `i`-th Tor module of two `R`-modules. -/
noncomputable abbrev torModule (R : Type u) [CommRing R] (M N : ModuleCat.{u} R)
    (i : ℕ) : ModuleCat.{u} R :=
  ((CategoryTheory.Tor (ModuleCat.{u} R) i).obj M).obj N

/-- Serre's Tor--Euler intersection multiplicity: the alternating sum
of the lengths of the `Torᵢᴿ(M, N)` modules. -/
noncomputable def intersectionMultiplicity (R : Type u) [CommRing R]
    (M N : ModuleCat.{u} R) : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.length R (torModule R M N i)).toNat

/-- [ALG-014__1469] Serre's positivity conjecture: over a regular
local ring, prime ideals whose quotient dimensions are complementary
and whose tensor product has finite length have strictly positive
Tor--Euler intersection multiplicity. -/
def conjecture : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (P Q : Ideal R),
      P.IsPrime →
      Q.IsPrime →
      IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) →
      ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R →
      0 < intersectionMultiplicity R (ModuleCat.of R (R ⧸ P))
        (ModuleCat.of R (R ⧸ Q))

/--
Claimed to hold (unrefereed): The registered target is reported, unrefereed. Ma's proof reuses OpenAI's K-theory
descent step (his Remark 2.3) but gives an independent exposition of it in his Lech paper,
Appendix A; it is an expert human check of the remaining case, unrefereed. This records only the
registered targets as reported, unrefereed. Retained companion definitions are not promoted to
proved or wanted assertions; no external proof was replayed or imported by this migration.
Source: L. Ma, A short proof of Serre positivity, arXiv:2611.31796 (24 Nov 2026), Theorem 1.1,
https://arxiv.org/abs/2611.31796. Moved from
`OpenConjectures/Algebra/SerrePositivityConjecture`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Algebra.SerrePositivityConjectureWanted
