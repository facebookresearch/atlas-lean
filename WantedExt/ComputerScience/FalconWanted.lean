/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Games
public import WantedExt.ComputerScience.DiscreteGaussianWanted
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace Cslib.Crypto.Falcon

set_option autoImplicit false

open Polynomial
open Cslib.Crypto.Framework Cslib.Crypto.DiscreteGaussian
open scoped BigOperators ENNReal

/-- Falcon's modulus. -/
abbrev falconQ : ℕ := 12289

/-- The quotient `(ℤ/qℤ)[X]/(X^n + 1)`. -/
abbrev Rq (n : ℕ) := AdjoinRoot (X ^ n + 1 : (ZMod falconQ)[X])

/-- Integer coefficients of a polynomial of degree less than `n`. -/
abbrev IntPoly (n : ℕ) := Fin n → ℤ

/-- Reduction of integer coefficients into the quotient ring. -/
noncomputable def castPoly (n : ℕ) : IntPoly n →ₗ[ℤ] Rq n :=
  ∑ i : Fin n, (LinearMap.proj i).smulRight
    (AdjoinRoot.root (X ^ n + 1 : (ZMod falconQ)[X]) ^ (i : ℕ))

/-- The map `(s₁, s₂) ↦ s₁ + s₂ h` in the quotient ring. -/
noncomputable def relation (n : ℕ) (h : Rq n) :
    (IntPoly n × IntPoly n) →ₗ[ℤ] Rq n :=
  (castPoly n).comp (LinearMap.fst ℤ _ _) +
    ((LinearMap.mulRight ℤ h).comp (castPoly n)).comp (LinearMap.snd ℤ _ _)

/-- The integer NTRU lattice associated with `h`. -/
noncomputable def ntruLattice (n : ℕ) (h : Rq n) :
    Submodule ℤ (IntPoly n × IntPoly n) :=
  (relation n h).ker

/-- Squared Euclidean coefficient norm. -/
def normSq {n : ℕ} (v : IntPoly n) : ℤ := ∑ i, v i ^ 2

/-- Short secret polynomials, a certified inverse of `f`, and a lattice basis trapdoor. -/
structure SecretKey (n : ℕ) (secretBound : ℤ) where
  f : IntPoly n
  g : IntPoly n
  fUnit : (Rq n)ˣ
  fUnit_spec : (fUnit : Rq n) = castPoly n f
  short : normSq f + normSq g ≤ secretBound
  trapdoor : Module.Basis (Fin n ⊕ Fin n) ℤ
    (ntruLattice n (castPoly n g * (↑(fUnit⁻¹) : Rq n)))

/-- The public key `h = g f⁻¹`. -/
noncomputable def publicKey {n : ℕ} {secretBound : ℤ}
    (sk : SecretKey n secretBound) : Rq n :=
  castPoly n sk.g * (↑(sk.fUnit⁻¹) : Rq n)

/-- Centered integer coefficients of the canonical representative modulo `X^n + 1`. -/
noncomputable def centered {n : ℕ} (hn : 0 < n) (a : Rq n) : IntPoly n :=
  fun i => ZMod.valMinAbs ((AdjoinRoot.modByMonicHom
    (by simpa using (Polynomial.monic_X_pow_add_C (1 : ZMod falconQ)
      (Nat.ne_of_gt hn))) a).coeff i)

/-- The verifier's centered reconstruction of `s₁ = c - s₂ h`. -/
noncomputable def falconS1 {n : ℕ} (hn : 0 < n) (h c : Rq n)
    (s₂ : IntPoly n) : IntPoly n :=
  centered hn (c - castPoly n s₂ * h)

/-- Integer pairs satisfying the signing equation in the quotient ring. -/
def Coset {n : ℕ} (h c : Rq n) :=
  {p : IntPoly n × IntPoly n // relation n h p = c}

/-- Both coefficient vectors in Euclidean space. -/
noncomputable def embedPair {n : ℕ} (p : IntPoly n × IntPoly n) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim (fun i => (p.1 i : ℝ)) (fun i => (p.2 i : ℝ)))

/-- The signing coset as a set in Euclidean space. -/
noncomputable def cosetSet {n : ℕ} (h c : Rq n) :
    Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  {x | ∃ p : Coset h c, embedPair p.val = x}

/-- The norm rejection event on a signing coset. -/
def shortPairs {n : ℕ} (β : ℝ) (h c : Rq n) : Set (Coset h c) :=
  {p | normSq p.val.1 + normSq p.val.2 ≤ ⌊β ^ 2⌋}

/-- Positive finite Gaussian mass and the normalized law on a signing coset. -/
def GaussianCosetLaw {n : ℕ} (s : ℝ) (h c : Rq n) (D : PMF (Coset h c)) : Prop :=
  0 < gaussianMass s 0 (cosetSet h c) ∧
    gaussianMass s 0 (cosetSet h c) ≠ ⊤ ∧
    ∀ p, D p = ENNReal.ofReal (gaussianFunction s 0 (embedPair p.val)) /
      gaussianMass s 0 (cosetSet h c)

/-- **Falcon signature verification and GPV hash-and-sign sampling.** With `q = 12289`
and `Rq = (ℤ/qℤ)[X]/(X^n + 1)`, generated public keys are `g f⁻¹` for short secret
polynomials with invertible `f`. A signature contains salt bytes `r` and integer coefficients
`s₂`. The verifier hashes the concatenation `r ++ m`, reconstructs centered
`s₁ = H(r ++ m) - s₂ h`, and accepts exactly when the squared coefficient norm of
`(s₁, s₂)` is at most `⌊β²⌋`.

The missing signing algorithm receives the secret lattice basis trapdoor. For each salt it
samples a zero-centered discrete Gaussian of positive width `s` on the integer coset
`s₁ + s₂ h = H(r ++ m)`. Gaussian weights and mass are those of `DiscreteGaussianWanted`.
As in Falcon signing, proposals exceeding the norm bound are rejected; mapping the accepted
pair to `(r, s₂)` marginalizes over all first coordinates.

The salt law and key-generation law are parameters. `secretBound` records the unspecified
shortness cutoff for `(f, g)`. Positive dimension makes `X^n + 1` monic. The explicit
`hshort` condition says each signing coset contains a pair within the norm bound, ensuring
norm rejection can be normalized. The trapdoor is specified as a full integer lattice basis.

Sources: P.-A. Fouque et al., "Falcon: Fast-Fourier Lattice-Based Compact Signatures over
NTRU", specification v1.2, 2020; C. Gentry, C. Peikert and V. Vaikuntanathan,
"Trapdoors for Hard Lattices and New Cryptographic Constructions", STOC, 2008. -/
def_wanted falconScheme (n : ℕ) (hn : 0 < n) (secretBound : ℤ)
    (s β : ℝ) (hs : 0 < s) (hβ : 0 ≤ β) (saltLaw : PMF (List UInt8))
    (H : List UInt8 → Rq n) (keys : PMF (SecretKey n secretBound))
    (hshort : ∀ (sk : SecretKey n secretBound) (c : Rq n),
      ∃ p : Coset (publicKey sk) c, normSq p.val.1 + normSq p.val.2 ≤ ⌊β ^ 2⌋) :
    { Sg : SigScheme (List UInt8) (Rq n) (SecretKey n secretBound)
        (List UInt8 × IntPoly n) //
      Sg.gen = keys.map (fun sk => (publicKey sk, sk)) ∧
      (∀ h m σ, Sg.verify h m σ = true ↔
        normSq (falconS1 hn h (H (σ.1 ++ m)) σ.2) + normSq σ.2 ≤ ⌊β ^ 2⌋) ∧
      ∀ sk m,
        ∃ D : (r : List UInt8) → PMF (Coset (publicKey sk) (H (r ++ m))),
          (∀ r, GaussianCosetLaw s (publicKey sk) (H (r ++ m)) (D r)) ∧
          ∃ hD : ∀ r, ∃ p ∈ shortPairs β (publicKey sk) (H (r ++ m)),
              p ∈ (D r).support,
            Sg.sign sk m = saltLaw.bind (fun r =>
              ((D r).filter (shortPairs β (publicKey sk) (H (r ++ m)))
                (hD r)).map (fun p => (r, p.val.2))) }

end Cslib.Crypto.Falcon
