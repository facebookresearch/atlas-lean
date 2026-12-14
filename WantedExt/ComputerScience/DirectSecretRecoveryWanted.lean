/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.LWEWithSecretDistribution

@[expose] public noncomputable section

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

open scoped BigOperators

def directScore {n q J : ℕ} (M : (Fin n → ZMod q) → Fin q) (K : Fin J → ZMod q)
    (i : Fin n) : ℤ :=
  ∑ j, ((M (Pi.single i (K j))).val : ℤ)

def binaryCandidate {n : ℕ} (q : ℕ) (S : Finset (Fin n)) : Fin n → ZMod q :=
  reduceSecret q fun i => if i ∈ S then (1 : ℤ) else 0

def realMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i) / n

def realSoftmax {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.exp (x i) / ∑ j, Real.exp (x j)

def outputCount {n : ℕ} (p : Fin n → ℤ) (v : ℤ) : ℕ :=
  (Finset.univ.filter fun i => p i = v).card

def thresholdCandidate {n : ℕ} (q : ℕ) (x : Fin n → ℝ) (t : ℝ) (above : Bool) :
    Fin n → ZMod q :=
  binaryCandidate q
    (Finset.univ.filter fun i => if above then t < x i else x i < t)

def salsaCandidate {n : ℕ} (q : ℕ) (p : Fin n → ℤ) (m : ℤ) (c : Fin 3 × Bool) :
    Fin n → ZMod q :=
  let x : Fin n → ℝ := fun i => (p i : ℝ)
  let input : (Fin n → ℝ) × ℝ :=
    ![(x, realMean x), (realSoftmax x, realMean (realSoftmax x)), (x, (m : ℝ))] c.1
  thresholdCandidate q input.1 input.2 c.2

structure DirectRecoveryData (n q : ℕ) where
  choose : ((Fin n → ZMod q) → Fin q) → (J : ℕ) → (Fin J → ZMod q) → Fin (n + 1) →
    Finset (Fin n)
  picante : ((Fin n → ZMod q) → Fin q) → (J : ℕ) → (Fin J → ZMod q) → Fin (n + 1) →
    Fin n → ZMod q
  mode : (Fin n → ℤ) → ℤ
  salsa : ((Fin n → ℤ) → ℤ) → ℤ → Fin 3 × Bool → Fin n → ZMod q

/-- **Direct secret recovery from a trained LWE model.**

For positive dimension `n`, a modulus `q` and a fixed priority permutation `priority` of the
coordinates, provide the direct-recovery procedures for a binary LWE secret. The binary
candidate of a set `S` of coordinates is `1` on `S` and `0` elsewhere, reduced by the existing
`reduceSecret`; `eᵢ` is the `i`-th standard basis vector.

*Rule (SALSA PICANTE).* The model is any `M : (Fin n → ZMod q) → Fin q`, its outputs read as
integers in `[0,q)`. For values `K₁, …, K_J` in `ZMod q`, coordinate `i` has score
`∑ⱼ M(Kⱼ eᵢ)`, summed in `ℤ`. For each weight `h ≤ n`, select exactly `h` coordinates in
decreasing score order; equal scores favour smaller `priority i`. The output is the binary
candidate on that selection.

*Variant (SALSA, Algorithm 1).* The model is any `M : (Fin n → ℤ) → ℤ` on integer vectors,
returning decoded integers; for an integer `K`, not reduced modulo `q`, it is run on `K eᵢ`,
giving `pᵢ`. The six candidates for `K`, indexed by `Fin 3 × Bool`, threshold `p` at its
mean (index `0`), the softmax `exp pᵢ / ∑ⱼ exp pⱼ` at its mean (index `1`), or `p` at a mode
of `p` (index `2`), in both orientations: the binary candidate on the coordinates strictly
above the threshold (`true`) or strictly below it (`false`). The source
does not say which mode is used when several values are equally frequent, nor how a
coordinate equal to the threshold is set: here the mode is the least most frequent value,
and such a coordinate is `0` in both orientations.

The model is an input; no accuracy hypothesis or successful-recovery conclusion is imposed,
and checking a candidate (the residual test) is not part of the procedure.

Sources: C. Y. Li, J. Sotáková, E. Wenger, M. Malhou, E. Garcelon, F. Charton, and
K. Lauter, “SALSA PICANTE: a machine learning attack on LWE with binary secrets”, CCS (2023),
arXiv:2303.04178v3, §4.3 (direct recovery), https://doi.org/10.1145/3576915.3623076;
E. Wenger, M. Chen, F. Charton, and K. Lauter, “SALSA: Attacking Lattice Cryptography with
Transformers”, NeurIPS 35 (2022), arXiv:2207.04785v2, §4.3, Algorithm 1 and Appendix C.1;
C. Y. Li, E. Wenger, Z. Allen-Zhu, F. Charton, and K. Lauter, “SALSA VERDE: a machine learning
attack on Learning With Errors with sparse small secrets”, NeurIPS 36 (2023),
arXiv:2306.11641v2, §2 (integers in `[0,q)`). -/
def_wanted directSecretRecovery {n q : ℕ} (hn : 1 ≤ n) (priority : Equiv.Perm (Fin n)) :
    {d : DirectRecoveryData n q //
      (∀ (M : (Fin n → ZMod q) → Fin q) (J : ℕ) (K : Fin J → ZMod q) (h : Fin (n + 1)),
        let S := d.choose M J K h
        S.card = h.val ∧
        (∀ i ∈ S, ∀ j ∉ S,
          directScore M K j < directScore M K i ∨
            (directScore M K i = directScore M K j ∧ priority i < priority j)) ∧
        d.picante M J K h = binaryCandidate q S) ∧
      (∀ p : Fin n → ℤ,
        (∃ i, p i = d.mode p) ∧
        (∀ i, outputCount p (p i) ≤ outputCount p (d.mode p)) ∧
        (∀ i, outputCount p (p i) = outputCount p (d.mode p) → d.mode p ≤ p i)) ∧
      (∀ (M : (Fin n → ℤ) → ℤ) (K : ℤ) (c : Fin 3 × Bool),
        let p : Fin n → ℤ := fun i => M (Pi.single i K)
        d.salsa M K c = salsaCandidate q p (d.mode p) c)}

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret
