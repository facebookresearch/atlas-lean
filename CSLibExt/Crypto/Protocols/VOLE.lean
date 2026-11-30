/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Probability.PMF
public import Mathlib.Algebra.Module.Pi

import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Vector oblivious linear evaluation and IT-MACs

Over a commutative ring `R`, a length-`n` correlation consists of the sender's vectors `(u, v)`
and the receiver's global key and vector `(Δ, q)`, with `q = v + Δ • u`. When `R` is finite, the
ideal distribution takes one uniform draw of `(u, v, Δ)` from the product of their three spaces.
The two parties' reads are projections of that one draw, so repeated reads from it do not resample.
For `n = 0` the vectors are empty and the global key is still sampled.

The IT-MAC opening relation is `k = m + x * Δ`. For any witness vector `x`, the sender can send
`d = x - u`, retain the tag `v`, and the receiver can compute `q + Δ • d`. Each resulting coordinate
satisfies the opening relation. Finite linear combinations with coefficients in `R` preserve the
relation under one common key, including the empty sum. These algebraic statements do not require
finiteness. This is a model of one honest ideal draw and its algebra, not a protocol realization or
a hiding, binding, or zero-knowledge proof.

## References

* Elette Boyle, Geoffroy Couteau, Niv Gilboa, Yuval Ishai, Lisa Kohl, Peter Rindal and Peter
  Scholl, [Efficient Two-Round OT Extension and Silent Non-Interactive Secure Computation]
  (https://doi.org/10.1145/3319535.3354255), CCS 2019, pp. 291–308; §4.1 of the
  [full version](https://eprint.iacr.org/2019/1159) (subfield VOLE).
* Carsten Baum, Lennart Braun, Cyprien Delpech de Saint Guilhem, Michael Klooß, Emmanuela Orsini,
  Lawrence Roy and Peter Scholl, [Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures
  from VOLE-in-the-Head](https://doi.org/10.1007/978-3-031-38554-4_19), CRYPTO 2023, Part V,
  LNCS 14085, pp. 581–615, §1.2, “Using VOLE Instead of OT” (the shares and the sign convention).
* Kang Yang, Pratik Sarkar, Chenkai Weng and Xiao Wang, [QuickSilver: Efficient and Affordable
  Zero-Knowledge Proofs for Circuits and Polynomials over Any Field]
  (https://doi.org/10.1145/3460120.3484556), CCS 2021, pp. 2986–3001, §2.2 and Fig. 2 (IT-MACs and
  honest sVOLE), and Fig. 5, step 4 (witness correction). We use a single ring for both parties'
  scalars and generalize the same-field honest distribution to finite commutative rings. Reading
  a cached sample is not an `extend` command that generates a fresh block.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open scoped BigOperators ENNReal

/-- **Vector oblivious linear evaluation correlation.** Over a commutative ring `R`, a length-`n`
correlation stores the sender view `(u, v)` of two `Fin n → R` vectors and the receiver view
`(Δ, q)` of a global key and a `Fin n → R` vector, with `q = v + Δ • u` (so `q i = v i + u i * Δ`).
Reading either view from a fixed correlation always gives the same pair. For `n = 0` only `Δ`
remains unconstrained. See Baum et al., §1.2, “Using VOLE Instead of OT”, for the share equation. -/
structure Correlation (R : Type*) [CommRing R] (n : ℕ) where
  /-- The sender's value vector `u` and tag vector `v`, in that order. -/
  sender : (Fin n → R) × (Fin n → R)
  /-- The receiver's global key `Δ` and correlated key vector `q`, in that order. -/
  receiver : R × (Fin n → R)
  /-- The receiver's vector is the tag vector plus the value vector scaled by the global key. -/
  correlated : receiver.2 = sender.2 + receiver.1 • sender.1

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Correlation from prescribed coins.** For length-`n` vectors `u, v` over a commutative ring
`R` and a scalar `Δ`, construct the correlation with shares `(u, v)` and `(Δ, v + Δ • u)`.
This is deterministic, including when `n = 0`. -/
def Correlation.ofCoins (u v : Fin n → R) (Δ : R) : Correlation R n :=
  ⟨(u, v), (Δ, v + Δ • u), rfl⟩

/-- **Sender share from prescribed coins.** For any length-`n` vectors `u, v` and any key `Δ`
over a commutative ring, the sender share of the constructed correlation is `(u, v)`. -/
@[simp] theorem Correlation.ofCoins_sender (u v : Fin n → R) (Δ : R) :
    (Correlation.ofCoins u v Δ).sender = (u, v) := by simp only [Correlation.ofCoins]

/-- **Receiver share from prescribed coins.** For any length-`n` vectors `u, v` and any key `Δ`
over a commutative ring, the receiver share of the constructed correlation is `(Δ, v + Δ • u)`. -/
@[simp] theorem Correlation.ofCoins_receiver (u v : Fin n → R) (Δ : R) :
    (Correlation.ofCoins u v Δ).receiver = (Δ, v + Δ • u) := by simp only [Correlation.ofCoins]

/-- **Ideal VOLE distribution.** For a finite commutative ring `R`, the PMF of a length-`n`
correlation is the image of the uniform distribution on triples `(u, v, Δ)` of two length-`n`
vectors and one global key. The three inputs are independent. In length zero there is still a
uniform key, and all vectors are empty. This models one honest block of QuickSilver, Fig. 2 in
§2.2, in the same-ring convention: the figure samples `q` instead of `v`, which are related by
translation at each fixed `(u, Δ)`. -/
noncomputable def Correlation.sample (R : Type*) [CommRing R] [Fintype R] (n : ℕ) :
    PMF (Correlation R n) :=
  (Cslib.Probability.PMF.uniformOfFintype ((Fin n → R) × (Fin n → R) × R)).map
    fun t => Correlation.ofCoins t.1 t.2.1 t.2.2

/-- **Sampling VOLE from uniform coins.** For a finite commutative ring `R` and any length `n`,
`Correlation.sample R n` is the pushforward of the uniform law on two length-`n` vectors and one
scalar, in order `(u, v, Δ)`, under `Correlation.ofCoins`. When `n = 0` the two vector factors
are singletons. -/
theorem Correlation.sample_eq_map_uniform (R : Type*) [CommRing R] [Fintype R] (n : ℕ) :
    Correlation.sample R n =
      (Cslib.Probability.PMF.uniformOfFintype ((Fin n → R) × (Fin n → R) × R)).map
        (fun t => Correlation.ofCoins t.1 t.2.1 t.2.2) := by
  simp only [Correlation.sample]

/-- **Mass of an ideal VOLE correlation.** Each length-`n` correlation over a finite commutative
ring `R` has probability `1 / |R|^(2*n+1)`, the reciprocal of the number of coin triples. In
length zero this is `1 / |R|`. -/
theorem Correlation.sample_apply [Fintype R] (c : Correlation R n) :
    Correlation.sample R n c = (Fintype.card ((Fin n → R) × (Fin n → R) × R) : ℝ≥0∞)⁻¹ := by
  classical
  have h : Correlation.ofCoins c.sender.1 c.sender.2 c.receiver.1 = c := by
    rcases c with ⟨⟨u, v⟩, ⟨Δ, q⟩, hq⟩
    simp only at hq
    subst q
    rfl
  rw [Correlation.sample, PMF.map_apply, tsum_eq_single (c.sender.1, c.sender.2, c.receiver.1)]
  · rw [ite_eq_left h.symm, Cslib.Probability.PMF.uniformOfFintype_apply]
  · intro t ht
    refine ite_eq_right fun he => ht ?_
    exact Prod.ext (congrArg (fun z => z.sender.1) he.symm)
      (Prod.ext (congrArg (fun z => z.sender.2) he.symm)
        (congrArg (fun z => z.receiver.1) he.symm))

/-- **IT-MAC opening relation.** Over a commutative ring, a prover's value `x` and tag `m` pass
the opening check for verifier key `k` under global key `Δ` when `k = m + x * Δ`.
See QuickSilver, §2.2, “Information-Theoretic MACs”. -/
def IsAuthenticated (Δ x m k : R) : Prop := k = m + x * Δ

/-- **Checking an IT-MAC opening.** Over a commutative ring, the opening `(x, m)` is authenticated
for verifier key `k` under global key `Δ` if and only if `k = m + x * Δ`. -/
theorem isAuthenticated_iff (Δ x m k : R) : IsAuthenticated Δ x m k ↔ k = m + x * Δ := Iff.rfl

/-- **Receiver key update.** Over a commutative ring, given a global key `Δ`, a length-`n` receiver
key vector `q` and a length-`n` public correction `d`, return `q + Δ • d`. The update is the
empty vector when `n = 0`. See QuickSilver, Fig. 5, step 4, and the public-constant rule of §2.2. -/
def correctedKey (Δ : R) (q d : Fin n → R) : Fin n → R := q + Δ • d

/-- **Coordinate of a corrected key.** For a commutative ring, length-`n` vectors `q` and `d`,
key `Δ` and index `i : Fin n`, the updated key at `i` is `q i + d i * Δ`. -/
theorem correctedKey_apply (Δ : R) (q d : Fin n → R) (i : Fin n) :
    correctedKey Δ q d i = q i + d i * Δ :=
  congrArg (q i + ·) (mul_comm Δ (d i))

/-- **Witness correction preserves authentication.** For a length-`n` correlation over a
commutative ring, any witness vector `x` and coordinate `i`, the correction `x - u` updates the
receiver key to one that authenticates `x i` with the original tag `v i` under global key `Δ`.
For `n = 0` there are no coordinates to check. See QuickSilver, Fig. 5, step 4. -/
theorem Correlation.isAuthenticated_correctedKey (c : Correlation R n) (x : Fin n → R) (i : Fin n) :
    IsAuthenticated c.receiver.1 (x i) (c.sender.2 i)
      (correctedKey c.receiver.1 c.receiver.2 (x - c.sender.1) i) := by
  have h : correctedKey c.receiver.1 c.receiver.2 (x - c.sender.1) =
      c.sender.2 + c.receiver.1 • x := by
    rw [correctedKey, c.correlated, add_assoc, ← smul_add, add_comm c.sender.1, sub_add_cancel]
  rw [isAuthenticated_iff, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Local linear combinations of IT-MAC openings.** Over a commutative ring, let the values
`x i`, tags `m i` and verifier keys `k i` be authenticated under the same global key `Δ` for all
`i` in a finite set `s`. For any weights `a i` in the ring, the three sums with these weights
are authenticated under `Δ`. Empty sums are zero. This is the linear part of the public-coefficient
rule in QuickSilver, §2.2. -/
theorem isAuthenticated_sum_smul {ι : Type*} (s : Finset ι) (Δ : R) (x m k a : ι → R)
    (h : ∀ i ∈ s, IsAuthenticated Δ (x i) (m i) (k i)) :
    IsAuthenticated Δ (∑ i ∈ s, a i • x i) (∑ i ∈ s, a i • m i) (∑ i ∈ s, a i • k i) := by
  let f := LinearMap.mulRight R Δ
  simp only [isAuthenticated_iff] at h ⊢
  change (∑ i ∈ s, a i • k i) = _ + f (∑ i ∈ s, a i • x i)
  rw [map_sum]
  simp_rw [map_smul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi, smul_add]; rfl

end Cslib.Crypto.Protocols.VOLE
