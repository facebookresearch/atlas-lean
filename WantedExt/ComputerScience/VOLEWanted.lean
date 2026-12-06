/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Protocols.VOLE

@[expose] public section

namespace Cslib.Crypto.Protocols.VOLE

open scoped BigOperators

/-- A request for either share of an ideal VOLE correlation. -/
inductive Request where
  | sender
  | receiver

/-- Answer a finite request sequence from one stored correlation, preserving request order. -/
def answerTranscript {R : Type*} [CommRing R] {n : ℕ} (c : Correlation R n)
    (requests : List Request) :
    List (((Fin n → R) × (Fin n → R)) ⊕ (R × (Fin n → R))) :=
  requests.map fun
    | .sender => Sum.inl c.sender
    | .receiver => Sum.inr c.receiver

/-- Sample one correlation and cache it for every request in the transcript. -/
noncomputable def cachedIdeal (R : Type*) [CommRing R] [Fintype R] (n : ℕ)
    (requests : List Request) :
    PMF (List (((Fin n → R) × (Fin n → R)) ⊕ (R × (Fin n → R)))) :=
  (Correlation.sample R n).bind fun c => PMF.pure (answerTranscript c requests)

/-- **Ideal VOLE and IT-MACs.** For every finite sequence of sender and receiver requests,
the joint answer law uses one uniformly sampled correlation, cached for the entire sequence.
Its coins `(u, v, Δ)` are uniform on the product space and determine `q = v + Δ • u`.
Thus the coins are independent, including the global key when `n = 0`.

The sender authenticates a witness `x` by sending `x - u` and retaining tag `v`; the receiver
updates its key to `q + Δ • (x - u)`. Public linear combinations use the same coefficients for
values, tags and keys under one global key. Opening acceptance is exactly `k = m + x * Δ`.
Finiteness is required only for sampling, and no nontriviality or positive length is assumed.
This uses the same-ring ideal model, extending its algebra to commutative rings.

Sources: Elette Boyle et al., *Efficient Two-Round OT Extension and Silent Non-Interactive
Secure Computation*, CCS 2019, https://doi.org/10.1145/3319535.3354255;
Carsten Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
VOLE-in-the-Head*, CRYPTO 2023, Part V, §1.2, https://doi.org/10.1007/978-3-031-38554-4_19;
Kang Yang, Pratik Sarkar, Chenkai Weng and Xiao Wang, *QuickSilver: Efficient and Affordable
Zero-Knowledge Proofs for Circuits and Polynomials over Any Field*, CCS 2021, §2.2 and Fig. 5,
https://doi.org/10.1145/3460120.3484556. -/
theorem_wanted vole_itMac {R : Type*} [CommRing R] (n : ℕ) :
    (∀ [Fintype R] (requests : List Request), cachedIdeal R n requests =
      (Correlation.sample R n).map (fun c => requests.map fun
        | .sender => Sum.inl c.sender
        | .receiver => Sum.inr c.receiver)) ∧
    (∀ [Fintype R], Correlation.sample R n =
      (Cslib.Probability.PMF.uniformOfFintype ((Fin n → R) × (Fin n → R) × R)).map
        (fun t => Correlation.ofCoins t.1 t.2.1 t.2.2)) ∧
    (∀ c : Correlation R n, c.receiver.2 = c.sender.2 + c.receiver.1 • c.sender.1) ∧
    (∀ (c : Correlation R n) (x : Fin n → R) (i : Fin n),
      IsAuthenticated c.receiver.1 (x i) (c.sender.2 i)
        (correctedKey c.receiver.1 c.receiver.2 (x - c.sender.1) i)) ∧
    (∀ (ι : Type*) (s : Finset ι) (Δ : R) (x m k a : ι → R),
      (∀ i ∈ s, IsAuthenticated Δ (x i) (m i) (k i)) →
        IsAuthenticated Δ (∑ i ∈ s, a i • x i) (∑ i ∈ s, a i • m i)
          (∑ i ∈ s, a i • k i)) ∧
    (∀ Δ x m k : R, IsAuthenticated Δ x m k ↔ k = m + x * Δ)

end Cslib.Crypto.Protocols.VOLE
