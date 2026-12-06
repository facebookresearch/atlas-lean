/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.PuncturablePRF

/-!
# Puncturable pseudorandom functions

A characterization of singleton and finite-set puncturability using independent uniform
samples, with the security parameter separate from the input and output lengths.
-/

@[expose] public section

namespace Cslib.Crypto.PRF

open Cslib.Crypto.Framework (NegligibleAdv advantage)

local notation "U" => Cslib.Probability.PMF.uniformOfFintype

/-- **Puncturable pseudorandom functions, including finite-set puncturing.** For input length
`ℓ n` and output length `m n` at security parameter `n`, the singleton predicate is equivalent
to ordinary PRF security, exact preservation of evaluation at every other input, and negligible
selective distinguishing advantage between the punctured key together with the true value at
the chosen point and the same punctured key together with an independent uniform output.
The finite-set predicate has the analogous characterization with correctness outside the chosen
set and a joint challenge vector: all true values on that set versus independent uniform values.
For the empty set correctness holds everywhere and the challenge vector is empty.

The first-phase target and continuation `A n r` depend only on adversary coins `r`, independent
of the key and ideal challenge. The continuation retains the first-phase state. Evaluation at
a punctured input is unrestricted. Keys and adversary coin spaces are finite and nonempty;
bit-string domains and codomains are finite and nonempty, including at length zero.
Security is relative to the supplied admissibility classes, as in `PRFSecure`: the computational
interpretation uses efficient adversary families and polynomially bounded selected sets.
The predicates do not themselves impose running-time conditions on the scheme algorithms.

Source: A. Sahai and B. Waters, "How to Use Indistinguishability Obfuscation: Deniable Encryption,
and More", STOC 2014; IACR ePrint 2013/454, Definition 7. Related formulations: D. Boneh and
B. Waters, "Constrained Pseudorandom Functions and Their Applications", ASIACRYPT 2013;
E. Boyle, S. Goldwasser and I. Ivan, "Functional Signatures and Pseudorandom Functions",
PKC 2014; A. Kiayias, S. Papadopoulos, N. Triandopoulos and T. Zacharias,
"Delegatable Pseudorandom Functions and Applications", CCS 2013. -/
theorem_wanted puncturablePRF_iff {K PK PS S R T : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    (ℓ m : ℕ → ℕ)
    (F : (n : ℕ) → K n → (Fin (ℓ n) → Bool) → (Fin (m n) → Bool))
    (puncture : (n : ℕ) → K n → (Fin (ℓ n) → Bool) → PK n)
    (eval : (n : ℕ) → PK n → (Fin (ℓ n) → Bool) → Option (Fin (m n) → Bool))
    (punctureSet : (n : ℕ) → K n → Finset (Fin (ℓ n) → Bool) → PS n)
    (evalSet : (n : ℕ) → PS n → (Fin (ℓ n) → Bool) → Option (Fin (m n) → Bool))
    (AdmPRF : ((n : ℕ) → S n → OracleComp (Fin (ℓ n) → Bool) (Fin (m n) → Bool) Bool) → Prop)
    (AdmPoint : ((n : ℕ) → R n → Σ _ : (Fin (ℓ n) → Bool),
      PK n → (Fin (m n) → Bool) → Bool) → Prop)
    (AdmSet : ((n : ℕ) → T n → Σ t : Finset (Fin (ℓ n) → Bool),
      PS n → (t → (Fin (m n) → Bool)) → Bool) → Prop) :
    (IsPuncturablePRF F puncture eval AdmPRF AdmPoint ↔
      PRFSecure F AdmPRF ∧
      (∀ n k xStar x, x ≠ xStar → eval n (puncture n k xStar) x = some (F n k x)) ∧
      ∀ A, AdmPoint A → NegligibleAdv fun n => advantage
        ((U (R n × K n)).map fun (r, k) =>
          (A n r).2 (puncture n k (A n r).1) (F n k (A n r).1))
        ((U (R n × (K n × (Fin (m n) → Bool)))).map fun (r, k, y) =>
          (A n r).2 (puncture n k (A n r).1) y)) ∧
    (IsSetPuncturablePRF F punctureSet evalSet AdmPRF AdmSet ↔
      PRFSecure F AdmPRF ∧
      (∀ n k t x, x ∉ t → evalSet n (punctureSet n k t) x = some (F n k x)) ∧
      ∀ A, AdmSet A → NegligibleAdv fun n => advantage
        ((U (T n × K n)).map fun (r, k) =>
          (A n r).2 (punctureSet n k (A n r).1) (fun x : (A n r).1 => F n k x))
        ((U (T n × (K n × ((Fin (ℓ n) → Bool) → (Fin (m n) → Bool))))).map
          fun (r, k, f) => (A n r).2 (punctureSet n k (A n r).1)
            (fun x : (A n r).1 => f x)))

end Cslib.Crypto.PRF

end
