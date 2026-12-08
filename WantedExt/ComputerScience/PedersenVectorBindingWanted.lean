/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Protocols.Commitment.Pedersen
public import CSLibExt.Crypto.PublicKey.Assumptions
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay

@[expose] public section

namespace Cslib.Crypto.Protocols.Commitment.PedersenVector

open Cslib.Crypto.PublicKey Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

/-- A whole-vector opening consists of the message vector and its blinding. -/
abbrev Opening (q n : ℕ) := (Fin n → ZMod q) × ZMod q

/-- An adversary receives all public parameters and uniform private coins. -/
abbrev Adversary (G : Type*) (q n : ℕ) (R : Type*) :=
  (Fin (n + 1) → G) → R → Opening q n × Opening q n

/-- The last parameter blinds the vector; the scalar factors reuse `Pedersen.commitValue`. -/
def commitValue {G : Type*} [CommGroup G] (q n : ℕ)
    (params : Fin (n + 1) → G) (o : Opening q n) : G :=
  gpow (params (Fin.last n)) o.2 *
    ∏ i : Fin n, Pedersen.commitValue (params i.castSucc) 1 (o.1 i) (0 : ZMod q)

/-- Success probability for distinct full openings of the same commitment, with independent
uniform nonzero parameter exponents and independent uniform adversarial coins. -/
noncomputable def bindingAdvantage {G R : Type*} [CommGroup G] [DecidableEq G]
    (q n : ℕ) [NeZero q] [Fintype R] [Nonempty R] (base : G)
    (A : Adversary G q n R) : ℝ := by
  classical
  exact winProb ((uniformOfFintype (Fin (n + 1) → (ZMod q)ˣ)).bind fun x =>
    (uniformOfFintype R).map fun s =>
      let params := fun i => gpow base (x i : ZMod q)
      let out := A params s
      decide (out.1 ≠ out.2 ∧ commitValue q n params out.1 = commitValue q n params out.2))

/-- Independent coins choose a challenge coordinate, the other parameter exponents, and the
binding adversary's private coins. -/
abbrev ReductionCoins (q n : ℕ) (R : Type*) :=
  Fin (n + 1) × (Fin (n + 1) → (ZMod q)ˣ) × R

/-- Embed the challenge in a random coordinate and solve its coefficient in the opening
relation. The identity challenge has discrete logarithm zero. -/
def reduction {G R : Type*} [CommGroup G] [DecidableEq G] (q n : ℕ) [Fact q.Prime]
    (base : G) (A : Adversary G q n R) : G → ReductionCoins q n R → ZMod q :=
  fun y ω =>
    if y = 1 then 0 else
      let j := ω.1
      let x := ω.2.1
      let out := A (fun i => if i = j then y else gpow base (x i : ZMod q)) ω.2.2
      let d : Fin (n + 1) → ZMod q :=
        Fin.lastCases (out.1.2 - out.2.2) (fun i => out.1.1 i - out.2.1 i)
      (-(∑ i : Fin (n + 1), if i = j then 0 else (x i : ZMod q) * d i)) / d j

/-- **Computational binding of multi-generator Pedersen vector commitments.** In a family of
finite groups of prime order, with positive polynomially bounded vector lengths, discrete-log
hardness implies negligible probability of finding distinct openings with equal commitments.
The public parameters are independent uniform nonidentity elements: exponentiation of uniform
units by a nonidentity base in a prime-order group gives exactly this distribution. Parameters
may coincide. The commitment is `h^r * ∏ i, g_i^(a_i)`.

`AdmissibleBinding` and `AdmissibleDLog` specify the intended adversary classes; instantiate them
with PPT families under efficient group and field encodings. `hred` records the required
efficiency closure of the explicit reduction. This is an admissibility-parametrized security
statement, not a definition of PPT by a bound on oracle queries. `SuperpolynomialDecay` at the
natural security parameter expresses negligible real success probability.

The reduction loses at most `(n + 1) * q / (q - 1)`, bounded by `2 * (n + 1)` for prime `q`.
The conditioning factor is necessary because `Assumptions.dlogAdvantage` includes the identity
challenge. The scalar prerequisite `Pedersen.bindingAdvantage_le` uses an identity-excluding
game. Here success tests distinct openings directly, including the blinding; it does not use
the generic game's distinct-message predicate or position-binding authentication proofs.

Sources: J. Bootle, A. Cerulli, P. Chaidos, J. Groth, and C. Petit,
*Efficient Zero-Knowledge Arguments for Arithmetic Circuits in the Discrete Log Setting*,
EUROCRYPT 2016, Section 2, DOI 10.1007/978-3-662-49896-5_12;
B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell,
*Bulletproofs: Short Proofs for Confidential Transactions and More*, IEEE S&P 2018,
Section 2, DOI 10.1109/SP.2018.00020. -/
theorem_wanted computationallyBinding_of_dlog
    {G R : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, Fintype (G k)]
    [∀ k, DecidableEq (G k)] [∀ k, Fintype (R k)] [∀ k, Nonempty (R k)]
    (q n : ℕ → ℕ) [∀ k, Fact (q k).Prime] [∀ k, NeZero (q k)]
    (base : (k : ℕ) → G k) (hcard : ∀ k, Fintype.card (G k) = q k)
    (hbase : ∀ k, base k ≠ 1) (hn : ∀ k, 1 ≤ n k)
    (hnpoly : ∃ c d : ℕ, ∀ k, n k + 1 ≤ c * (k + 1) ^ d)
    (AdmissibleBinding : ((k : ℕ) → Adversary (G k) (q k) (n k) (R k)) → Prop)
    (AdmissibleDLog :
      ((k : ℕ) → G k → ReductionCoins (q k) (n k) (R k) → ZMod (q k)) → Prop)
    (hred : ∀ A, AdmissibleBinding A →
      AdmissibleDLog (fun k => reduction (q k) (n k) (base k) (A k)))
    (hDL : ∀ B, AdmissibleDLog B →
      Asymptotics.SuperpolynomialDecay Filter.atTop (fun k : ℕ => (k : ℝ))
        (fun k => Assumptions.dlogAdvantage (q k) (base k) (B k))) :
    ∀ A, AdmissibleBinding A →
      Asymptotics.SuperpolynomialDecay Filter.atTop (fun k : ℕ => (k : ℝ))
        (fun k => bindingAdvantage (q k) (n k) (base k) (A k))

end Cslib.Crypto.Protocols.Commitment.PedersenVector

end
