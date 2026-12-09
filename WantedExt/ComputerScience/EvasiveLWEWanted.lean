/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Assumptions.LWE
public import CSLibExt.Crypto.Framework.FairSampling
public import MathlibExt.ComputerScience.DiscreteGaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public noncomputable section

set_option autoImplicit false

namespace Cslib.Crypto.PublicKey.Assumptions.EvasiveLWE

open Cslib.Crypto.Framework Cslib.Crypto.DiscreteGaussian
open Cslib.Probability.PMF (uniformOfFintype)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open scoped Matrix Cslib.Probability.PMF ENNReal

abbrev Bits := List Bool
abbrev Base (n m q : ℕ) := Matrix (Fin n) (Fin m) (ZMod q)
abbrev Preimage (m m' : ℕ) := Matrix (Fin m) (Fin m') ℤ

def matrixRows {α : Type} (a b : ℕ) (M : Matrix (Fin a) (Fin b) α) : List (List α) :=
  List.ofFn fun i => List.ofFn fun j => M i j

def matrixCode (n m q : ℕ) (B : Base n m q) : List (List ℕ) :=
  matrixRows n m (fun i j => (B i j).val)

def preimageCode (m m' : ℕ) (K : Option (Preimage m m')) : Bits :=
  match K with
  | none => bitEncode (false, ([] : List (List (Bool × ℕ))))
  | some K => bitEncode (true, matrixRows m m' (fun i j => (decide (K i j < 0), (K i j).natAbs)))

def reducePreimage (m m' q : ℕ) (K : Preimage m m') : Matrix (Fin m) (Fin m') (ZMod q) :=
  fun i j => (K i j : ZMod q)

def preimageWeight (m m' : ℕ) (σ : ℝ) (K : Preimage m m') : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianFunction σ (0 : EuclideanSpace ℝ (Fin m × Fin m'))
    (WithLp.toLp 2 (fun ij => (K ij.1 ij.2 : ℝ))))

structure Family (m m' q : ℕ → ℕ) where
  coins : Polynomial ℕ
  sample : (n : ℕ) → (Fin (coins.eval n) → Bool) → Base n (m' n) (q n) × Bits
  publicCoin : Bool
  keys : (n : ℕ) → PMF (Base n (m n) (q n) × Bits)
  preimage : (n : ℕ) → Base n (m n) (q n) → Bits → Base n (m' n) (q n) →
    PMF (Option (Preimage (m n) (m' n)))
  error₁ : (n : ℕ) → PMF ℤ
  error₂ : (n : ℕ) → PMF ℤ
  errorWidth₁ : ℕ → ℝ
  errorWidth₂ : ℕ → ℝ
  preimageWidth : ℕ → ℝ
  cutoff : Polynomial ℕ

def samplerLaw (m m' q : ℕ → ℕ) (F : Family m m' q) (n : ℕ) :
    PMF (Base n (m' n) (q n) × Bits) :=
  (uniformOfFintype (Fin (F.coins.eval n) → Bool)).map fun r =>
    let z := F.sample n r
    (z.1, if F.publicCoin then bitEncode (z.2, List.ofFn r) else z.2)

def errorGaussian (σ : ℝ) (χ : PMF ℤ) : Prop :=
  0 < σ ∧ ∀ z : ℤ,
    χ z = ENNReal.ofReal (gaussianFunction σ (0 : ℝ) (z : ℝ)) /
      ∑' w : ℤ, ENNReal.ofReal (gaussianFunction σ (0 : ℝ) (w : ℝ))

open Classical in
def preimageGaussian (n m m' q : ℕ) (σ : ℝ) (B : Base n m q) (P : Base n m' q)
    (μ : PMF (Option (Preimage m m'))) : Prop :=
  0 < σ ∧
    μ none = (if ∃ K : Preimage m m', B * reducePreimage m m' q K = P then 0 else 1) ∧
    ∀ K : Preimage m m', μ (some K) =
      if B * reducePreimage m m' q K = P then
        preimageWeight m m' σ K /
          ∑' L : {L : Preimage m m' // B * reducePreimage m m' q L = P},
            preimageWeight m m' σ L.val
      else 0

open Classical in
def badPreimage (m m' q : ℕ → ℕ) (F : Family m m' q) (n : ℕ) : PMF Bool :=
  (F.keys n).bind fun bt => (samplerLaw m m' q F n).bind fun pa =>
    (F.preimage n bt.1 bt.2 pa.1).map fun K =>
      match K with
      | none => true
      | some K => decide (∃ i j, ((F.cutoff.eval n : ℕ) : ℝ) < |(K i j : ℝ)|)

def Valid (m m' q : ℕ → ℕ) [∀ n, NeZero (q n)] (F : Family m m' q) : Prop :=
  (∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n ∧ m' n ≤ p.eval n ∧ (q n).size ≤ p.eval n) ∧
  (∀ n, 0 < F.cutoff.eval n ∧ 2 * F.cutoff.eval n < q n) ∧
  (∃ A : Bits × Bits → List (List ℕ) × Bits, IsPolyTime A ∧ ∀ n r,
    A (List.replicate n true, List.ofFn r) =
      (matrixCode n (m' n) (q n) (F.sample n r).1, (F.sample n r).2)) ∧
  (∃ G : TailAlgorithm, ∀ n : ℕ+,
    G.Realizes n [] ((F.keys n.val).map fun bt =>
      bitEncode (matrixCode n.val (m n.val) (q n.val) bt.1, bt.2))) ∧
  NegligibleAdv (fun n => dist ((F.keys n).map Prod.fst)
    (uniformOfFintype (Base n (m n) (q n)))) ∧
  (∀ n, errorGaussian (F.errorWidth₁ n) (F.error₁ n) ∧
    errorGaussian (F.errorWidth₂ n) (F.error₂ n)) ∧
  (∀ n bt, bt ∈ (F.keys n).support → ∀ pa, pa ∈ (samplerLaw m m' q F n).support →
    preimageGaussian n (m n) (m' n) (q n) (F.preimageWidth n) bt.1 pa.1
      (F.preimage n bt.1 bt.2 pa.1)) ∧
  (∃ I : TailAlgorithm, ∀ (n : ℕ+) bt, bt ∈ (F.keys n.val).support →
    ∀ pa, pa ∈ (samplerLaw m m' q F n.val).support →
      I.Realizes n
        (bitEncode (matrixCode n.val (m n.val) (q n.val) bt.1, bt.2,
          matrixCode n.val (m' n.val) (q n.val) pa.1))
        ((F.preimage n.val bt.1 bt.2 pa.1).map (preimageCode (m n.val) (m' n.val)))) ∧
  NegligibleAdv (fun n => winProb (badPreimage m m' q F n))

def antecedent (m m' q : ℕ → ℕ) [∀ n, NeZero (q n)] (F : Family m m' q)
    (random : Bool) (n : ℕ) : PMF Bits :=
  (F.keys n).bind fun bt => (samplerLaw m m' q F n).bind fun pa =>
    if random then
      (uniformOfFintype ((Fin (m n) → ZMod (q n)) × (Fin (m' n) → ZMod (q n)))).map fun c =>
        bitEncode (matrixCode n (m n) (q n) bt.1, List.ofFn (fun i => (c.1 i).val),
          List.ofFn (fun j => (c.2 j).val), pa.2)
    else
      (uniformOfFintype (Fin n → ZMod (q n))).bind fun s =>
        (lweErrors ((F.error₁ n).map fun z => (z : ZMod (q n))) (m n)).bind fun e₁ =>
          (lweErrors ((F.error₂ n).map fun z => (z : ZMod (q n))) (m' n)).map fun e₂ =>
            bitEncode (matrixCode n (m n) (q n) bt.1,
              List.ofFn (fun i => ((s ᵥ* bt.1 + e₁) i).val),
              List.ofFn (fun j => ((s ᵥ* pa.1 + e₂) j).val), pa.2)

def consequent (m m' q : ℕ → ℕ) [∀ n, NeZero (q n)] (F : Family m m' q)
    (random : Bool) (n : ℕ) : PMF Bits :=
  (F.keys n).bind fun bt => (samplerLaw m m' q F n).bind fun pa =>
    (F.preimage n bt.1 bt.2 pa.1).bind fun K =>
      if random then
        (uniformOfFintype (Fin (m n) → ZMod (q n))).map fun c =>
          bitEncode (matrixCode n (m n) (q n) bt.1, List.ofFn (fun i => (c i).val),
            preimageCode (m n) (m' n) K, pa.2)
      else
        (uniformOfFintype (Fin n → ZMod (q n))).bind fun s =>
          (lweErrors ((F.error₁ n).map fun z => (z : ZMod (q n))) (m n)).map fun e₁ =>
            bitEncode (matrixCode n (m n) (q n) bt.1,
              List.ofFn (fun i => ((s ᵥ* bt.1 + e₁) i).val), preimageCode (m n) (m' n) K, pa.2)

def observe (c : Polynomial ℕ) (n : ℕ) (μ : PMF Bits)
    (D : Bits → (Fin (c.eval n) → Bool) → Bool) : PMF Bool :=
  μ.bind fun x => (uniformOfFintype (Fin (c.eval n) → Bool)).map (D x)

def admissible (c : Polynomial ℕ)
    (D : (n : ℕ) → Bits → (Fin (c.eval n) → Bool) → Bool) : Prop :=
  ∃ A : Bits × Bits × Bits → Bool, IsPolyTime A ∧
    ∀ n x r, D n x r = A (List.replicate n true, x, List.ofFn r)

def indistinguishable (μ ν : ℕ → PMF Bits) : Prop :=
  ∀ c : Polynomial ℕ,
    AsymptoticallySecure (fun n D => advantage (observe c n (μ n) D) (observe c n (ν n) D))
      (admissible c)

/-- **The evasive LWE assumption.** For the efficient sampler specified by `F`, this is the
proposition
`(B, sᵀB + e₁ᵀ, sᵀP + e₂ᵀ, aux) ≈c (B, c₁ᵀ, c₂ᵀ, aux)` implies
`(B, sᵀB + e₁ᵀ, K, aux) ≈c (B, c₁ᵀ, K, aux)`.
Here `P` has size `n × m'`, `B` has size `n × m`, and `K` is an integer `m × m'` matrix;
`BK = P` is modulo `q`. The sampler and key generation are independent. Secrets and random
rows are independent uniform residues; the two error vectors have independent centered
integer discrete-Gaussian coordinates, reduced modulo `q`, with widths `errorWidth₁` and
`errorWidth₂`. All three Gaussian widths, `errorWidth₁`, `errorWidth₂`, and `preimageWidth`,
are positive. Conditional on generated keys and sampler outputs, each successful `K` has
probability proportional to `exp (-π ‖K‖²_F / preimageWidth²)` on the entire preimage fibre.
The trapdoor is used by the efficient preimage sampler and is never in either public view.

The following explicit conventions make the idealized page total. Trapdoor generation's
matrix marginal is negligibly statistically distant from uniform. A preimage sampler returns
`none` exactly for an empty fibre; the total probability of failure or of an entry exceeding
the positive polynomial cutoff is negligible, and twice that cutoff is less than `q`.
There is no bounded-support assertion about an untruncated Gaussian. The matrix dimensions
`m` and `m'` and the modulus bit length `q.size` are polynomially bounded in `n`.
Sampler coins have a polynomial fair-bit budget and a single polynomial-time evaluator;
when `publicCoin = true`, `aux` includes all those coins.
Key generation and preimage sampling use `TailAlgorithm`'s almost-sure termination and
negligible polynomial-time-overrun convention. Both indistinguishability clauses use the same
uniform polynomial-time bitstring algorithms with arbitrary polynomial fair-bit budgets and
canonical binary encodings. The error vectors reuse `lweErrors` from the LWE module.
This defines an assumption for this sampler; it does not assert that the implication holds.

Sources: H. Wee, "Optimal Broadcast Encryption and CP-ABE from Evasive Lattice Assumptions",
EUROCRYPT (2022); R. Tsabary, "Candidate Witness Encryption from Lattice Techniques", CRYPTO
(2022); V. Vaikuntanathan, H. Wee and D. Wichs, "Witness Encryption and Null-IO from Evasive
LWE", ASIACRYPT (2022), https://eprint.iacr.org/2022/1140. -/
def_wanted evasiveLWE (m m' q : ℕ → ℕ) [∀ n, NeZero (q n)] (F : Family m m' q)
    (_hValid : Valid m m' q F) :
    {E : Prop // E ↔
      (indistinguishable (antecedent m m' q F false) (antecedent m m' q F true) →
        indistinguishable (consequent m m' q F false) (consequent m m' q F true))}

end Cslib.Crypto.PublicKey.Assumptions.EvasiveLWE
