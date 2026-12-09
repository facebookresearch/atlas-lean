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

/-- **A public-matrix LWE condition with an independent uniform secret.**
At security parameter $n\in\mathbb N$, let $m,m'$ be dimensions and let $q>0$ be a modulus.
One polynomial in $n$ bounds both dimensions and the binary length of $q$.
A sampler returns an $n\times m'$ residue matrix $P$ and an auxiliary word $a$.
One polynomial-time evaluator uses unary $n$ and polynomially many fair bits;
in the public-coin case $a$ includes those bits. Independently, a key generator returns
an $n\times m$ residue matrix $B$ and a private trapdoor. The marginal law of $B$ is
negligibly close to uniform in statistical distance.

Take an independent uniform secret row $s$ of length $n$. Let $e_1,e_2$ be independent
error rows of lengths $m,m'$, independent of the keys, sampler and secret. Their entries
are independent centred integer Gaussians reduced modulo $q$; at positive width $w_i$
the integer mass at $z$ is proportional to $\exp(-\pi z^2/w_i^2)$.
Write $u=sB+e_1$ and $v=sP+e_2$ over the residues modulo $q$. Let $c_1,c_2$ be fresh
independent uniform residue rows of the same lengths as $u,v$, respectively.

Given a generated key and a sampler output in their supports, the trapdoor sampler
returns failure on an empty fibre. Otherwise it returns an integer $m\times m'$ matrix $K$
with $BK=P\pmod q$; its law on the entire fibre has mass proportional to
$\exp(-\pi\lVert K\rVert_F^2/w_K^2)$, where $w_K>0$ and the norm is Frobenius.
For a positive polynomial cutoff $t$ with $2t(n)<q$, failure or an absolute entry
larger than $t(n)$ has negligible probability. Write $k$ for the tagged result, including
failure. Key generation and preimage sampling each use one fair-bit algorithm that halts
almost surely and has a negligible polynomial-time overrun probability on its polynomial
input envelope for each positive $n$. All supported preimage inputs fit that envelope.

For this family the condition is the following implication:
$(B,u,v,a)\approx_c(B,c_1,c_2,a)$ implies $(B,u,k,a)\approx_c(B,c_1,k,a)$.
Here $\approx_c$ means negligible absolute acceptance-probability difference for each
uniform polynomial-time distinguisher on unary $n$ and canonically encoded inputs, with
any polynomial budget of fair bits. This specifies a proposition; it does not prove it.

Source: V. Vaikuntanathan, H. Wee and D. Wichs, “Witness Encryption and Null-IO from
Evasive LWE”, ASIACRYPT 2022, §§1.3 and 3, equations (3)–(4), for comparison: their
own games hide the matrix and use a jointly sampled secret.

Source: H. Wee, “Optimal Broadcast Encryption and CP-ABE from Evasive Lattice
Assumptions”, EUROCRYPT 2022, for a related public-matrix assumption.

Source: R. Tsabary, “Candidate Witness Encryption from Lattice Techniques”, CRYPTO 2022,
for a related formulation. -/
def_wanted publicMatrixUniformSecretEvasiveLWE (m m' q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (F : Family m m' q) (_hValid : Valid m m' q F) :
    {E : Prop // E ↔
      (indistinguishable (antecedent m m' q F false) (antecedent m m' q F true) →
        indistinguishable (consequent m m' q F false) (consequent m m' q F true))}

end Cslib.Crypto.PublicKey.Assumptions.EvasiveLWE
