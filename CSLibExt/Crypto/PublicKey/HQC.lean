/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import CSLibExt.Crypto.Framework.Games
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.Ideal.Quotient.Defs

@[expose] public section

namespace Cslib.Crypto.HQC

open scoped BigOperators Matrix

abbrev Word (n : ℕ) := Fin n → ZMod 2

abbrev CyclicRing (n : ℕ) :=
  Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ n - 1 : Polynomial (ZMod 2))}

/-- A coordinate model of the binary cyclic quotient ring `F₂[X]/(X^n - 1)`: an additive bijection
with `F₂^n` under which ring products become circulant matrix–vector products. Any such
bijection qualifies; the coordinate map is not fixed. -/
structure CyclicModel (n : ℕ) where
  coordinates : CyclicRing n ≃+ Word n
  circulant_mul : ∀ a b, coordinates (a * b) =
    Matrix.circulant (coordinates a) *ᵥ coordinates b

noncomputable def CyclicModel.mul {n : ℕ} (R : CyclicModel n) (a b : Word n) : Word n :=
  R.coordinates (R.coordinates.symm a * R.coordinates.symm b)

def truncate {l n : ℕ} (hln : l ≤ n) (v : Word n) : Word l :=
  fun i => v (Fin.castLE hln i)

def pad {l n : ℕ} (v : Word l) : Word n :=
  fun i => if hi : i.val < l then v ⟨i.val, hi⟩ else 0

def parity {n : ℕ} (v : Word n) : ZMod 2 := ∑ i, v i

/-- Acyclic, fan-in-two NAND circuits; inputs precede gate outputs in the wire list. -/
structure NANDCircuit (inputs outputs : ℕ) where
  gates : List (ℕ × ℕ)
  acyclic : ∀ i (hi : i < gates.length),
    (gates[i]).1 < inputs + i ∧ (gates[i]).2 < inputs + i
  output : Fin outputs → Fin (inputs + gates.length)

def NANDCircuit.eval {a b : ℕ} (C : NANDCircuit a b) (input : Fin a → Bool) :
    Fin b → Bool :=
  let wires := C.gates.foldl (fun wires gate =>
    wires ++ [!(wires.getD gate.1 false && wires.getD gate.2 false)]) (List.ofFn input)
  fun j => wires.getD (C.output j).val false

/-- Uniform finite sampling, including on nonempty fixed-weight and parity fibers. -/
@[deprecated "Use `Cslib.Probability.PMF.uniformOfFintype`." (since := "2026-12-15")]
noncomputable def uniform (A : Type*) [Fintype A] [Nonempty A] : PMF A :=
  Cslib.Probability.PMF.uniformOfFintype A

noncomputable def uniformWhere (A : Type*) [Fintype A] (P : A → Prop)
    (hp : ∃ a, P a) : PMF A := by
  classical
  letI : Nonempty {a : A // P a} := ⟨⟨hp.choose, hp.choose_spec⟩⟩
  exact (Cslib.Probability.PMF.uniformOfFintype {a : A // P a}).map Subtype.val

noncomputable def fixedWeight (n w : ℕ) (hw : ∃ v : Word n, hammingNorm v = w) :
    PMF (Word n) := uniformWhere (Word n) (fun v => hammingNorm v = w) hw

noncomputable def fixedParity (n : ℕ) (hn : 0 < n) (p : ZMod 2) : PMF (Word n) :=
  uniformWhere (Word n) (fun v => parity v = p)
    ⟨Pi.single ⟨0, hn⟩ p, by simp [parity]⟩

def optionBits {k : ℕ} (m : Option (Word k)) : Fin (k + 1) → Bool :=
  fun i => if hi : i.val < k then
    match m with
    | none => false
    | some v => decide (v ⟨i.val, hi⟩ ≠ 0)
  else m.isSome

/-- A public concatenated code with a bounded decoder: an outer Reed–Solomon code of length `n₁`
and dimension `rsDimension` over `F` at distinct evaluation points; an inner code, an injective
additive map from `F` onto a Reed–Muller code `RM(rmOrder, rmDimension)` whose coordinates are
repeated `repetitions` times (`repetitions = 1` gives the ordinary Reed–Muller code); a generator
matrix of their concatenation; and a decoder that returns `m` from every codeword of `m` plus an
error of Hamming weight at most `radius`, computed by a NAND circuit with at most `decoderBudget`
gates. -/
structure PublicCode (F : Type*) [Field F] [Fintype F] (n₁ n₂ k : ℕ)
    (decoderBudget : ℕ) where
  rsDimension : ℕ
  rsDimension_pos : 0 < rsDimension
  rsDimension_le : rsDimension ≤ n₁
  evaluationPoints : Fin n₁ → F
  distinctPoints : Function.Injective evaluationPoints
  rmDimension : ℕ
  rmOrder : ℕ
  rmOrder_le : rmOrder ≤ rmDimension
  repetitions : ℕ
  repetitions_pos : 0 < repetitions
  rmIndex : Fin n₂ ≃ Fin repetitions × Word rmDimension
  inner : F →+ Word n₂
  inner_injective : Function.Injective inner
  inner_range : ∀ v : Word n₂, (∃ a, inner a = v) ↔
    ∃ p : MvPolynomial (Fin rmDimension) (ZMod 2),
      p.totalDegree ≤ rmOrder ∧ ∀ j, v j = MvPolynomial.eval (rmIndex j).2 p
  generator : Matrix (Fin k) (Fin (n₁ * n₂)) (ZMod 2)
  concatenation : ∀ v : Word (n₁ * n₂),
    v ∈ CodingTheory.LinearCode.ofGenerator generator ↔
      ∃ outer : Fin n₁ → F, outer ∈ CodingTheory.ReedSolomon.code evaluationPoints rsDimension ∧
        ∀ i j, v (finProdFinEquiv (i, j)) = inner (outer i) j
  decoder : Word (n₁ * n₂) → Option (Word k)
  radius : ℕ
  decode_small_error : ∀ m err, hammingNorm err ≤ radius →
    decoder (CodingTheory.LinearCode.encode generator m + err) = some m
  decoderCircuit : NANDCircuit (n₁ * n₂) (k + 1)
  decoderCircuit_correct : ∀ v,
    decoderCircuit.eval (fun i => decide (v i ≠ 0)) = optionBits (decoder v)
  decoderCircuit_bound : decoderCircuit.gates.length ≤ decoderBudget

structure Parameters (n : ℕ) where
  prime : n.Prime
  w : ℕ
  wr : ℕ
  we : ℕ
  w_le : w ≤ n
  wr_le : wr ≤ n
  we_le : we ≤ n
  weight_nonempty : ∃ v : Word n, hammingNorm v = w
  randomizer_nonempty : ∃ v : Word n, hammingNorm v = wr
  error_nonempty : ∃ v : Word n, hammingNorm v = we

noncomputable def keyGeneration {n : ℕ} (R : CyclicModel n) (P : Parameters n) :
    PMF ((Word n × Word n) × Word n) :=
  (Cslib.Probability.PMF.uniformOfFintype (Word n)).bind fun h =>
    (fixedWeight n P.w P.weight_nonempty).bind fun x =>
      (fixedWeight n P.w P.weight_nonempty).map fun y => ((h, x + R.mul h y), y)

noncomputable def encryptionCoins {n l : ℕ} (R : CyclicModel n) (hln : l ≤ n)
    (encoded : Word l) (pk : Word n × Word n) (r₁ r₂ e : Word n) : Word n × Word l :=
  (r₁ + R.mul pk.1 r₂, truncate hln (pad encoded + R.mul pk.2 r₂ + e))

noncomputable def encryption {n l : ℕ} (R : CyclicModel n) (P : Parameters n)
    (hln : l ≤ n) (encoded : Word l) (pk : Word n × Word n) : PMF (Word n × Word l) :=
  (fixedWeight n P.wr P.randomizer_nonempty).bind fun r₁ =>
    (fixedWeight n P.wr P.randomizer_nonempty).bind fun r₂ =>
      (fixedWeight n P.we P.error_nonempty).map fun e =>
        encryptionCoins R hln encoded pk r₁ r₂ e

def blocks {b n : ℕ} (v : Fin b → Word n) : Word (b * n) :=
  fun i => let j := finProdFinEquiv.symm i; v j.1 j.2

noncomputable def twoReal {n : ℕ} (R : CyclicModel n) (P : Parameters n) :
    PMF (Word (2 * n)) :=
  (keyGeneration R P).map fun key => blocks ![key.1.1, key.1.2]

noncomputable def uniformKey {n : ℕ} (P : Parameters n) : PMF (Word n × Word n) :=
  (Cslib.Probability.PMF.uniformOfFintype (Word n)).bind fun h =>
    (fixedParity n P.prime.pos ((P.w : ZMod 2) * (1 + parity h))).map fun s => (h, s)

noncomputable def twoUniform {n : ℕ} (P : Parameters n) : PMF (Word (2 * n)) :=
  (uniformKey P).map fun pk => blocks ![pk.1, pk.2]

noncomputable def threeReal {n : ℕ} (R : CyclicModel n) (P : Parameters n) :
    PMF (Word (4 * n)) :=
  (keyGeneration R P).bind fun key =>
    (fixedWeight n P.wr P.randomizer_nonempty).bind fun r₁ =>
      (fixedWeight n P.wr P.randomizer_nonempty).bind fun r₂ =>
        (fixedWeight n P.we P.error_nonempty).map fun e =>
          blocks ![key.1.1, key.1.2, r₁ + R.mul key.1.1 r₂, R.mul key.1.2 r₂ + e]

noncomputable def threeUniform {n : ℕ} (P : Parameters n) : PMF (Word (4 * n)) :=
  (uniformKey P).bind fun pk =>
    (fixedParity n P.prime.pos ((P.wr : ZMod 2) * (1 + parity pk.1))).bind fun u =>
      (fixedParity n P.prime.pos (parity pk.2 * (P.wr : ZMod 2) + P.we)).map fun z =>
        blocks ![pk.1, pk.2, u, z]

/-- The probability that the circuit accepts when its first `a` inputs are drawn from `μ` and its
remaining `coins` inputs are independent uniform bits. -/
noncomputable def accepts {a : ℕ} (μ : PMF (Word a)) (coins : ℕ)
    (C : NANDCircuit (a + coins) 1) : ℝ :=
  ((μ.bind fun v => (Cslib.Probability.PMF.uniformOfFintype (Fin coins → Bool)).map fun r =>
    C.eval (fun i => if hi : i.val < a then decide (v ⟨i.val, hi⟩ ≠ 0)
      else r ⟨i.val - a, by omega⟩) 0) true).toReal

def PolynomialBound (size : ℕ → ℕ) : Prop :=
  ∃ c exponent : ℕ, ∀ t, size t ≤ c * (t + 1) ^ exponent

def Negligible (ε : ℕ → ℝ) : Prop :=
  Asymptotics.SuperpolynomialDecay Filter.atTop (fun t : ℕ => (t + 1 : ℝ)) ε

/-- Nonuniform computational indistinguishability against randomized polynomial-size
NAND circuit families, with negligible distinguishing advantage. -/
def ComputationallyIndistinguishable {a : ℕ → ℕ}
    (μ ν : (t : ℕ) → PMF (Word (a t))) : Prop :=
  ∀ (coins : ℕ → ℕ) (C : (t : ℕ) → NANDCircuit (a t + coins t) 1),
    PolynomialBound (fun t => coins t + (C t).gates.length) →
      Negligible (fun t => accepts (μ t) (coins t) (C t) - accepts (ν t) (coins t) (C t))

/-- An HQC-PKE specification over a cyclic model, parameters with weights `w`, `w_r`, `w_e`, and a
public code with generator matrix `G` and decoder: a scheme whose key generation draws `h`
uniformly and `x, y` uniformly of weight `w`, and outputs the public key `(h, s)` with
`s = x + h y` and the secret key `y`; whose encryption of `m` under `(h, s)` draws `r₁, r₂`
uniformly of weight `w_r` and `e` uniformly of weight `w_e`, and outputs `u = r₁ + h r₂` and
`v = trunc(m G + s r₂ + e)`, where `m G` is padded with zeros to length `n` and `trunc` keeps the
first `n₁ n₂` coordinates; and whose decryption of `(u, v)` with `y` applies the decoder to
`v - trunc(u y)`. It also records, for all `h, x, y, r₁, r₂, e, m`, with `s = x + h y` and
`(u, v)` as above, the received-word identity `v - trunc(u y) = m G + trunc(x r₂ - r₁ y + e)`,
and, when `x, y` have weight `w`, `r₁, r₂` weight `w_r` and `e` weight `w_e`, the syndrome
parities `parity(s) = w (1 + parity(h))`, `parity(r₁ + h r₂) = w_r (1 + parity(h))` and
`parity(s r₂ + e) = parity(s) w_r + w_e` (mod 2). -/
structure Specification {F : Type*} [Field F] [Fintype F] {n n₁ n₂ k d : ℕ}
    (R : CyclicModel n) (P : Parameters n) (C : PublicCode F n₁ n₂ k d)
    (hln : n₁ * n₂ ≤ n) where
  scheme : Cslib.Crypto.Framework.PKEScheme (Word k) (Word n × Word n) (Word n)
    (Word n × Word (n₁ * n₂))
  keygen_eq : scheme.gen = keyGeneration R P
  encrypt_eq : ∀ pk m, scheme.enc pk m =
    encryption R P hln (CodingTheory.LinearCode.encode C.generator m) pk
  decrypt_eq : ∀ y ciphertext, scheme.dec y ciphertext =
    C.decoder (ciphertext.2 - truncate hln (R.mul ciphertext.1 y))
  received_word : ∀ h x y r₁ r₂ e m,
    let encoded := CodingTheory.LinearCode.encode C.generator m
    let ciphertext := encryptionCoins R hln encoded (h, x + R.mul h y) r₁ r₂ e
    ciphertext.2 - truncate hln (R.mul ciphertext.1 y) =
      encoded + truncate hln (R.mul x r₂ - R.mul r₁ y + e)
  syndrome_parities : ∀ h x y r₁ r₂ e,
    hammingNorm x = P.w → hammingNorm y = P.w →
    hammingNorm r₁ = P.wr → hammingNorm r₂ = P.wr → hammingNorm e = P.we →
    let s := x + R.mul h y
    parity s = (P.w : ZMod 2) * (1 + parity h) ∧
      parity (r₁ + R.mul h r₂) = (P.wr : ZMod 2) * (1 + parity h) ∧
      parity (R.mul s r₂ + e) = parity s * (P.wr : ZMod 2) + P.we

/-- A family of HQC-PKE specifications indexed by the security parameter `t`, with the proposition
that both syndrome experiments are computationally indistinguishable from their uniform
counterparts: the two-block experiment `(h, x + h y)`, and a three-block experiment whose last
block `s r₂ + e` is kept whole with its parity. That three-block assumption is stronger than the
specification's 3-DQCSD-PT, which truncates the last block to `n₁ n₂` coordinates and puts no
parity constraint on it. -/
structure Family {F : ℕ → Type*} [∀ t, Field (F t)] [∀ t, Fintype (F t)]
    {n n₁ n₂ k d : ℕ → ℕ} (R : (t : ℕ) → CyclicModel (n t))
    (P : (t : ℕ) → Parameters (n t))
    (C : (t : ℕ) → PublicCode (F t) (n₁ t) (n₂ t) (k t) (d t))
    (hln : ∀ t, n₁ t * n₂ t ≤ n t) where
  instances : (t : ℕ) → Specification (R t) (P t) (C t) (hln t)
  securityAssumptions : Prop
  assumptions_eq : securityAssumptions =
    (ComputationallyIndistinguishable (fun t => twoReal (R t) (P t))
        (fun t => twoUniform (P t)) ∧
      ComputationallyIndistinguishable (fun t => threeReal (R t) (P t))
        (fun t => threeUniform (P t)))

end Cslib.Crypto.HQC

end
