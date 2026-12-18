/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Crypto.PublicKey.Assumptions
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Cyclic and prime-order group families

Candidate setup and group algorithms for a family of finite groups indexed by descriptions, the
discrete-logarithm, computational and decisional Diffie–Hellman experiments averaged over setup,
and `cyclicGroupFamily`, the predicates classifying the candidates that are efficient cyclic,
prime-order or decodable group families.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Families

open MetaMathlibExt (BitstringEncoding)
open Cslib.Complexity (IsPolyTime IsPolyTimeWithEncoding)
open Cslib.Probability.PMF (uniformOfFintype)

/-- Candidate algorithms of a group family with descriptions `d : D` and groups `G d`: an
element encoding `encode d : G d → List Bool`; a sampler `sample` taking the unary security
parameter and random bits to a description, with `randomBits` the polynomial number of random
bits; the public generator encoding `generator d` and order `order d`; and multiplication,
inversion and equality test on encoded elements (`multiply`, `invert`, `equal`). No efficiency
or correctness is required here; `cyclicGroupFamily` states both. -/
structure GroupFamilyAlgorithms (D : Type) (G : D → Type) where
  encode : (d : D) → G d → List Bool
  sample : List Bool × List Bool → D
  randomBits : Polynomial ℕ
  generator : D → List Bool
  order : D → ℕ
  multiply : D × List Bool × List Bool → List Bool
  invert : D × List Bool → List Bool
  equal : D × List Bool × List Bool → Bool

/-- Setup on unary input, using uniformly random bits of polynomially bounded length. -/
noncomputable def setup {D : Type} {G : D → Type}
    (F : GroupFamilyAlgorithms D G) (n : ℕ) : PMF D :=
  (uniformOfFintype (Fin (F.randomBits.eval n) → Bool)).map fun r =>
    F.sample (List.replicate n true, List.ofFn r)

/-- Prime order for every description that setup can produce. -/
def HasPrimeOrder {D : Type} {G : D → Type}
    (F : GroupFamilyAlgorithms D G) (q : D → ℕ) : Prop :=
  ∀ n d, d ∈ (setup F n).support → Nat.Prime (q d)

/-- Polynomial-time recognition of the image of the public element encoding. -/
def HasDecodableEncoding {D : Type} [BitstringEncoding D] {G : D → Type}
    (F : GroupFamilyAlgorithms D G) : Prop :=
  ∃ recognize : D × List Bool → Bool, IsPolyTime recognize ∧
    ∀ n d, d ∈ (setup F n).support → ∀ s,
      recognize (d, s) = true ↔ ∃ x : G d, F.encode d x = s

/-- The DL experiment averaged over setup; the adversary receives the description. -/
noncomputable def dlogGame {D : Type} {G : D → Type}
    [∀ d, CommGroup (G d)] [∀ d, DecidableEq (G d)]
    (F : GroupFamilyAlgorithms D G) (q : D → ℕ) [∀ d, NeZero (q d)]
    (g : (d : D) → G d) (n : ℕ) {S : Type} [Fintype S] [Nonempty S]
    (A : (d : D) → G d → S → ZMod (q d)) : PMF Bool :=
  (setup F n).bind fun d => Assumptions.dlogGame (q d) (g d) (A d)

/-- The CDH experiment averaged over setup, with modular exponents. -/
noncomputable def cdhGame {D : Type} {G : D → Type}
    [∀ d, CommGroup (G d)] [∀ d, DecidableEq (G d)]
    (F : GroupFamilyAlgorithms D G) (q : D → ℕ) [∀ d, NeZero (q d)]
    (g : (d : D) → G d) (n : ℕ) {S : Type} [Fintype S] [Nonempty S]
    (A : (d : D) → G d → G d → S → G d) : PMF Bool :=
  (setup F n).bind fun d => Assumptions.cdhGame (q d) (g d) (A d)

/-- The real DDH experiment averaged over setup. -/
noncomputable def ddhReal {D : Type} {G : D → Type} [∀ d, CommGroup (G d)]
    (F : GroupFamilyAlgorithms D G) (q : D → ℕ) [∀ d, NeZero (q d)]
    (g : (d : D) → G d) (n : ℕ) {S : Type} [Fintype S] [Nonempty S]
    (A : (d : D) → G d → G d → G d → S → Bool) : PMF Bool :=
  (setup F n).bind fun d => ElGamal.ddhReal (q d) (g d) (A d)

/-- The random DDH experiment averaged over setup. -/
noncomputable def ddhRand {D : Type} {G : D → Type} [∀ d, CommGroup (G d)]
    (F : GroupFamilyAlgorithms D G) (q : D → ℕ) [∀ d, NeZero (q d)]
    (g : (d : D) → G d) (n : ℕ) {S : Type} [Fintype S] [Nonempty S]
    (A : (d : D) → G d → G d → G d → S → Bool) : PMF Bool :=
  (setup F n).bind fun d => ElGamal.ddhRand (q d) (g d) (A d)

/-- Three predicates `cyclic`, `primeOrder` and `decodable` on candidate algorithms
`GroupFamilyAlgorithms D G`. The structure relates them in no way; `cyclicGroupFamily` specifies
them, with `primeOrder` and `decodable` refining `cyclic`. -/
structure GroupFamilyPredicates (D : Type) (G : D → Type) where
  cyclic : GroupFamilyAlgorithms D G → Prop
  primeOrder : GroupFamilyAlgorithms D G → Prop
  decodable : GroupFamilyAlgorithms D G → Prop

/-- **Cyclic and prime-order group families.** The wanted predicates classify uniform
polynomial-time setup and group algorithms. Every sampled description specifies a finite
cyclic group of order `q d`, generated by `g d`, with an injective bitstring encoding.
Polynomial-time algorithms obtain the public generator encoding and the order from `d`;
the order uses the canonical binary natural-number encoding. Prime-order and decodable are
separate refinements; recognition decides membership in the encoding image, without
requiring efficient recovery of an exponent.

The security parameter is supplied in unary. The model fixes `inputEncoding` before
quantifying over candidate algorithms: encoder efficiency is relative to this given
representation of description-element pairs. The representation's decoding map is not
assumed efficient. For every description that setup can produce at parameter `n`, one
polynomial in `n` bounds the sum of the input and public encoding lengths of every element.
Finite nonempty groups and nonzero orders permit uniform exponents
in `ZMod (q d)`. `dlogGame`, `cdhGame`, `ddhReal`, and `ddhRand` bind the existing
fixed-description games over `setup F n`; those games use `Cslib.Crypto.PublicKey.gpow`.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023; J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition,
CRC Press, 2020. -/
@[nolint unusedArguments]
def cyclicGroupFamily (D : Type) [BitstringEncoding D] (G : D → Type)
    (inputEncoding : BitstringEncoding (Sigma G))
    [∀ d, CommGroup (G d)] [∀ d, Fintype (G d)]
    (q : D → ℕ) [∀ d, NeZero (q d)] (g : (d : D) → G d) :
    { P : GroupFamilyPredicates D G //
      (∀ F, P.cyclic F ↔
        IsPolyTime F.sample ∧ IsPolyTime F.generator ∧ IsPolyTime F.order ∧
        IsPolyTime F.multiply ∧ IsPolyTime F.invert ∧ IsPolyTime F.equal ∧
        IsPolyTimeWithEncoding inputEncoding.toEncoding
          (BitstringEncoding.toEncoding (α := List Bool))
          (fun x : Sigma G => F.encode x.1 x.2) ∧
        (∃ size : Polynomial ℕ, ∀ n d, d ∈ (setup F n).support → ∀ x : G d,
          (inputEncoding.encode ⟨d, x⟩).length + (F.encode d x).length ≤ size.eval n) ∧
        ∀ n d, d ∈ (setup F n).support →
          F.generator d = F.encode d (g d) ∧
          F.order d = q d ∧
          Fintype.card (G d) = q d ∧
          (∀ x : G d, x ∈ Subgroup.zpowers (g d)) ∧
          Function.Injective (F.encode d) ∧
          (∀ x y : G d,
            F.multiply (d, F.encode d x, F.encode d y) = F.encode d (x * y)) ∧
          (∀ x : G d, F.invert (d, F.encode d x) = F.encode d x⁻¹) ∧
          (∀ x y : G d, F.equal (d, F.encode d x, F.encode d y) = true ↔ x = y)) ∧
      (∀ F, P.primeOrder F ↔ P.cyclic F ∧ HasPrimeOrder F q) ∧
      (∀ F, P.decodable F ↔ P.cyclic F ∧ HasDecodableEncoding F) } :=
  let cyclic : GroupFamilyAlgorithms D G → Prop := fun F =>
    IsPolyTime F.sample ∧ IsPolyTime F.generator ∧ IsPolyTime F.order ∧
    IsPolyTime F.multiply ∧ IsPolyTime F.invert ∧ IsPolyTime F.equal ∧
    IsPolyTimeWithEncoding inputEncoding.toEncoding
      (BitstringEncoding.toEncoding (α := List Bool))
      (fun x : Sigma G => F.encode x.1 x.2) ∧
    (∃ size : Polynomial ℕ, ∀ n d, d ∈ (setup F n).support → ∀ x : G d,
      (inputEncoding.encode ⟨d, x⟩).length + (F.encode d x).length ≤ size.eval n) ∧
    ∀ n d, d ∈ (setup F n).support →
      F.generator d = F.encode d (g d) ∧
      F.order d = q d ∧
      Fintype.card (G d) = q d ∧
      (∀ x : G d, x ∈ Subgroup.zpowers (g d)) ∧
      Function.Injective (F.encode d) ∧
      (∀ x y : G d,
        F.multiply (d, F.encode d x, F.encode d y) = F.encode d (x * y)) ∧
      (∀ x : G d, F.invert (d, F.encode d x) = F.encode d x⁻¹) ∧
      (∀ x y : G d, F.equal (d, F.encode d x, F.encode d y) = true ↔ x = y)
  ⟨⟨cyclic, fun F => cyclic F ∧ HasPrimeOrder F q, fun F => cyclic F ∧ HasDecodableEncoding F⟩,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end Cslib.Crypto.PublicKey.Families

end
