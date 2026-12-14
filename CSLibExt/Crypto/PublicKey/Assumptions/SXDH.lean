/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.AdmissiblePairing
public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Framework.BilinearGroup

/-!
# The symmetric external Diffie–Hellman assumption

The SXDH assumption of Jain, Lin and Sahai: over an asymmetric bilinear group of prime order,
the decisional Diffie–Hellman problem is hard in both source groups. `IsSXDH` states it for a
family of bilinear groups indexed by the security parameter: the orders are prime, the pairings
are computable by one polynomial-time algorithm, and every probabilistic polynomial-time family
of distinguishers has negligible DDH advantage in `G₁` and in `G₂`.

A distinguisher family is **probabilistic polynomial-time** (`IsPPT₁`, `IsPPT₂`) when one
polynomial-time algorithm computes it: at security parameter `n` the family's distinguisher is
the algorithm run on the unary parameter together with the encoded generator and input triple,
and on polynomially many fair coins. This is the shape of the same paper's LPN assumption in
`WantedExt.ComputerScience.SparseErrorLPNWanted`, which also passes an `IsPolyTime` algorithm a
bit-encoded input and a polynomial number of coins.

The DDH games and their advantages are those of `CSLibExt.Crypto.Framework.BilinearGroup`
(`BilinearGroupData.ddh1Advantage`, `BilinearGroupData.ddh2Advantage`), and the asymptotic shape
is `Cslib.Crypto.Framework.AsymptoticallySecure`, "every admissible adversary family has
negligible advantage". `DDH₁Hard` and `DDH₂Hard` keep the class of admissible families as a
parameter, so that a statement can be made against another class; `IsSXDH` fixes it to the
polynomial-time one.

Efficiency of the pairing is the field `efficient`, `Cslib.Complexity.UniformlyPolyTime₂` of the
pairings on the given encodings. With `prime` it gives the `IsAdmissiblePairing` of
`CSLibExt.Crypto.Framework.AdmissiblePairing` (`IsSXDH.isAdmissiblePairing`), the admissible
bilinear pairing the source's setting asks for.

The source asks for an *asymmetric* bilinear group, one with no efficiently computable
homomorphism between `G₁` and `G₂`. `IsSXDH` does not assume that: it is a consequence, since an
efficiently computable homomorphism `ψ` with `ψ g₁ ≠ 1` makes the polynomial-time test
`e(x, ψ y) = e(z, ψ g₁)` a DDH distinguisher of advantage `1 - 1/q`. The structure below is the
hardness statement, not a claim that any particular family satisfies it.

Source: A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions*, STOC 2021, IACR ePrint 2020/1003, arXiv:2008.09317v1, §1.1, "The SXDH Assumption".
-/

@[expose] public section

namespace Cslib.Crypto.SXDH

open Cslib.Crypto.Framework MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory

variable {B : ℕ → BilinearGroupData}

/-- A DDH distinguisher in the first source group at security parameter `n`: it reads a triple
of `G₁` elements and answers with a randomized bit.

Source: introduced here, for the games of `CSLibExt.Crypto.Framework.BilinearGroup` that the
statement below uses. -/
abbrev Distinguisher₁ (B : ℕ → BilinearGroupData) (n : ℕ) : Type _ :=
  (B n).G1 → (B n).G1 → (B n).G1 → PMF Bool

/-- A DDH distinguisher in the second source group at security parameter `n`.

Source: introduced here, for the games of `CSLibExt.Crypto.Framework.BilinearGroup` that the
statement below uses. -/
abbrev Distinguisher₂ (B : ℕ → BilinearGroupData) (n : ℕ) : Type _ :=
  (B n).G2 → (B n).G2 → (B n).G2 → PMF Bool

/-- A family of `G₁` distinguishers is **probabilistic polynomial-time** when one
polynomial-time algorithm `run` computes it: at security parameter `n` it answers
`run ((1ⁿ, encoded generator and triple), coins)` on `coins.eval n` independent fair coins.

Source: introduced here, for the computational indistinguishability the SXDH assumption of
A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
STOC 2021, arXiv:2008.09317v1, §1.1, asks for; the shape is that of the same paper's LPN
assumption. -/
def IsPPT₁ (B : ℕ → BilinearGroupData) [∀ n, BitstringEncoding (B n).G1]
    (D : (n : ℕ) → Distinguisher₁ B n) : Prop :=
  ∃ (run : List Bool × List Bool → Bool) (coins : Polynomial ℕ), IsPolyTime run ∧
    ∀ n x y z, D n x y z =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (coins.eval n) → Bool)).map fun r =>
        run (List.replicate n true ++ false :: bitEncode ((B n).g1, x, y, z), List.ofFn r)

/-- A family of `G₂` distinguishers is **probabilistic polynomial-time** when one
polynomial-time algorithm computes it, as `IsPPT₁` says for `G₁`.

Source: introduced here, for the computational indistinguishability the SXDH assumption of
A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
STOC 2021, arXiv:2008.09317v1, §1.1, asks for; the shape is that of the same paper's LPN
assumption. -/
def IsPPT₂ (B : ℕ → BilinearGroupData) [∀ n, BitstringEncoding (B n).G2]
    (D : (n : ℕ) → Distinguisher₂ B n) : Prop :=
  ∃ (run : List Bool × List Bool → Bool) (coins : Polynomial ℕ), IsPolyTime run ∧
    ∀ n x y z, D n x y z =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (coins.eval n) → Bool)).map fun r =>
        run (List.replicate n true ++ false :: bitEncode ((B n).g2, x, y, z), List.ofFn r)

/-- **DDH hardness in the first source group** of the family `B` against the class
`Admissible` of distinguisher families: every admissible family has negligible
`BilinearGroupData.ddh1Advantage`, the distinguishing advantage between `(gˣ, gʸ, gˣʸ)` and
`(gˣ, gʸ, gᶻ)` for uniform exponents.

Source: the first of the two decisional Diffie–Hellman halves, `b = 1`, of the SXDH assumption
of A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions*, STOC 2021, arXiv:2008.09317v1, §1.1, "The SXDH Assumption"; the class of
admissible families is a parameter here, which that source fixes to the polynomial-time one. -/
def DDH₁Hard (B : ℕ → BilinearGroupData)
    (Admissible : ((n : ℕ) → Distinguisher₁ B n) → Prop) : Prop :=
  AsymptoticallySecure (fun n D => (B n).ddh1Advantage D) Admissible

/-- **DDH hardness in the second source group** of the family `B` against the class
`Admissible` of distinguisher families.

Source: the second of the two decisional Diffie–Hellman halves, `b = 2`, of the SXDH assumption
of A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions*, STOC 2021, arXiv:2008.09317v1, §1.1, "The SXDH Assumption"; the class of
admissible families is a parameter here, which that source fixes to the polynomial-time one. -/
def DDH₂Hard (B : ℕ → BilinearGroupData)
    (Admissible : ((n : ℕ) → Distinguisher₂ B n) → Prop) : Prop :=
  AsymptoticallySecure (fun n D => (B n).ddh2Advantage D) Admissible

/-- **The symmetric external Diffie–Hellman (SXDH) assumption** for a family `B` of bilinear
groups indexed by the security parameter: the group orders are prime, one polynomial-time
algorithm computes every pairing, and the decisional Diffie–Hellman problem is hard in both
source groups against probabilistic polynomial-time distinguishers.

Hardness in a source group is negligible distinguishing advantage, for every polynomial-time
family (`IsPPT₁`, `IsPPT₂`), between the tuple `(g, gˣ, gʸ, gˣʸ)` and the tuple
`(g, gˣ, gʸ, gᶻ)` at uniform `x`, `y`, `z` in `ZMod q`, with the group's fixed generator `g`;
the games read the last three components, the generator being fixed by the interface rather than
sampled. Both the efficiency of the pairing and the polynomial-time class are relative to the
given bitstring encodings of `G₁`, `G₂` and `G_T`: on other encodings they say something
else.

Source: A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions*, STOC 2021, IACR ePrint 2020/1003, arXiv:2008.09317v1, §1.1, "The SXDH
Assumption". -/
structure IsSXDH (B : ℕ → BilinearGroupData)
    [∀ n, BitstringEncoding (B n).G1] [∀ n, BitstringEncoding (B n).G2]
    [∀ n, BitstringEncoding (B n).GT] : Prop where
  /-- The bilinear group at each security parameter has prime order. -/
  prime : ∀ n, ((B n).q).Prime
  /-- One polynomial-time algorithm computes the pairing at every security parameter. -/
  efficient : Cslib.Complexity.UniformlyPolyTime₂ (fun n => (B n).e)
  /-- DDH is hard in the first source group against polynomial-time distinguishers. -/
  ddh₁ : DDH₁Hard B (IsPPT₁ B)
  /-- DDH is hard in the second source group against polynomial-time distinguishers. -/
  ddh₂ : DDH₂Hard B (IsPPT₂ B)

/-- **The pairings of an SXDH family are admissible**: prime order and one polynomial-time
evaluator give the `IsAdmissiblePairing` of `CSLibExt.Crypto.Framework.AdmissiblePairing`, the
admissible bilinear pairing the source's setting asks for.

Source: derived here, from `BilinearGroupData.isAdmissiblePairing`. -/
theorem IsSXDH.isAdmissiblePairing
    [∀ n, BitstringEncoding (B n).G1] [∀ n, BitstringEncoding (B n).G2]
    [∀ n, BitstringEncoding (B n).GT] (h : IsSXDH B) :
    Cslib.Crypto.Framework.IsAdmissiblePairing (fun n => (B n).q)
      (fun n => (B n).pairingHom) :=
  BilinearGroupData.isAdmissiblePairing B h.prime h.efficient

/-- A family whose advantage is not negligible refutes DDH hardness in `G₁` for every class
that admits it.

Source: derived here. -/
theorem DDH₁Hard.not_of_not_negligible {Adm₁ : ((n : ℕ) → Distinguisher₁ B n) → Prop}
    {D : (n : ℕ) → Distinguisher₁ B n} (hD : Adm₁ D)
    (hneg : ¬ NegligibleAdv fun n => (B n).ddh1Advantage (D n)) : ¬ DDH₁Hard B Adm₁ :=
  fun h => hneg (h D hD)

/-- A family whose advantage is not negligible refutes DDH hardness in `G₂` for every class
that admits it.

Source: derived here. -/
theorem DDH₂Hard.not_of_not_negligible {Adm₂ : ((n : ℕ) → Distinguisher₂ B n) → Prop}
    {D : (n : ℕ) → Distinguisher₂ B n} (hD : Adm₂ D)
    (hneg : ¬ NegligibleAdv fun n => (B n).ddh2Advantage (D n)) : ¬ DDH₂Hard B Adm₂ :=
  fun h => hneg (h D hD)

/-- DDH hardness in `G₁` (`DDH₁Hard`) against a class of distinguisher families carries to
every smaller class.

Source: derived here. -/
theorem DDH₁Hard.mono {Adm Adm' : ((n : ℕ) → Distinguisher₁ B n) → Prop} (h : DDH₁Hard B Adm)
    (hsub : ∀ D, Adm' D → Adm D) : DDH₁Hard B Adm' :=
  fun D hD => h D (hsub D hD)

/-- DDH hardness in `G₂` (`DDH₂Hard`) against a class of distinguisher families carries to
every smaller class.

Source: derived here. -/
theorem DDH₂Hard.mono {Adm Adm' : ((n : ℕ) → Distinguisher₂ B n) → Prop} (h : DDH₂Hard B Adm)
    (hsub : ∀ D, Adm' D → Adm D) : DDH₂Hard B Adm' :=
  fun D hD => h D (hsub D hD)

/-- If the family `B` satisfies the SXDH assumption (`IsSXDH`), every probabilistic
polynomial-time family of `G₁` distinguishers (`IsPPT₁`) has negligible DDH advantage
(`BilinearGroupData.ddh1Advantage`); the eliminator of `ddh₁`.

Source: derived here. -/
theorem IsSXDH.negligibleAdv_ddh1
    [∀ n, BitstringEncoding (B n).G1] [∀ n, BitstringEncoding (B n).G2]
    [∀ n, BitstringEncoding (B n).GT] (h : IsSXDH B)
    {D : (n : ℕ) → Distinguisher₁ B n} (hD : IsPPT₁ B D) :
    NegligibleAdv fun n => (B n).ddh1Advantage (D n) :=
  h.ddh₁ D hD

/-- If the family `B` satisfies the SXDH assumption (`IsSXDH`), every probabilistic
polynomial-time family of `G₂` distinguishers (`IsPPT₂`) has negligible DDH advantage
(`BilinearGroupData.ddh2Advantage`); the eliminator of `ddh₂`.

Source: derived here. -/
theorem IsSXDH.negligibleAdv_ddh2
    [∀ n, BitstringEncoding (B n).G1] [∀ n, BitstringEncoding (B n).G2]
    [∀ n, BitstringEncoding (B n).GT] (h : IsSXDH B)
    {D : (n : ℕ) → Distinguisher₂ B n} (hD : IsPPT₂ B D) :
    NegligibleAdv fun n => (B n).ddh2Advantage (D n) :=
  h.ddh₂ D hD

end Cslib.Crypto.SXDH
