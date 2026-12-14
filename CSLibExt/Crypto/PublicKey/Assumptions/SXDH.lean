/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Framework.BilinearGroup

/-!
# The symmetric external Diffie–Hellman assumption

The SXDH assumption of Jain, Lin and Sahai: over an asymmetric bilinear group of prime order,
the decisional Diffie–Hellman problem is hard in both source groups. `IsSXDH` states it for a
family of bilinear groups indexed by the security parameter: the orders are prime, and every
admissible family of distinguishers has negligible DDH advantage in `G₁` and in `G₂`.

The DDH games and their advantages are those of `CSLibExt.Crypto.Framework.BilinearGroup`
(`BilinearGroupData.ddh1Advantage`, `BilinearGroupData.ddh2Advantage`), and the asymptotic shape
is `Cslib.Crypto.Framework.AsymptoticallySecure`, "every admissible adversary family has
negligible advantage".

## The two classes of admissible distinguishers are parameters

`BilinearGroupData` carries exponent isomorphisms, whose `symm` fields decode group elements to
exponents, so an unrestricted distinguisher decides the DDH relation in every instance and the
assumption holds for no family: the admissible classes must exclude such distinguishers, as the
bilinear-group module already records for its other games. This file therefore takes the two
classes as parameters, as `AsymptoticallySecure` does, rather than fixing one. For the same
reason `IsSXDH` says nothing when no family is admissible (`isSXDH_of_forall_not_admissible`);
a class that admits an efficient distinguisher of a given instance refutes it there
(`DDH₁Hard.not_of_not_negligible`).

The source asks for an asymmetric bilinear group, one with no efficiently computable
homomorphism between `G₁` and `G₂`. The interface expresses no such condition: its exponent
isomorphisms compose to one. That condition, like efficiency itself, lives in the admissible
classes, so a family satisfying `IsSXDH` for classes that model efficient computation is the
source's setting; the structure below is the hardness statement, not a claim that any particular
family satisfies it.

Source: A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions*, STOC 2021, IACR ePrint 2020/1003, arXiv:2008.09317, the SXDH assumption of its
preliminaries.
-/

@[expose] public section

namespace Cslib.Crypto.SXDH

open Cslib.Crypto.Framework

variable {B : ℕ → BilinearGroupData}

/-- A DDH distinguisher in the first source group at security parameter `n`: it reads a triple
of `G₁` elements and answers with a randomized bit. -/
abbrev Distinguisher₁ (B : ℕ → BilinearGroupData) (n : ℕ) : Type _ :=
  (B n).G1 → (B n).G1 → (B n).G1 → PMF Bool

/-- A DDH distinguisher in the second source group at security parameter `n`. -/
abbrev Distinguisher₂ (B : ℕ → BilinearGroupData) (n : ℕ) : Type _ :=
  (B n).G2 → (B n).G2 → (B n).G2 → PMF Bool

/-- **DDH hardness in the first source group** of the family `B` against the class
`Admissible` of distinguisher families: every admissible family has negligible
`BilinearGroupData.ddh1Advantage`, the distinguishing advantage between `(gˣ, gʸ, gˣʸ)` and
`(gˣ, gʸ, gᶻ)` for uniform exponents. -/
def DDH₁Hard (B : ℕ → BilinearGroupData)
    (Admissible : ((n : ℕ) → Distinguisher₁ B n) → Prop) : Prop :=
  AsymptoticallySecure (fun n D => (B n).ddh1Advantage D) Admissible

/-- **DDH hardness in the second source group** of the family `B` against the class
`Admissible` of distinguisher families. -/
def DDH₂Hard (B : ℕ → BilinearGroupData)
    (Admissible : ((n : ℕ) → Distinguisher₂ B n) → Prop) : Prop :=
  AsymptoticallySecure (fun n D => (B n).ddh2Advantage D) Admissible

/-- **The symmetric external Diffie–Hellman (SXDH) assumption** for a family `B` of bilinear
groups indexed by the security parameter, against the classes `Adm₁` and `Adm₂` of admissible
distinguisher families: the group orders are prime, and the decisional Diffie–Hellman problem is
hard in both source groups.

Hardness in a source group is negligible distinguishing advantage, for every admissible family,
between the tuple `(g, gˣ, gʸ, gˣʸ)` and the tuple `(g, gˣ, gʸ, gᶻ)` at uniform `x`, `y`, `z` in
`ZMod q`, with the group's fixed generator `g`; the games read the last three components, the
generator being fixed by the interface rather than sampled.

Source: A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions*, STOC 2021, IACR ePrint 2020/1003, arXiv:2008.09317, the SXDH assumption of its
preliminaries. -/
structure IsSXDH (B : ℕ → BilinearGroupData)
    (Adm₁ : ((n : ℕ) → Distinguisher₁ B n) → Prop)
    (Adm₂ : ((n : ℕ) → Distinguisher₂ B n) → Prop) : Prop where
  /-- The bilinear group at each security parameter has prime order. -/
  prime : ∀ n, ((B n).q).Prime
  /-- DDH is hard in the first source group. -/
  ddh₁ : DDH₁Hard B Adm₁
  /-- DDH is hard in the second source group. -/
  ddh₂ : DDH₂Hard B Adm₂

/-- A family whose advantage is not negligible refutes DDH hardness in `G₁` for every class
that admits it. -/
theorem DDH₁Hard.not_of_not_negligible {Adm₁ : ((n : ℕ) → Distinguisher₁ B n) → Prop}
    {D : (n : ℕ) → Distinguisher₁ B n} (hD : Adm₁ D)
    (hneg : ¬ NegligibleAdv fun n => (B n).ddh1Advantage (D n)) : ¬ DDH₁Hard B Adm₁ :=
  fun h => hneg (h D hD)

/-- A family whose advantage is not negligible refutes DDH hardness in `G₂` for every class
that admits it. -/
theorem DDH₂Hard.not_of_not_negligible {Adm₂ : ((n : ℕ) → Distinguisher₂ B n) → Prop}
    {D : (n : ℕ) → Distinguisher₂ B n} (hD : Adm₂ D)
    (hneg : ¬ NegligibleAdv fun n => (B n).ddh2Advantage (D n)) : ¬ DDH₂Hard B Adm₂ :=
  fun h => hneg (h D hD)

/-- Hardness against a class carries to every smaller class. -/
theorem DDH₁Hard.mono {Adm Adm' : ((n : ℕ) → Distinguisher₁ B n) → Prop} (h : DDH₁Hard B Adm)
    (hsub : ∀ D, Adm' D → Adm D) : DDH₁Hard B Adm' :=
  fun D hD => h D (hsub D hD)

/-- Hardness against a class carries to every smaller class. -/
theorem DDH₂Hard.mono {Adm Adm' : ((n : ℕ) → Distinguisher₂ B n) → Prop} (h : DDH₂Hard B Adm)
    (hsub : ∀ D, Adm' D → Adm D) : DDH₂Hard B Adm' :=
  fun D hD => h D (hsub D hD)

/-- The assumption against two classes carries to every pair of smaller classes. -/
theorem IsSXDH.mono {Adm₁ Adm₁' : ((n : ℕ) → Distinguisher₁ B n) → Prop}
    {Adm₂ Adm₂' : ((n : ℕ) → Distinguisher₂ B n) → Prop} (h : IsSXDH B Adm₁ Adm₂)
    (h₁ : ∀ D, Adm₁' D → Adm₁ D) (h₂ : ∀ D, Adm₂' D → Adm₂ D) : IsSXDH B Adm₁' Adm₂' where
  prime := h.prime
  ddh₁ := h.ddh₁.mono h₁
  ddh₂ := h.ddh₂.mono h₂

/-- Every admissible family has negligible advantage in `G₁`; the eliminator of `ddh₁`. -/
theorem IsSXDH.negligibleAdv_ddh1 {Adm₁ : ((n : ℕ) → Distinguisher₁ B n) → Prop}
    {Adm₂ : ((n : ℕ) → Distinguisher₂ B n) → Prop} (h : IsSXDH B Adm₁ Adm₂)
    {D : (n : ℕ) → Distinguisher₁ B n} (hD : Adm₁ D) :
    NegligibleAdv fun n => (B n).ddh1Advantage (D n) :=
  h.ddh₁ D hD

/-- Every admissible family has negligible advantage in `G₂`; the eliminator of `ddh₂`. -/
theorem IsSXDH.negligibleAdv_ddh2 {Adm₁ : ((n : ℕ) → Distinguisher₁ B n) → Prop}
    {Adm₂ : ((n : ℕ) → Distinguisher₂ B n) → Prop} (h : IsSXDH B Adm₁ Adm₂)
    {D : (n : ℕ) → Distinguisher₂ B n} (hD : Adm₂ D) :
    NegligibleAdv fun n => (B n).ddh2Advantage (D n) :=
  h.ddh₂ D hD

/-- **The assumption is vacuous when no family is admissible.** With classes that no family
satisfies, a prime-order family satisfies `IsSXDH`: a class meant to model efficient computation
must admit distinguishers. -/
theorem isSXDH_of_forall_not_admissible {Adm₁ : ((n : ℕ) → Distinguisher₁ B n) → Prop}
    {Adm₂ : ((n : ℕ) → Distinguisher₂ B n) → Prop} (hprime : ∀ n, ((B n).q).Prime)
    (h₁ : ∀ D, ¬ Adm₁ D) (h₂ : ∀ D, ¬ Adm₂ D) : IsSXDH B Adm₁ Adm₂ where
  prime := hprime
  ddh₁ := fun D hD => absurd hD (h₁ D)
  ddh₂ := fun D hD => absurd hD (h₂ D)

end Cslib.Crypto.SXDH
