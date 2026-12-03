/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Frobenius reciprocity for characters

For a finite group $G$, a subgroup $H$, a finite-dimensional complex representation $V$ of $G$
and a finite-dimensional complex representation $W$ of $H$, the character inner products satisfy
$(\\chi_{\\mathrm{Ind}_H^G W}, \\chi_V)_G = (\\chi_W, \\chi_{\\mathrm{Res}_H^G V})_H$, and both
sides equal $\\dim \\mathrm{Hom}_G(V, \\mathrm{Ind}_H^G W) =
\\dim \\mathrm{Hom}_H(\\mathrm{Res}_H^G V, W)$.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.ClassFunction
public import MathlibExt.RepresentationTheory.CharacterInvEqConj
public import MathlibExt.RepresentationTheory.CharacterInnerProduct
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Character

@[expose] public section

namespace MathlibExt.GroupTheory.FrobeniusReciprocityCharactersWanted

/-- **Frobenius reciprocity for characters.** Let $G$ be a finite group, $S$ a subgroup, $\\rho$
a finite-dimensional complex representation of $G$ on $V$ and $\\sigma$ a finite-dimensional
complex representation of $S$ on $W$. Then the inner product over $G$ of the character of the
induced representation $\\mathrm{Ind}_S^G \\sigma$ with the character of $\\rho$ equals the inner
product over $S$ of the character of $\\sigma$ with the character of the restricted
representation $\\mathrm{Res}_S^G \\rho$, where the character of the restriction is the
restriction of $\\chi_\\rho$ to $S$; both sides equal
$\\dim \\mathrm{Hom}_G(V, \\mathrm{Ind}_S^G W) =
\\dim \\mathrm{Hom}_S(\\mathrm{Res}_S^G V, W)$.

The induced representation is `Representation.coind` along `S.subtype`, which agrees with the
induced representation up to the canonical isomorphism `Rep.indToCoind`, since $S$ has finite
index in the finite group $G$. The inner products are `CharacterTheory.charInner`, whose
$\\lvert G\\rvert^{-1} \\sum_g \\chi(g) \\overline{\\psi(g)}$ normalisation matches the page;
on characters over $\\mathbb{C}$ this is the Hermitian product, related to the symmetric form of
the second source by `CharacterTheory.char_inv_eq_conj`. The character arguments are class
functions by `Representation.char_conj` (see `character_isClassFunction`). The hypotheses that
$S$ is a `Fintype` and that the coinduced representation is finite-dimensional hold for every
finite $G$: $S$ is finite as a subset of $G$, and induction preserves finite-dimensionality.

Sources: P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina,
Introduction to representation theory, version of January 10, 2011,
https://math.mit.edu/~etingof/replect.pdf, Theorem 3.8, p. 37, and Theorem 4.33, p. 56;
V. Serganova, Representation theory, lecture notes, week 4 (September 27, 2005),
https://math.berkeley.edu/~serganov/math252/notes4.pdf, Theorem 2.4, with the symmetric bilinear
form of week 2, https://math.berkeley.edu/~serganov/math252/notes2.pdf, p. 2.
-/
public theorem_wanted frobeniusReciprocity_characters
    {G : Type*} [Group G] [Fintype G] (S : Subgroup G) [Fintype S]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ S W)
    [FiniteDimensional ℂ (Representation.coindV S.subtype σ)] :
    CharacterTheory.charInner (Representation.coind S.subtype σ).character ρ.character
      = CharacterTheory.charInner σ.character
        (Representation.character (ρ.comp S.subtype))
    ∧ ((CharacterTheory.intertwiningRank ρ (Representation.coind S.subtype σ) : ℂ)
        = CharacterTheory.charInner (Representation.coind S.subtype σ).character ρ.character)
    ∧ ((CharacterTheory.intertwiningRank (ρ.comp S.subtype) σ : ℂ)
        = CharacterTheory.charInner σ.character
          (Representation.character (ρ.comp S.subtype)))
    ∧ CharacterTheory.intertwiningRank ρ (Representation.coind S.subtype σ)
        = CharacterTheory.intertwiningRank (ρ.comp S.subtype) σ

end MathlibExt.GroupTheory.FrobeniusReciprocityCharactersWanted
