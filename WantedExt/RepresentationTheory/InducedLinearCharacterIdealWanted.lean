/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Coinduced
public import MathlibExt.RepresentationTheory.LinearCharacterIdeal
public import WantedExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
public import Batteries.Util.ProofWanted

/-!
# Inducing a one-dimensional character as a left ideal of the group algebra

The induced representation `Ind_K^G ℂ_χ`, in the function model `Representation.coind`, is
isomorphic to the left ideal `ℂ[G] e_χ` of the group algebra with `G` acting by left
multiplication. The line `ℂ_χ` is
`MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted.characterRep χ`.
-/

@[expose] public section

namespace MathlibExt.RepresentationTheory.InducedLinearCharacterIdealWanted

open MathlibExt.RepresentationTheory.LinearCharacterIdeal
open MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

/-- **Inducing a one-dimensional character as a left ideal of the group algebra.** Let $K$ be a
subgroup of a finite group $G$, let $\chi \colon K \to \mathbb{C}^{\times}$ be a homomorphism, and
let $\mathbb{C}_\chi$ be the line on which $s \in K$ acts by multiplication by $\chi(s)$. Let
$e_\chi = \frac{1}{|K|} \sum_{s \in K} \chi(s)^{-1} s \in \mathbb{C}[G]$. Then the induced
representation $\operatorname{Ind}_K^G \mathbb{C}_\chi$, the space of functions
$f \colon G \to \mathbb{C}_\chi$ with $f(sx) = \chi(s) f(x)$ for $s \in K$ and $x \in G$ on which
$g \in G$ acts by $(g f)(x) = f(xg)$, is isomorphic as a representation of $G$ to the left ideal
$\mathbb{C}[G] e_\chi$, with $G$ acting by left multiplication.

Source: [P. Etingof et al., Introduction to representation theory][etingof2011introduction],
§5.8, Exercise 5.8.5, p. 108, with the induced representation of Definition 5.8.1, p. 108. The
source poses it as an exercise and does not prove it. -/
theorem_wanted nonempty_equiv_leftIdealRep {G : Type} [Group G] [Finite G] (K : Subgroup G)
    [Fintype K] (χ : K →* ℂˣ) :
    Nonempty ((Representation.coind K.subtype (characterRep χ).ρ).Equiv
      (leftIdealRep (linearCharIdempotent K χ)))

end MathlibExt.RepresentationTheory.InducedLinearCharacterIdealWanted
