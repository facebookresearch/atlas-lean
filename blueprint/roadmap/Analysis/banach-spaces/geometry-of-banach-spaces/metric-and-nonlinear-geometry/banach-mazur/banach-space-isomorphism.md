# Banach-space isomorphisms

A Banach-space isomorphism T:E→F is a bijective K-linear bounded operator whose inverse is bounded. Its distortion is $||T|| ||T^{-1}||$. An isometry additionally satisfies ||Tx||=||x|| for every x.

## Construction

Use the bounded linear equivalence. The lower bound follows from $T^{-1}T=identity$ and ||identity_E||=1 for a nonzero normed space.

## Depends on

- [Real and complex Banach-space conventions](../../../normed-spaces/real-or-complex-banach-space.md)

## Sources

- G. Pisier, Grothendieck’s theorem, past and present, Bulletin of the AMS49 (2012),237–323 — [source edition](https://doi.org/10.1090/S0273-0979-2011-01348-9), §2, definition preceding Corollary2.7.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Basic.lean), ContinuousLinearMap.norm_id, composition norm bound.
