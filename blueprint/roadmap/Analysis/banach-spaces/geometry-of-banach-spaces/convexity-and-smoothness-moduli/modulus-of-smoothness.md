# The modulus of smoothness

For t≥0 set $rho_E(t)=\sup(\{0\} union \{(||x+ty||+||x−ty||)/2−1:||x||=||y||=1\})$, using real scalar t even when E is complex. The inserted0 handles the zero space. The set is bounded and0≤rho_E(t)≤t.

## Construction

The norm triangle inequality gives the upper bound t; convexity gives each unit-pair deficit nonnegative. Taking the supremum of the inserted-zero set gives a finite real value.

## Depends on

- [Normed vector space](../../normed-spaces/normed-space.md)

## Sources

- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Basic.lean), triangle inequality and scalar norm identity.
