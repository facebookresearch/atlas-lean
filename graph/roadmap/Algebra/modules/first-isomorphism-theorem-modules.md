# First isomorphism theorem for modules

Let $R$ be a ring with identity and $f \colon M \to N$ a linear map of $R$-modules. Then the map $M/\ker f \to f(M)$, $m + \ker f \mapsto f(m)$, is well defined and is an isomorphism of $R$-modules from the quotient module onto the image of $f$. In particular a surjective linear map $f$ gives $M/\ker f \cong N$ ([LinearMap.quotKerEquivOfSurjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Isomorphisms.lean#L46 "LinearMap.quotKerEquivOfSurjective")). Applied to $\mathbb{Z}$-modules, that is, abelian groups, the same declaration gives the first isomorphism theorem for abelian groups.

## Sources

- Keith Conrad, *Introductory notes on modules*, expository notes, https://kconrad.math.uconn.edu/blurbs/linmultialg/moduleintro.pdf, Definitions 2.15 and 2.19 and the statement following Definition 2.19, for modules over a commutative ring (its Definition 1.2); the case of an arbitrary ring with identity is settled by the credited declaration.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the linear isomorphism from the quotient by the kernel onto the range of a linear map: [LinearMap.quotKerEquivRange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Isomorphisms.lean#L38 "LinearMap.quotKerEquivRange").
