# Semiprimary ring

Let $R$ be an associative ring with identity, not necessarily commutative, and let $J(R)$ be its Jacobson radical, the intersection of its maximal left ideals. This radical is a two-sided ideal. The ring $R$ is **semiprimary** when both of the following hold:

- The quotient ring $R/J(R)$ is semisimple: as a left module over itself, each of its submodules has a complement.
- The ideal $J(R)$ is nilpotent: there is a single positive integer $n$ for which $J(R)^n=0$.

The exponent is a bound on products of arbitrary members of the ideal, not an exponent chosen separately for each member. The definition does not require $J(R)=0$.

## Sources

- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s version of 23 February 2016, Proposition 6.3.2(2), p. 91, for two-sidedness of the radical of a unital ring. Part (3)(d) identifies its nilpotence and semisimple quotient in the finite-dimensional algebra case; the general definition here is the pinned one.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSemiprimaryRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Semiprimary.lean#L59 "IsSemiprimaryRing").
