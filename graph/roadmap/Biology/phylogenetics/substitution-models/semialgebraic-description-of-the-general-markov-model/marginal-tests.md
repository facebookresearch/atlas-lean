# Marginal Tests

For a real three-way tensor $P$ with $k$ states, write $A,B,C$ for the marginal matrices
on leaves $12,13,23$ respectively, in that order. Require all three determinants to be nonzero
and the leading principal minors of $\det(A) C^T \operatorname{adj}(A) B$ to be positive.
For each state $i$, write $X,Y,Z$ for the slices fixing respectively the first, second and
third index at $i$, with the other indices in their original order. Require nonnegative
principal minors of $\det(A) X^T \operatorname{adj}(A) B$,
$\det(A) C^T \operatorname{adj}(A) Y$ and $\det(C) B \operatorname{adj}(C) Z^T$;
in strict mode require positive leading principal minors instead.

## Sources

- [E. S. Allman, J. A. Rhodes and A. Taylor, *A semialgebraic description of the general Markov model on phylogenetic trees* (§3) (not read; unverified)](<https://arxiv.org/abs/1212.1200>).
