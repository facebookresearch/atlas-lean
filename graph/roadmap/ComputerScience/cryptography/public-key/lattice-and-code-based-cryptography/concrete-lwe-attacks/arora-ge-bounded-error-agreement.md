# Degree-one agreement in the bounded-error model

For an odd prime $q$, Arora and Ge condition the errors to have centered representatives in $[-d,d]$, where $d\ge0$ is an integer and $2d+1<q$. Their equation (9) encodes this support as the roots of one polynomial over $\mathbb F_q$:

$$
P(T)=T\prod_{j=1}^{d}(T+j)(T-j).
$$

It has degree $2d+1$, with one factor for each allowed residue. In the paper's linearized system, the coordinates are indexed by monomials; the degree-one coordinates correspond to the individual indeterminates. The agreement at issue concerns these coordinates, not the entire vector of monomial coordinates.

The proof obligation is to reconcile the conventions for those coordinates with the sampling law and the degree-one agreement in Theorem 3.3. A precise statement must distinguish existence of the intended solution from agreement of all solutions on their degree-one coordinates. The source's probability argument uses the mass at zero, nonvanishing of a formal polynomial, the probability of a zero at a uniform field point, and a union bound over assignments. It is not a claim that the whole linear system has a unique solution.

## Depends on

- [The Arora–Ge rounded-error sample law](arora-ge-sample-law.md)

## Proof depends on

- [Zero mass of a rounded Gaussian modulo a prime](rounded-error-zero-mass.md)
- [Vanishing of a sum of homogeneous tensor contractions](homogeneous-tensor-vanishing.md)
- [Schwartz–Zippel bound by total degree](schwartz-zippel-total-degree.md)

## Sources

- S. Arora and R. Ge, “New Algorithms for Learning in Presence of Errors,” [*ICALP 2011*](https://doi.org/10.1007/978-3-642-22006-7_34); [author version](https://users.cs.duke.edu/~rongge/LPSN.pdf), §3, equations (9)–(11), Theorem 3.3 and the claim in its proof (pp. 8–9).
