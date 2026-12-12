# Degree-one agreement in the bounded-error model

The bounded-error part of Arora and Ge's argument compares the coordinates of a linear system with the fixed vector in the sampling law. For an odd prime $q$, the errors are conditioned to have centered representatives in $[-d,d]$, where $d\ge0$ is an integer and $2d+1<q$. Degree one refers to the coordinates corresponding to the individual indeterminates, not to all the monomials in the linearization.

The proof obligation is to reconcile the conventions for those coordinates with the sampling law and the degree-one agreement in Theorem 3.3. A precise statement must distinguish existence of the intended solution from agreement of all solutions on their degree-one coordinates. The source's probability argument uses the mass at zero, nonvanishing of a formal polynomial, the probability of a zero at a uniform field point, and a union bound over assignments. It is not a claim that the whole linear system has a unique solution.

## Depends on

- [The Arora–Ge rounded-error sample law](arora-ge-sample-law.md)

## Proof depends on

- [Zero mass of a rounded Gaussian modulo a prime](rounded-error-zero-mass.md)
- [Vanishing of a sum of homogeneous tensor contractions](homogeneous-tensor-vanishing.md)
- [Schwartz–Zippel bound by total degree](schwartz-zippel-total-degree.md)

## Sources

- S. Arora and R. Ge, “New Algorithms for Learning in Presence of Errors,” [*ICALP 2011*](https://doi.org/10.1007/978-3-642-22006-7_34); [author version](https://users.cs.duke.edu/~rongge/LPSN.pdf), §3, equations (9)–(11), Theorem 3.3 and the claim in its proof (pp. 8–9).
