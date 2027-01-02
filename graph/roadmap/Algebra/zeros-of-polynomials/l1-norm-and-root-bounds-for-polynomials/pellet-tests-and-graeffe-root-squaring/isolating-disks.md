# Two concentric disks isolating a root cluster

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. Fix $m\in\mathbb C$ and a real radius $r>0$. Write $\Delta=\{z\in\mathbb C:|z-m|<r\}$. For a real scale $c>0$ put $c\Delta=\{z\in\mathbb C:|z-m|<cr\}$.

Write $Z_F(U)$ for the multiset of roots of $F$ in $U$, with all repetitions. Let $S$ be a finite multiset of complex numbers and let $0<\rho_1\le1\le\rho_2$ be real. The disk $\Delta$ is **$(\rho_1,\rho_2)$-isolating for $S$** when both conditions hold:

$$
Z_F(\rho_1\Delta)=S,\qquad
Z_F(\rho_2\Delta\setminus\rho_1\Delta)=\varnothing.
$$

Here $\varnothing$ denotes the empty multiset. The region in the second condition uses $\rho_1r\le |z-m|<\rho_2r$; it is empty for equal radii. The size of $S$ counts repetitions, and $S$ may be empty.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [The root multiset in a region of the complex plane](roots-in-a-region.md)

## Proof depends on

None; this is a definition.

## Related results

- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md), for the count over all roots of a split polynomial.

## Sources

- Ruben Becker, Michael Sagraloff, Vikram Sharma and Chee Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://cs.nyu.edu/~exact/doc/nearopt-roots-JSC18.pdf), author copy listed by the [NYU Exact Geometric Computation group](https://cs.nyu.edu/~exact/papers/) for *Journal of Symbolic Computation* **86** (2018), 51–96. Author PDF: equation (1) and the root list, p. 4; §2, open disks, scaling and isolation, p. 11; Corollary 1, p. 13, for multiplicities.
- Ruben Becker, Michael Sagraloff, Vikram Sharma and Chee Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (8 November 2016), equation (1), p. 4; §2, p. 11; Corollary 1, p. 13.
- Ruben Becker, Michael Sagraloff, Vikram Sharma and Chee Yap, *A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*, typeset edition, *Journal of Symbolic Computation* **86** (2018), 51–96 (not read; unverified).
