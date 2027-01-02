# Inverse multiplier outside the closed polynomial image

Let $n\ge 1$ be an integer and let $\mu_j$ be a $\sigma$-finite positive Borel measure on $\mathbb R$ for each $1\le j\le n$. On the complex Hilbert space $L^2(\mathbb R,\mu_j)$ let $A_j$ be multiplication by the coordinate $t$, with domain consisting of those $f$ for which $t\mapsto tf(t)$ is square-integrable. Set $\mu=\mu_1\otimes\cdots\otimes\mu_n$, the product measure. For a real polynomial $P:\mathbb R^n\to\mathbb R$, let $M_P$ be multiplication by $P$ on the complex space $L^2(\mathbb R^n,\mu)$, with domain $D(M_P)=\{f\in L^2(\mathbb R^n,\mu):Pf\in L^2(\mathbb R^n,\mu)\}$.

If $z\in\mathbb R$ is outside the closure in $\mathbb R$ of $P(\sigma(A_1)\times\cdots\times\sigma(A_n))$, then $M_P-zI$ is bijective from $D(M_P)$ onto $L^2(\mathbb R^n,\mu)$, where $I$ is the identity. Its inverse is bounded and acts by multiplication by $1/(P(x)-z)$ at points $x\in\mathbb R^n$ with $P(x)\ne z$, with the multiplier set to zero where $P(x)=z$.

The separation from the closed image gives a uniform positive lower bound on $|P(x)-z|$ on the product of the factor spectra. This product has full $\mu$-measure: each factor spectrum has full $\mu_j$-measure, and the complement of their product is the finite union of the cylinders $\{x\in\mathbb R^n:x_j\notin\sigma(A_j)\}$. Each cylinder is null by the product-measure rectangle rule, applied on a countable cover by rectangles whose sides have finite measure.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Spectrum of a coordinate multiplier](spectrum-of-a-coordinate-multiplier.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §2.4, (2.69)–(2.71), p. 83, and multiplier test (2.75)–(2.77), p. 84; §4.6, Theorem 4.17, second paragraph of proof, p. 143.
