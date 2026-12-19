# The log-concavity transform preserves strictly negative zeros

Let $P(z)=\sum_{k=0}^n a_k z^k$ be a nonzero real polynomial of degree $n$. Suppose every zero of $P$ is real and strictly negative. For its coefficient sequence $a=(a_0,\ldots,a_n)$, use the boundary values $a_{-1}=a_{n+1}=0$ and define

$$
(L(a))_k=a_k^2-a_{k-1}a_{k+1}\qquad(0\le k\le n).
$$

Then every zero of $Q(z)=\sum_{k=0}^n (L(a))_k z^k$ is again real and strictly negative. In particular, $a$ is **infinitely log-concave**: for each integer $r\ge 1$, every entry of $L^r(a)$ is nonnegative. Each application of $L$ uses zeros just outside the new coefficient sequence as well.

## Depends on

- [Real-rooted polynomials](../is-real-rooted.md), with the additional requirement that each root be less than zero.
- [Log-concave sequence](../../../../Combinatorics/symmetric-functions-q-analogues/unimodal-and-log-concave-sequences/is-log-concave.md), for the adjacent-coefficient inequalities tested by one application of $L$. Infinite log-concavity concerns all positive iterates, not just the first.

## Proof depends on

- Brändén’s symmetric-function identity (arXiv v3, §2, equation (5), pp. 3–4), applied to the positive parameters in the factorization of $P$ into linear factors after normalizing its constant term.
- The Grace–Walsh–Szegő theorem, recalled as Theorem 3.1 (v3, p. 4), applied to a symmetric multi-affine polynomial in the open right half-plane.
- [Zeros of orthogonal polynomials](../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/zeros-of-orthogonal-polynomials.md), for the location of the zeros of the Jacobi polynomial $P_n^{(1,1)}$ in $(-1,1)$ used in the last identity of the proof (v3, p. 5).
- [Newton's inequalities](../../../../Combinatorics/permutations/permutation-statistics/fixed-points-of-permutations-with-k-cycles/newton-inequality-of-real-roots.md), for ordinary log-concavity of the coefficients in the same-sign root setting. Applying the root-preservation statement repeatedly gives the iterated consequence.

## Expansion

Follow the proof in §3: a hypothetical zero outside the nonpositive real axis yields a contradiction after the Grace–Walsh–Szegő reduction and the Jacobi-polynomial identity. The remaining endpoint $0$ is excluded because $Q(0)=a_0^2$ and $P(0)\ne0$.

## Sources

- P. Brändén, [*Iterated sequences and the geometry of zeros*](https://doi.org/10.1515/CRELLE.2011.063), *Journal für die reine und angewandte Mathematik* **658** (2011), 115–131. Locators refer to [arXiv:0909.1927v3](https://arxiv.org/pdf/0909.1927v3): §1, p. 2, defines $L$ and its iterates and states Conjecture 1.1; §3, pp. 4–5, proves it. Brändén credits the conjecture independently to Stanley, McNamara–Sagan and Fisk.
