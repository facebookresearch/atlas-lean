# Higher cumulants under a quasi-power approximation

Let $X_n$ be real random variables whose moment generating functions $M_n(t)=\mathbb E[\exp(tX_n)]$ are finite for $-R<t<R$, where $R>0$. Write $M_n(s)$ for their holomorphic extensions to the complex disc $|s|<R$. Let $U,V$ be holomorphic on a neighbourhood of $|s|\le R$, and let $b_n,h_n$ be positive real numbers tending to infinity. Suppose that, as $n\to\infty$,

$$
M_n(s)=\exp\bigl(b_n U(s)+V(s)\bigr)\bigl(1+O(h_n^{-1})\bigr)
$$

uniformly for $|s|<R$. For each fixed integer $j\ge 3$, let $c_{n,j}$ be the $j$th cumulant of $X_n$: the $j$th derivative at zero of $s\mapsto\operatorname{Log} M_n(s)$, using the principal logarithm near $M_n(0)=1$. Then

$$
c_{n,j}=b_n U^{(j)}(0)+V^{(j)}(0)+O_j(h_n^{-1})\qquad(n\to\infty).
$$

The error bound may depend on the order $j$.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009: [§IX.5, Lemma IX.1, (31) and the fixed-order differentiation of the logarithm in the first paragraph of its proof, printed p. 646; Note IX.21, p. 647](https://ac.cs.princeton.edu/home/AC.pdf).

For the transform and cumulant-generating function conventions, see §IX.4.2, p. 639, and Appendix C.3, Note C.4, p. 774.
