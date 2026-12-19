# The large-exponent limit of the norms of a summable-power sequence

Let $a=(a_j)_{j\ge1}$ be a complex sequence. Suppose $\sum_{j\ge1}|a_j|^{p_0}<\infty$ for some real $1\le p_0<\infty$. Then $a\in\ell^p(\mathbb N)$ for every $p_0\le p\le\infty$, and

$$
\lim_{p\to\infty}\left(\sum_{j\ge1}|a_j|^p\right)^{1/p}=\sup_{j\ge1}|a_j|.
$$

The limit is through finite real exponents; the supremum on the right is the norm in $\ell^\infty$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): counting measure makes the finite-exponent norm a sum over coordinates and the essential supremum an ordinary supremum. The measure of all indices is infinite.
- [Real power of a real number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): only nonnegative coordinate moduli are raised to real positive powers, so a zero coordinate contributes zero for every exponent used here.

## Proof depends on

- [Real powers of a base at most one decrease with the exponent](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-le-rpow-of-exponent-ge.md): write $M=\sup_j |a_j|$. Each $|a_j|^{p_0}$ is bounded by the sum of all the $p_0$-powers, so $M<\infty$. If $M=0$ there is nothing to prove. Otherwise $b_j=|a_j|/M$ lies in $[0,1]$, and $b_j^p\le b_j^{p_0}$ for $p\ge p_0$, also when $b_j=0$. Thus $C=\sum_j b_j^{p_0}$ is finite and bounds every such power sum. Taking $p$th roots gives $\|a\|_p\le M C^{1/p}$. Conversely $\|a\|_p\ge |a_j|$ for every $j$, hence $M\le\|a\|_p$. Since $C>0$ and $C^{1/p}=\exp((\log C)/p)\to1$, the bounds give the limit.

## Related topics

- [The $L^p$ norm tends to the $L^\infty$ norm](../../../MeasureTheory/lp-spaces/essential-supremum/lp-norms-and-the-essential-supremum/tendsto-e-lp-norm-at-top-e-lp-norm-top-o.md): uses a finite underlying measure and an essentially bounded function, rather than an infinite counting measure and a summability hypothesis.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=32), AMS Graduate Studies in Mathematics 157 (2014), §0.2, Problem 0.16, printed p. 20. Both the inclusion for larger exponents and the large-exponent limit are posed as an exercise in Problem 0.16, printed p. 20. The sequence norms are defined in (0.25) and (0.28), pp. 15–16.
