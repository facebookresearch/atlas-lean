# Mean and variance of the number of components in a supercritical sequence

Let $G$ be a power series with nonnegative real coefficients, $G(0)=0$ and radius $\rho_G>0$, such that $F=1/(1-G)$ is supercritical, and suppose $1+G$ has period $1$. Let $\sigma$ be the unique solution of $G(\sigma)=1$ in $(0,\rho_G)$; then $G'(\sigma)>0$. For integers $n,k\ge0$ put

$$f_{n,k}=[z^nu^k]\frac{1}{1-uG(z)}=[z^n]G(z)^k,\qquad f_n=\sum_{k\ge0}f_{n,k}=[z^n]F(z).$$

For all sufficiently large $n$, $f_n>0$; let $X_n$ have the law $\Pr(X_n=k)=f_{n,k}/f_n$ on $\mathbb Z_{\ge0}$. There is $A\in(0,1)$ such that, as $n\to\infty$,

$$\mathbb E X_n=\frac{n+1}{\sigma G'(\sigma)}-1+\frac{G''(\sigma)}{G'(\sigma)^2}+O(A^n),$$

$$\operatorname{Var}X_n=\frac{\sigma G''(\sigma)+G'(\sigma)-\sigma G'(\sigma)^2}{\sigma^2G'(\sigma)^3}\,n+O(1).$$

## Depends on

- [Supercritical sequence generating function](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/supercritical-sequence.md)
- [Span and period of a coefficient support](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-span.md)

## Proof depends on

- [Location and order of the first poles of a supercritical sequence](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/supercritical-sequence-poles.md)
- [Coefficients of a strongly aperiodic supercritical sequence](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/supercritical-sequence-coefficients.md)
- [Meromorphic coefficient expansion on a disc](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/meromorphic-disc-coefficients.md)
- [Residue polynomial for a pole under coefficient extraction](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/pole-residue-polynomial.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009: §V.2.1, Eq. (6), p. 293; §V.2.2, Definition V.1, strong aperiodicity, and Theorem V.1 (mean and variance clauses) with its proof, pp. 294–295.
- Philippe Flajolet and Robert Sedgewick, author errata for *Analytic Combinatorics*, entries for p. 294, line −8, and p. 295, line 8: the local expansions are at $\sigma$.
