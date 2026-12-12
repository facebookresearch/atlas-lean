# Mean and variance of a fixed-size component count in a supercritical sequence

Let $G(z)=\sum_{j\ge1}g_jz^j$ have nonnegative real coefficients and radius $\rho_G>0$, such that $F=1/(1-G)$ is supercritical, and suppose $1+G$ has period $1$. Let $\sigma$ be the unique solution of $G(\sigma)=1$ in $(0,\rho_G)$; then $G'(\sigma)>0$. Fix an integer $k\ge1$ and, for integers $n,j\ge0$, put

$$f_{n,j}=[z^nu^j]\frac{1}{1-\bigl(G(z)+(u-1)g_kz^k\bigr)},\qquad f_n=\sum_{j\ge0}f_{n,j}=[z^n]F(z).$$

For all sufficiently large $n$, $f_n>0$; let $X_n^{(k)}$ have the law $\Pr(X_n^{(k)}=j)=f_{n,j}/f_n$ on $\mathbb Z_{\ge0}$. Then, as $n\to\infty$,

$$\mathbb E X_n^{(k)}=\frac{g_k\sigma^k}{\sigma G'(\sigma)}\,n+O(1),\qquad \operatorname{Var}X_n^{(k)}=O(n).$$

## Depends on

- [Supercritical sequence generating function](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/supercritical-sequence.md)
- [Span and period of a coefficient support](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-span.md)

## Proof depends on

- [Location and order of the first poles of a supercritical sequence](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/supercritical-sequence-poles.md)
- [Coefficients of a strongly aperiodic supercritical sequence](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/supercritical-sequence-coefficients.md)
- [Meromorphic coefficient expansion on a disc](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/meromorphic-disc-coefficients.md)
- [Residue polynomial for a pole under coefficient extraction](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/pole-residue-polynomial.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009: §V.2.1, Eq. (7), p. 293; §V.2.2, Theorem V.2, Eq. (8), and its proof, p. 295.
- Philippe Flajolet and Robert Sedgewick, author errata for *Analytic Combinatorics*, entry for p. 295, line −6: the series in the proof is the one of Eq. (7).
