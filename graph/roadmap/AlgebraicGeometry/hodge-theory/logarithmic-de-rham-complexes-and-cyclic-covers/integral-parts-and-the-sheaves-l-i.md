# Rounding down Q-divisors and the sheaves L⁽ⁱ⁾

Let $X$ be a nonsingular variety over an algebraically closed field $k$.

1. A **$\mathbb{Q}$-divisor** on $X$ is an element $\Delta = \sum_{j=1}^r \alpha_j D_j$ of
   $\operatorname{Div}(X) \otimes_{\mathbb{Z}} \mathbb{Q}$: a finite sum of prime divisors $D_j$
   with rational coefficients $\alpha_j$. Its **integral part** (round-down) is $[\Delta] = \sum_j
   [\alpha_j] D_j$, where $[\alpha]$ is the largest integer not exceeding $\alpha$, so that
   $[\alpha] \le \alpha < [\alpha] + 1$.
2. Let $\mathcal{L}$ be an invertible sheaf, $N \ge 1$ an integer and $D = \sum_{j=1}^r \alpha_j D_j$
   an effective divisor with $\mathcal{L}^N = \mathcal{O}_X(D)$. For every integer $i \ge 0$ put

    $$\mathcal{L}^{(i)} = \mathcal{L}^{(i, D)} = \mathcal{L}^i \otimes \mathcal{O}_X\Bigl(-\Bigl[\frac{i}{N}
    D\Bigr]\Bigr),$$

    and write $\mathcal{L}^{(i)\,-1}$ for its inverse.
3. When $D$ moreover has normal crossings, put, for $0 \le i \le N - 1$,

    $$D^{(i)} = \sum_{j \,:\, i \alpha_j / N \notin \mathbb{Z}} D_j,$$

    the reduced divisor made of those components $D_j$ whose coefficient in $\frac{i}{N} D$ is not
    an integer.

## Depends on

- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md), for
  normal crossing divisors and their components

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): Notation 3.1 a)–c), p. 19, and the divisor $D^{(i)}$ of
  Theorem 3.2, p. 20.
