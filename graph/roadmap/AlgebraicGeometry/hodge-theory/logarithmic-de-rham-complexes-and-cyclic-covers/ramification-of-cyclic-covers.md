# Ramification of cyclic covers

Let $X$ be an integral nonsingular variety over an algebraically closed field $k$, $\mathcal{L}$ an
invertible sheaf, $N \ge 1$ an integer prime to the characteristic of $k$, $D = \sum_{j=1}^r \alpha_j D_j$ an
effective divisor with prime components $D_j$ and $\mathcal{L}^N = \mathcal{O}_X(D)$, $s \in H^0(X,
\mathcal{L}^N)$ a section with zero divisor $D$, and $\pi \colon Y \to X$ the
[cyclic cover defined by the N-th root of s](normalized-cyclic-covers.md). Then:

1. $Y$ fails to be irreducible precisely when $s = s'^{\mu}$ for some divisor $\mu > 1$ of $N$ and
   some section $s' \in H^0(X, \mathcal{L}^{N/\mu})$.
2. Over $X \setminus D_{\mathrm{red}}$ the cover $\pi$ is étale, and over $X \setminus
   \operatorname{Sing}(D_{\mathrm{red}})$ the variety $Y$ has no singular points.
3. Writing $\Delta_j = (\pi^* D_j)_{\mathrm{red}}$, the pull-back of $D$ is

    $$\pi^* D = \sum_{j=1}^r \frac{N \alpha_j}{\gcd(N, \alpha_j)} \, \Delta_j.$$

4. When $Y$ is irreducible, each component of $\Delta_j$ has ramification index $e_j = N /
   \gcd(N, \alpha_j)$ over $D_j$.

## Depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for the cover $\pi \colon Y \to X$

## Proof depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for the local structure of the cover
  over a nonsingular divisor $\alpha_1 D_1$, and the decomposition $\pi_* \mathcal{O}_Y =
  \bigoplus_i \mathcal{L}^{(i)\,-1}$

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): Lemma 3.15 with its proof, pp. 27–28.
