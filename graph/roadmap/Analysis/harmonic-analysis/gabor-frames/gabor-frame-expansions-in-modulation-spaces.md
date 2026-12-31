# Gabor frame expansions and equivalent norms in modulation spaces

Let $d \ge 1$, let $\Lambda = \alpha \mathbb Z^d \times \beta \mathbb Z^d$ with $\alpha, \beta > 0$, and let $g \in S_0(\mathbb R^d)$ be a window for which $\mathcal G(g, \Lambda)$ is a frame for $L^2(\mathbb R^d)$. Let $\tilde g = S_{g, \Lambda}^{-1} g \in S_0(\mathbb R^d)$ be the canonical dual window. Norms of modulation spaces are taken with the Gaussian window, and $\ell^{p,q}$ is the mixed sequence space of the [analysis and synthesis bounds](gabor-analysis-and-synthesis-on-modulation-spaces.md).

There are constants $0 < C_1 \le C_2 < \infty$, independent of $p$ and $q$, such that for all $1 \le p, q \le \infty$:

1. **Equivalent norms.** A distribution $f \in S_0'(\mathbb R^d) = M^{\infty,\infty}(\mathbb R^d)$ belongs to $M^{p,q}(\mathbb R^d)$ if and only if the array $C_g f = (\langle f, M_{\beta n} T_{\alpha k} g \rangle)_{k,n \in \mathbb Z^d}$ belongs to $\ell^{p,q}$, and then

    $$
    C_1\, \|f\|_{M^{p,q}} \le \|C_g f\|_{\ell^{p,q}} \le C_2\, \|f\|_{M^{p,q}} .
    $$

2. **Expansions.** Every $f \in M^{p,q}(\mathbb R^d)$ satisfies

    $$
    f = \sum_{k, n \in \mathbb Z^d} \langle f, M_{\beta n} T_{\alpha k} g \rangle\, M_{\beta n} T_{\alpha k} \tilde g = \sum_{k, n \in \mathbb Z^d} \langle f, M_{\beta n} T_{\alpha k} \tilde g \rangle\, M_{\beta n} T_{\alpha k} g,
    $$

    where both series converge unconditionally in the norm of $M^{p,q}(\mathbb R^d)$ if $p < \infty$ and $q < \infty$, and unconditionally in the weak-$*$ topology of $M^{\infty,\infty}(\mathbb R^d) = S_0'(\mathbb R^d)$ in all cases.

## Depends on

- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Canonical dual windows of Gabor frames with windows in Feichtinger's algebra](canonical-dual-window-in-feichtinger-algebra.md)
- [Gabor analysis and synthesis operators on modulation spaces](gabor-analysis-and-synthesis-on-modulation-spaces.md)
- [Modulation spaces](../modulation-spaces-and-uncertainty/modulation-spaces.md)
- [Duality of modulation spaces and the Wiener amalgam bridge](../modulation-spaces-and-uncertainty/modulation-space-duality-and-wiener-amalgam-bridge.md)

## Proof depends on

- [Canonical dual windows of Gabor frames with windows in Feichtinger's algebra](canonical-dual-window-in-feichtinger-algebra.md)
- [Gabor analysis and synthesis operators on modulation spaces](gabor-analysis-and-synthesis-on-modulation-spaces.md)
- [Frame operator, canonical dual, and minimal-norm reconstruction](hilbert-frame-operator-and-canonical-dual.md)
- [Gabor reconstruction on the dual of Feichtinger's algebra](gabor-reconstruction-on-the-dual-of-feichtingers-algebra.md), with $\gamma=\tilde g$
- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md), for the canonical dual frame as the Gabor system of $\tilde g$
- [Window independence and Banach structure of modulation spaces](../modulation-spaces-and-uncertainty/modulation-space-window-independence-and-banach-structure.md), for the inclusion $M^{p,q}(\mathbb R^d)\subset M^{\infty,\infty}(\mathbb R^d)$

## Expansion

The reconstruction identity on $S_0'(\mathbb R^d)$ has a page, listed above, for every pair of dual windows in $S_0(\mathbb R^d)$. The norm equivalence and the expansions follow from it and the two operator bounds. It remains to compare the statement with Theorem 12.2.4 of Gröchenig's book.

## Sources

- K. Gröchenig, [*Foundations of Time-Frequency Analysis*](https://doi.org/10.1007/978-1-4612-0003-1), Birkhäuser Boston, 2001, Chapter 12, §12.2, Theorem 12.2.4, and Chapter 13, §13.1 (not read; unverified).
- K. Gröchenig and M. Leinert, [*Wiener's lemma for twisted convolution and Gabor frames*](https://doi.org/10.1090/S0894-0347-03-00444-2), J. Amer. Math. Soc. 17 (2004), 1–18, Corollary 1.2 (not read; unverified), for the dual window.

The form stated here, with constants independent of $p$ and $q$, is derived here.
