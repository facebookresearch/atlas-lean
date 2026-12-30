# Gabor analysis and synthesis operators on modulation spaces

Let $d \ge 1$ and let $\Lambda = \alpha \mathbb Z^d \times \beta \mathbb Z^d$ with $\alpha, \beta > 0$. For $1 \le p, q \le \infty$ let $\ell^{p,q}$ be the space of arrays $c = (c_{k,n})_{k, n \in \mathbb Z^d}$ of complex numbers with finite norm

$$
\|c\|_{\ell^{p,q}} = \Bigl( \sum_{n \in \mathbb Z^d} \Bigl( \sum_{k \in \mathbb Z^d} |c_{k,n}|^p \Bigr)^{q/p} \Bigr)^{1/q},
$$

with suprema when $p = \infty$ or $q = \infty$. Norms of modulation spaces and of $S_0(\mathbb R^d)$ are taken with the Gaussian window, and $\langle f, h \rangle$ for $f \in S_0'(\mathbb R^d) = M^{\infty,\infty}(\mathbb R^d)$ and $h \in S_0(\mathbb R^d)$ is the duality pairing that extends the inner product of $L^2(\mathbb R^d)$.

There is a constant $C = C(d, \alpha, \beta)$ such that for all $g, \gamma \in S_0(\mathbb R^d)$ and all $1 \le p, q \le \infty$:

1. **Analysis.** For $f \in M^{p,q}(\mathbb R^d)$ the array $C_g f = (\langle f, M_{\beta n} T_{\alpha k} g \rangle)_{k,n}$ lies in $\ell^{p,q}$, and $\|C_g f\|_{\ell^{p,q}} \le C\, \|g\|_{S_0} \|f\|_{M^{p,q}}$.
2. **Synthesis.** For $c \in \ell^{p,q}$ the series $D_\gamma c = \sum_{k,n} c_{k,n}\, M_{\beta n} T_{\alpha k} \gamma$ converges unconditionally in the weak-$*$ topology of $S_0'(\mathbb R^d)$, its sum lies in $M^{p,q}(\mathbb R^d)$, and $\|D_\gamma c\|_{M^{p,q}} \le C\, \|\gamma\|_{S_0} \|c\|_{\ell^{p,q}}$. If $p < \infty$ and $q < \infty$, the series converges unconditionally in the norm of $M^{p,q}(\mathbb R^d)$.

## Depends on

- [Translation, modulation, and time-frequency shift operators](../time-frequency-representations/time-frequency-shift-operators.md)
- [Feichtinger algebra](../modulation-spaces-and-uncertainty/feichtinger-algebra.md)
- [Modulation spaces](../modulation-spaces-and-uncertainty/modulation-spaces.md)
- [Window independence and Banach structure of modulation spaces](../modulation-spaces-and-uncertainty/modulation-space-window-independence-and-banach-structure.md)
- [Duality of modulation spaces and the Wiener amalgam bridge](../modulation-spaces-and-uncertainty/modulation-space-duality-and-wiener-amalgam-bridge.md)

## Proof depends on

- [Summable local suprema of the Short-Time Fourier Transform on Feichtinger's algebra](../modulation-spaces-and-uncertainty/stft-summable-local-suprema.md)
- [Time-frequency covariance of the Short-Time Fourier Transform](../time-frequency-representations/stft-covariance-property.md)
- [Duality of modulation spaces and the Wiener amalgam bridge](../modulation-spaces-and-uncertainty/modulation-space-duality-and-wiener-amalgam-bridge.md)

## Expansion

A good expansion first compares the statement with §12.2 of Gröchenig's book, then gives pages for:

- the mixed sequence spaces $\ell^{p,q}$ and the bound of a convolution on $\mathbb Z^{2d}$ with an $\ell^1$ array in the $\ell^{p,q}$ norm;
- the bound of the $\ell^{p,q}$ norm of the integrals of $|F|$ over the boxes $\lambda + [0,\alpha)^d \times [0,\beta)^d$ by the $L^{p,q}(\mathbb R^{2d})$ norm of $F$;
- the analysis and the synthesis bound separately.

## Sources

- K. Gröchenig, [*Foundations of Time-Frequency Analysis*](https://doi.org/10.1007/978-1-4612-0003-1), Birkhäuser Boston, 2001, Chapter 12, §12.2 (not read; unverified), for the analysis and synthesis operators of a Gabor system on modulation spaces.

The main result is derived here.
