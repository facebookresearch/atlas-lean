# Gabor frames and atomic decompositions for modulation spaces

If a window $g \in S_0(\mathbb{R}^d)$ generates a Gabor frame $\mathcal{G}(g, \Lambda)$ for $L^2(\mathbb{R}^d)$, then its canonical dual window $\tilde{g} = S_{g, \Lambda}^{-1} g$ also lies in $S_0(\mathbb{R}^d)$, and the Gabor expansion simultaneously gives an unconditional atomic decomposition and equivalent mixed-sequence norm for every modulation space $M^{p,q}(\mathbb{R}^d)$.

Let $d \ge 1$, let $\Lambda = \alpha \mathbb{Z}^d \times \beta \mathbb{Z}^d$ ($\alpha, \beta > 0$) be a separable lattice, and let $g \in S_0(\mathbb{R}^d)$ be a window such that $\mathcal{G}(g, \Lambda)$ is a frame for $L^2(\mathbb{R}^d)$.

1. **Gröchenig–Leinert spectral invariance.** The canonical dual window $\tilde{g} = S_{g, \Lambda}^{-1} g$ belongs to $S_0(\mathbb{R}^d)$.
2. **Modulation-space norm equivalence.** For every $1 \le p, q \le \infty$, a distribution $f \in S_0'(\mathbb{R}^d) = M^{\infty, \infty}(\mathbb{R}^d)$ belongs to $M^{p,q}(\mathbb{R}^d)$ if and only if its Gabor coefficient array $(\langle f, M_{\beta n} T_{\alpha k} g \rangle)_{k, n \in \mathbb{Z}^d}$ belongs to the mixed sequence space $\ell^{p,q}(\mathbb{Z}^{2d})$, and there exist constants $0 < C_1 \le C_2 < \infty$ (independent of $p, q$) such that

$$
C_1\,\|f\|_{M^{p,q}} \le \left( \sum_{n \in \mathbb{Z}^d} \left( \sum_{k \in \mathbb{Z}^d} |\langle f, M_{\beta n} T_{\alpha k} g \rangle|^p \right)^{q/p} \right)^{1/q} \le C_2\,\|f\|_{M^{p,q}}
$$

(with supremum norms when $p = \infty$ or $q = \infty$). Moreover, the Gabor reconstruction $f = \sum_{\lambda \in \Lambda} \langle f, \pi(\lambda) g \rangle \pi(\lambda) \tilde{g}$ converges unconditionally in $M^{p,q}(\mathbb{R}^d)$ for $1 \le p, q < \infty$ and in the weak-$^*$ topology of $M^{\infty, \infty}(\mathbb{R}^d)$ when $p = \infty$ or $q = \infty$.

## Expansion

Decomposing this theorem into elementary results requires: (i) the noncommutative Wiener's lemma for the twisted convolution Banach algebra $\ell^1(\Lambda^\circ, c)$ (Gröchenig–Leinert spectral invariance inside $\mathcal{B}(L^2(\mathbb{R}^d))$, showing that invertibility of $S_{g, \Lambda}$ in $\mathcal{B}(L^2)$ implies invertibility of its Janssen series in $\ell^1(\Lambda^\circ, c)$); (ii) boundedness of the Gabor analysis operator $C_g \colon M^{p,q} \to \ell^{p,q}$ and synthesis operator $D_\gamma \colon \ell^{p,q} \to M^{p,q}$ via sampling of STFTs in Wiener amalgam spaces; and (iii) combining both with $D_{\tilde{g}} C_g = I$ to derive the norm equivalence and unconditional convergence.

## Depends on

- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Adjoint lattice and Janssen representation](adjoint-lattice-and-janssen-representation.md)
- [Feichtinger algebra](../modulation-spaces-and-uncertainty/feichtinger-algebra.md)
- [Modulation spaces](../modulation-spaces-and-uncertainty/modulation-spaces.md)
- [Window independence and Banach structure of modulation spaces](../modulation-spaces-and-uncertainty/modulation-space-window-independence-and-banach-structure.md)

## Proof depends on

- [Adjoint lattice and Janssen representation](adjoint-lattice-and-janssen-representation.md)
- [Frame operator, canonical dual, and minimal-norm reconstruction](hilbert-frame-operator-and-canonical-dual.md)
- [Window independence and Banach structure of modulation spaces](../modulation-spaces-and-uncertainty/modulation-space-window-independence-and-banach-structure.md)
- [Duality of modulation spaces and the Wiener amalgam bridge](../modulation-spaces-and-uncertainty/modulation-space-duality-and-wiener-amalgam-bridge.md)
- [Wiener algebra on the circle](../fourier-series/absolutely-convergent-fourier-series/in-wiener-algebra.md)

## Sources

- K. Gröchenig and M. Leinert, *Wiener's lemma for twisted convolution and Gabor frames*, J. Amer. Math. Soc. 17 (2004), 1–18, Theorem 1.1 and Corollary 1.2, [doi:10.1090/S0894-0347-03-00444-2](https://doi.org/10.1090/S0894-0347-03-00444-2).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 12, §12.2, Theorem 12.2.4, and Chapter 13, §13.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
