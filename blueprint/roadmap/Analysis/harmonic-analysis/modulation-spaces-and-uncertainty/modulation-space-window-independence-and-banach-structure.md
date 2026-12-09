# Window independence and Banach structure of modulation spaces

For every $1 \le p, q \le \infty$ and $v$-moderate weight $m$ of polynomial growth, the modulation space $M^{p,q}_m(\mathbb{R}^d)$ is a Banach space independent of the choice of nonzero Schwartz window, with monotone inclusions in $(p, q)$ and $M^{2,2}(\mathbb{R}^d) = L^2(\mathbb{R}^d)$.

Let $d \ge 1$, let $1 \le p, q \le \infty$, and let $m$ be $v$-moderate for a polynomially bounded submultiplicative weight $v$.

1. **Window independence.** For any two nonzero windows $g_1, g_2 \in \mathcal{S}(\mathbb{R}^d)$ (and more generally any $g_1, g_2 \in M^1_v(\mathbb{R}^d) \setminus \{0\}$), the resulting norms $\|V_{g_1} f\|_{L^{p,q}_m}$ and $\|V_{g_2} f\|_{L^{p,q}_m}$ are equivalent on $M^{p,q}_m(\mathbb{R}^d)$.

2. **Completeness and invariance.** Equipped with $\|\cdot\|_{M^{p,q}_m}$, the space $M^{p,q}_m(\mathbb{R}^d)$ is a Banach space invariant under time-frequency shifts, with $\|\pi(z) f\|_{M^{p,q}_m} \le C v(z) \|f\|_{M^{p,q}_m}$ for all $z \in \mathbb{R}^{2d}$. When $p < \infty$ and $q < \infty$, $\mathcal{S}(\mathbb{R}^d)$ is dense in $M^{p,q}_m(\mathbb{R}^d)$.

3. **Embeddings and $L^2$ identification.** If $1 \le p_1 \le p_2 \le \infty$ and $1 \le q_1 \le q_2 \le \infty$, then $M^{p_1, q_1}_m(\mathbb{R}^d) \hookrightarrow M^{p_2, q_2}_m(\mathbb{R}^d)$ continuously. For $m \equiv 1$ and $p = q = 2$, $M^{2,2}(\mathbb{R}^d) = L^2(\mathbb{R}^d)$ with $\|V_g f\|_{L^2(\mathbb{R}^{2d})} = \|g\|_2 \|f\|_2$.

## Depends on

- [Modulation spaces](modulation-spaces.md)
- [Feichtinger algebra](feichtinger-algebra.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](../time-frequency-representations/moyal-orthogonality-relation.md)

## Proof depends on

- [Modulation spaces](modulation-spaces.md)
- [Feichtinger algebra](feichtinger-algebra.md)
- [STFT inversion formula and reproducing-kernel range](../time-frequency-representations/stft-inversion-and-reproducing-kernel.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](../time-frequency-representations/moyal-orthogonality-relation.md)

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 11, §11.3, Propositions 11.3.2 and 11.3.5, and Theorem 11.3.6, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
