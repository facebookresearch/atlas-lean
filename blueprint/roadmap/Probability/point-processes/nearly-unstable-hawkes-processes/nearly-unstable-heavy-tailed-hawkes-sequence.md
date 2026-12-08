# Nearly unstable heavy-tailed Hawkes sequence

For $T \to \infty$ (along a sequence), let $N^T$ be a [Hawkes process](hawkes-process.md) on $[0, T]$ with baseline $\mu_T > 0$ and kernel $\varphi_T$,
intensity $\lambda^T$ and compensated process $M^T$. The sequence is *nearly unstable and heavy tailed* with index $\alpha \in (0, 1)$ if:

1. (Assumption 1) $\varphi_T = a_T\varphi$, where $a_T \in (0, 1)$, $a_T \to 1$, and $\varphi \ge 0$ is measurable with $\|\varphi\|_1 = 1$ and
   $\lim_{x \to \infty}\alpha x^{\alpha}(1 - F(x)) = K$ for a constant $K > 0$, where $F(x) = \int_0^x\varphi(s)\,ds$;
2. (Assumption 2) with $\delta = K\Gamma(1 - \alpha)/\alpha$, there are constants $\lambda > 0$ and $\mu^* > 0$ with
   $\lim_{T \to \infty}T^{\alpha}(1 - a_T) = \lambda\delta$ and $\lim_{T \to \infty}T^{1-\alpha}\mu_T = \mu^*\delta^{-1}$.

The *rescaled processes* on $[0, 1]$ are

$$
X^T_t = \frac{1 - a_T}{T^{\alpha}\mu^*\delta^{-1}}N^T_{Tt},\qquad
\Lambda^T_t = \frac{1 - a_T}{T^{\alpha}\mu^*\delta^{-1}}\int_0^{tT}\lambda^T_s\,ds,\qquad
Z^T_t = \sqrt{\frac{T^{\alpha}\mu^*\delta^{-1}}{1 - a_T}}\,\bigl(X^T_t - \Lambda^T_t\bigr) .
$$

## Depends on

- [Hawkes process](hawkes-process.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- T. Jaisson and M. Rosenbaum, "Rough fractional diffusions as scaling limits of nearly unstable heavy tailed Hawkes processes", *The Annals of Applied Probability* 26(5):2860–2882, 2016, <https://doi.org/10.1214/15-aap1164>, Assumption 1 (Section 2), the constant $\delta$ (Section 2, after the Laplace transform expansion), Assumption 2, and the rescaled processes at the start of Section 3.2. The tightness result (Proposition 3.2) and the limit theorem (Theorem 3.1) are not stated here.
