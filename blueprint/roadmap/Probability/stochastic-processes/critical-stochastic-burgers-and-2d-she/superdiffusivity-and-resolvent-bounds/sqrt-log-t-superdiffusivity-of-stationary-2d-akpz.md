# Strong-coupling $(\log t)^{1/2}$ superdiffusivity of the stationary 2D AKPZ equation

At fixed positive coupling $\lambda > 0$, the stationary 2D anisotropic KPZ equation is logarithmically superdiffusive: the infinite-volume limits of $\mathcal{D}_N(\mu) = \mu \int_0^\infty e^{-\mu t}\, t\, D_N(t)\,dt$ scale as $\mu^{-1}\sqrt{L(\mu, 0)}$ with $L(\mu, 0) = 1 + \lambda^2 \log(1 + \mu^{-1})$ up to double-logarithmic factors $(\log L(\mu, 0))^{\pm(5 + \delta)}$.

Let $\lambda > 0$, let $Q = \operatorname{diag}(1, -1)$, and for each torus size $N \ge 1$ let $h_N$ be the stationary regularized 2D AKPZ process on $\mathbb{T}^2_N$ with Green–Kubo bulk diffusion coefficient $D_N(t)$ and Laplace transform $\mathcal{D}_N(\mu) := \mu \int_0^\infty e^{-\mu t}\, t\, D_N(t)\,dt$ ($\mu > 0$). Set $L(\mu, 0) := 1 + \lambda^2 \log(1 + \mu^{-1})$.

**Theorem (Cannizzaro–Erhard–Toninelli $(\log t)^{1/2}$ superdiffusivity of 2D AKPZ).** For every $\delta > 0$, there exists a constant $c_\delta \in (0, \infty)$ (depending on $\lambda$ and $\delta$) such that for all sufficiently small $\mu > 0$,

$$
\frac{1}{c_\delta\, \mu} \sqrt{L(\mu, 0)}\, \bigl(\log L(\mu, 0)\bigr)^{-(5 + \delta)} \le \liminf_{N \to \infty} \mathcal{D}_N(\mu) \le \limsup_{N \to \infty} \mathcal{D}_N(\mu) \le \frac{c_\delta}{\mu} \sqrt{L(\mu, 0)}\, \bigl(\log L(\mu, 0)\bigr)^{5 + \delta}.
$$

Consequently, the stationary 2D AKPZ height fluctuations diverge strictly faster than diffusive scaling as $t \to \infty$, matching the $(\log t)^{1/2}$ Wolf–Töth–Krug prediction up to double-logarithmic factors, and ruling out any finite diffusive scaling limit at fixed coupling $\lambda \neq 0$.

## Depends on

- [Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$](replacement-lemma-for-2d-burgers-and-akpz-operators.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)

## Proof depends on

- [Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$](replacement-lemma-for-2d-burgers-and-akpz-operators.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)

## Expansion

Decompose the Cannizzaro–Erhard–Toninelli $(\log t)^{1/2}$ superdiffusivity theorem into four sub-steps:
1. **Alternating chaos truncation at optimal depth $M(\mu)$:** apply the alternating continued-fraction bounds of Proposition 3.7 at even and odd truncation depths $M \asymp \log\log L(\mu)$ (CET CPAM 2023, Section 3).
2. **Recursive propagation of the square-root multiplier:** iterate the diagonal replacement lemma with the integral map $G \mapsto \widetilde{G}(x) \asymp \int_x^1 \frac{dr}{r G(r)}$, whose fixed point satisfies $G'(r) \asymp -(r G(r))^{-1}$, yielding $G(r) \asymp \sqrt{\log(1 + r^{-1})}$ (Section 4).
3. **Double-logarithmic error accumulation across $M(\mu)$ steps:** track the quantitative off-diagonal and combinatorial factors across $M \asymp \log\log L(\mu)$ steps to obtain the explicit $(\log L(\mu))^{\pm(5 + \delta)}$ upper and lower bounds in Theorem 1.1 (Section 5).
4. **Uniform-in-$N$ passage to infinite volume:** pass to $\liminf_{N \to \infty}$ and $\limsup_{N \to \infty}$ on $\mathcal{D}_N(\mu)$ and deduce anomalous growth of the height variance (Section 6, Theorem 1.2).

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Theorem 1.1 and Theorem 1.2, [Wiley](https://doi.org/10.1002/cpa.22108).
