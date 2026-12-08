# Strong-coupling $(\log t)^{2/3}$ superdiffusivity of the 2D stochastic Burgers equation

At fixed non-vanishing coupling $\lambda \neq 0$, the stationary 2D conservative stochastic Burgers equation exhibits the stronger $(\log t)^{2/3}$ superdiffusivity exponent: the infinite-volume limits of $\widehat{D}_N(\mu) = \int_0^\infty e^{-\mu t} t D_N(t)\,dt$ scale as $\mu^{-2}(\log \mu^{-1})^{2/3}$ up to $(\log\log|\log \mu|)^{\pm(3 + \delta)}$ factors.

Let $\mathfrak{w} \in \mathbb{R}^2 \setminus \{0\}$, let $\lambda \neq 0$, and for each torus side length $2\pi N$ ($N \ge 1$) let $\eta_N$ be the stationary regularized 2D conservative stochastic Burgers process on $\mathbb{T}^2_N$ with Green–Kubo bulk diffusivity $D_N(t)$ and Laplace transform $\widehat{D}_N(\mu) := \int_0^\infty e^{-\mu t}\, t\, D_N(t)\,dt$ ($\mu > 0$).

**Theorem (Haunschmid-Sibitz–De Gaspari $(\log t)^{2/3}$ superdiffusivity of 2D stochastic Burgers).** For every $\delta \in (0, 1)$, there exists a constant $C = C(|\mathfrak{w}|, \lambda, \delta) \in (0, \infty)$ such that for all sufficiently small $\mu > 0$,

$$
\frac{1}{C\, \mu^2}\, |\log \mu|^{2/3}\, \bigl(\log\log |\log \mu|\bigr)^{-(3 + \delta)} \le \liminf_{N \to \infty} \widehat{D}_N(\mu) \le \limsup_{N \to \infty} \widehat{D}_N(\mu) \le \frac{C}{\mu^2}\, |\log \mu|^{2/3}\, \bigl(\log\log |\log \mu|\bigr)^{3 + \delta}.
$$

Moreover, by Tauberian inversion of the Laplace upper bound, the infinite-volume real-time bulk diffusivity satisfies $\limsup_{N \to \infty} D_N(t) \lesssim \bigl(1 + \log(1 + t)\bigr)^{2/3 + o(1)}$ for large $t$ (extending Yau's $(\log t)^{2/3}$ law for 2D asymmetric simple exclusion to the continuum SPDE).

## Depends on

- [Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$](replacement-lemma-for-2d-burgers-and-akpz-operators.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)

## Proof depends on

- [Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$](replacement-lemma-for-2d-burgers-and-akpz-operators.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)

## Expansion

Decompose the Haunschmid-Sibitz–De Gaspari $(\log t)^{2/3}$ superdiffusivity proof for 2D stochastic Burgers into four milestones:
1. **Anisotropic resolvent recursion on $\bigoplus_{n=2}^M \mathcal{H}_n$:** set up the alternating Schur-complement operators $\mathcal{S}^{(M)}_n$ for the 2D SBE generator on $\mathbb{T}^2_N$ with directional factor $(\mathfrak{w} \cdot k)^2$ (Haunschmid-Sibitz 2024, Chapter 3, Sections 3.2–3.3).
2. **Angular integration and the $G^{-1/2}$ exponent mechanism:** evaluate the diagonal momentum loop integral with directional denominator $\mu + |k_1|^2 + |k_2|^2 + (\mathfrak{w}\cdot k_1)^2 G + (\mathfrak{w}\cdot k_2)^2 G$, showing that the angular integral over $\cos^2 \theta$ scales as $G^{-1/2}$ rather than $G^{-1}$, yielding the fixed-point scaling $\widetilde{G}(x) \asymp \int_x^1 \frac{dr}{r G(r)^{1/2}} \implies G(r) \asymp |\log r|^{2/3}$ (Section 3.4).
3. **Iteration and triple-log error control:** apply the replacement lemma iteratively up to optimal truncation depth to derive the upper and lower bounds with $(\log\log|\log \mu|)^{\pm(3 + \delta)}$ corrections for every $\delta \in (0, 1)$ (Theorem 3.1.1).
4. **Infinite-volume limit and Tauberian upper bound:** pass to $\liminf_N$ and $\limsup_N$ over $\mathbb{T}^2_N$ and apply Tauberian inversion to obtain the large-time upper bound on $D_N(t)$.

## Sources

- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3 (joint with D. De Gaspari), pp. 85–118, Theorem 3.1.1, [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).
- H.-T. Yau, *$(log t)^{2/3}$ law of the two dimensional asymmetric simple exclusion process*, Ann. of Math. (2) 159 (2004), 377–405, Theorem 1.1, [Annals](https://doi.org/10.4007/annals.2004.159.377).
