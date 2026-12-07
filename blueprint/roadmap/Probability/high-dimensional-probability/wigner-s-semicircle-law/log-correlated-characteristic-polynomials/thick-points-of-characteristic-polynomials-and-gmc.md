# Thick points of random matrix characteristic polynomials and multifractal spectrum

For a Haar-unitary matrix $U_N$ and any threshold $\tau \in (0, 1)$, the Lebesgue measure of the set of $\tau$-thick points where $\log|\det(I - e^{-i\theta} U_N)| \ge \tau \log N$ scales as $N^{-\tau^2 + o(1)}$, matching the $1 - \tau^2$ multifractal Hausdorff dimension of 1D Gaussian multiplicative chaos.

Let $U_N$ be Haar-distributed on $U(N)$ ($N \ge 2$), and for each thickness parameter $\tau \in (0, 1)$ define the **$\tau$-thick point set** on the unit circle $S^1 \cong [0, 2\pi)$:

$$
\mathcal{T}_N(\tau) := \Bigl\{\theta \in [0, 2\pi) : \log\bigl|\det(I - e^{-i\theta} U_N)\bigr| \ge \tau \log N\Bigr\}.
$$

Because $\log|\det(I - e^{-i\theta} U_N)|$ has variance $\frac{1}{2}\log N + O(1)$ and behaves as a 1D log-correlated Gaussian field with maximum $\log N + o(\log N)$, the threshold $\tau = 1$ marks the extremal cutoff where thick points cease to exist.

1. **Multifractal Lebesgue measure scaling:** For every $\tau \in (0, 1)$, as $N \to \infty$,

    $$
    \frac{\log \operatorname{Leb}\bigl(\mathcal{T}_N(\tau)\bigr)}{\log N} \xrightarrow{\mathbb{P}} -\tau^2,
    $$

    equivalently, the number of disjoint $N^{-1}$-arcs intersecting $\mathcal{T}_N(\tau)$ scales as $N^{1 - \tau^2 + o(1)}$, while for every $\tau > 1$, $\mathbb{P}(\mathcal{T}_N(\tau) \ne \emptyset) \to 0$.

2. **Connection to subcritical GMC carrier dimension:** In the subcritical GMC limit $\mu_{N, \alpha}^{\mathrm{CUE}} \xrightarrow{d} M_{\alpha / \sqrt{2}}$ ($0 < \alpha < 2$, with unit-coefficient GMC coupling $\gamma = \alpha / \sqrt{2} \in (0, \sqrt{2})$), the limiting measure $M_\gamma$ is supported on the $\tau$-thick points of the limiting CUE field with $\tau = \alpha / 2 = \gamma / \sqrt{2} \in (0, 1)$, which has almost-sure Hausdorff dimension $1 - \tau^2 = 1 - \alpha^2 / 4 = 1 - \gamma^2 / 2$.

## Depends on

- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)
- [Convergence of CUE characteristic polynomial powers to 1D Gaussian multiplicative chaos](subcritical-gmc-convergence-of-cue-characteristic-polynomials.md)

## Proof depends on

- [Fisher–Hartwig Toeplitz determinant asymptotics for CUE characteristic polynomials](fisher-hartwig-toeplitz-asymptotics-for-cue-moments.md)
- [Modified second-moment and ballot-barrier method for log-correlated maxima](modified-second-moment-barrier-method-for-extrema.md)
- [Convergence of CUE characteristic polynomial powers to 1D Gaussian multiplicative chaos](subcritical-gmc-convergence-of-cue-characteristic-polynomials.md)

## Sources

- L.-P. Arguin, D. Belius, and P. Bourgade, *Maximum of the characteristic polynomial of random unitary matrices*, Comm. Math. Phys. 349 (2017), no. 2, 703–751, [DOI](https://doi.org/10.1007/s00220-016-2740-6), Section 1, Theorem 1.2 (thick-point dimension).
- M. Nikula, E. Saksman, and C. Webb, *Multiplicative chaos and the characteristic polynomial of the CUE: The $L^1$-phase*, Trans. Amer. Math. Soc. 373 (2020), no. 6, 3905–3965, [DOI](https://doi.org/10.1090/tran/8020), Section 1.
- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [DOI](https://doi.org/10.1214/13-PS218), Section 4, Theorem 4.1.
